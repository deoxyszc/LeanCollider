from __future__ import annotations

import json
import re
import sqlite3
from pathlib import Path

PLUMBING_DOMAINS = {
    "Init",
    "Basic",
    "Logic",
    "Data",
    "Order",
    "Algebra",
    "Tactic",
    "Util",
    "Lean",
    "Control",
    "Deprecated",
    "Testing",
    "Meta",
    "Std",
}

IMPORT_RE = re.compile(r"^\s*import\s+(Mathlib\.[A-Za-z0-9_.]+)")
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
SECTION_RE = re.compile(r"^\s*section\b")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?")
VAR_RE = re.compile(r"^\s*(?:variable|include)\b(.*)$")
DECL_RE = re.compile(
    r"^(?:@\[.*?\]\s*)*(?:protected\s+|noncomputable\s+)*"
    r"(theorem|lemma)\s+([A-Za-z0-9_.']+)\b"
)

SKIP_NAME_SUBSTRS = (
    "_def",
    "_eq_",
    "_iff",
    "coe_",
    "_coe",
    "cast_",
    "_cast",
    "congr",
    "aux",
    "mk_",
    "_self",
    "rfl",
)

# Extract leading head predicate/identifier of a proposition (require >=3 chars to exclude single/two-letter type vars)
HEAD_IDENT_RE = re.compile(r"^(?:¬\s*)?([A-Z][A-Za-z0-9_.]{2,})\b")


def split_top_level_arrows(expr: str) -> list[str]:
    """Split `A → B → C` at top-level arrows outside brackets/parens."""
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{⟨":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "→":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        elif depth == 0 and expr[i : i + 2] == "->":
            parts.append("".join(buf).strip())
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def find_top_level_colon(header: str) -> int:
    """Find the top-level `:` separating binders from theorem type."""
    depth = 0
    for idx, ch in enumerate(header):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            return idx
    return -1


def extract_paren_premises(binders_str: str) -> list[str]:
    """Extract hypothesis types `(h : P)` from binder list, ignoring pure data binders."""
    premises: list[str] = []
    depth = 0
    start = -1
    for i, ch in enumerate(binders_str):
        if ch == "(":
            if depth == 0:
                start = i
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and start != -1:
                inner = binders_str[start + 1 : i].strip()
                start = -1
                if ":" in inner:
                    lhs, rhs = inner.split(":", 1)
                    rhs = rhs.strip()
                    # Heuristic: keep propositional premises, skip pure type declarations
                    if (
                        rhs
                        and not rhs.startswith(("Type", "Sort", "Prop"))
                        and (
                            HEAD_IDENT_RE.match(rhs)
                            or any(op in rhs for op in ("≤", "<", "=", "∈", "⊆", "∣", "≠", "→", "∀", "∃"))
                        )
                        and lhs.strip().startswith(("h", "H", "_"))
                    ):
                        premises.append(rhs)
    return premises


def extract_head_symbol(prop: str) -> str | None:
    """Extract canonical head predicate symbol from an atomic Lean proposition."""
    s = prop.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    # Reject compound propositions (quantifiers, arrows, top-level binary relations)
    if s.startswith(("∀", "∃", "¬")):
        return None
    if len(split_top_level_arrows(s)) > 1:
        return None
    # Reject top-level equalities / inequalities / biconditionals / conjunctions
    depth = 0
    for ch in s:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0 and ch in ("=", "↔", "∧", "∨", "≤", "<", "≠", "⊆", "∈", "∣"):
            return None
    m = HEAD_IDENT_RE.match(s)
    if not m:
        return None
    sym = m.group(1)
    if sym in {"Type", "Prop", "Sort", "Nat", "Int", "Real", "Set", "Finset", "List", "Option"}:
        return None
    return sym


class MathlibIndexer:
    def __init__(self, mathlib_root: Path, db_path: Path) -> None:
        self.mathlib_root = mathlib_root
        self.db_path = db_path

    def build(self) -> dict[str, int]:
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        if self.db_path.exists():
            self.db_path.unlink()

        conn = sqlite3.connect(self.db_path)
        self._init_schema(conn)

        mathlib_dir = self.mathlib_root / "Mathlib"
        if not mathlib_dir.exists():
            raise FileNotFoundError(f"Mathlib directory not found: {mathlib_dir}")

        files = list(mathlib_dir.rglob("*.lean"))
        cur = conn.cursor()

        import_rows: list[tuple[str, str, str, str]] = []
        thm_rows: list[tuple] = []
        prem_rows: list[tuple] = []

        thm_id = 0
        for f in files:
            rel = f.relative_to(mathlib_dir)
            if len(rel.parts) < 2:
                continue
            domain = rel.parts[0]
            module = "Mathlib." + ".".join(rel.with_suffix("").parts)

            try:
                lines = f.read_text(encoding="utf-8", errors="ignore").splitlines()
            except Exception:
                continue

            # Track active namespaces and variable brackets
            scope_stack: list[tuple[str | None, list[str]]] = [(None, [])]

            i = 0
            n_lines = len(lines)
            while i < n_lines:
                line = lines[i]
                stripped = line.strip()

                im = IMPORT_RE.match(line)
                if im:
                    dst_mod = im.group(1)
                    dst_parts = dst_mod.split(".")
                    dst_domain = dst_parts[1] if len(dst_parts) > 1 else ""
                    import_rows.append((module, domain, dst_mod, dst_domain))
                    i += 1
                    continue

                nm = NAMESPACE_RE.match(stripped)
                if nm:
                    scope_stack.append((nm.group(1), []))
                    i += 1
                    continue

                if SECTION_RE.match(stripped):
                    scope_stack.append((None, []))
                    i += 1
                    continue

                if END_RE.match(stripped):
                    if len(scope_stack) > 1:
                        scope_stack.pop()
                    i += 1
                    continue

                vm = VAR_RE.match(line)
                if vm:
                    vbr = re.findall(r"\[([^\]]+)\]", vm.group(1))
                    if vbr:
                        scope_stack[-1][1].extend(vbr)
                    i += 1
                    continue

                dm = DECL_RE.match(line)
                if not dm:
                    i += 1
                    continue

                kind = dm.group(1)
                short_name = dm.group(2)
                if any(s in short_name.lower() for s in SKIP_NAME_SUBSTRS):
                    i += 1
                    continue

                sig_lines = [line]
                j = i + 1
                while ":=" not in sig_lines[-1] and j < n_lines and j < i + 12:
                    sig_lines.append(lines[j])
                    j += 1
                full_sig = " ".join(l.strip() for l in sig_lines)
                if ":=" not in full_sig:
                    i = j
                    continue

                header = full_sig.split(":=", 1)[0].strip()
                colon_pos = find_top_level_colon(header)
                if colon_pos == -1:
                    i = j
                    continue

                binders_part = header[:colon_pos].strip()
                type_part = header[colon_pos + 1 :].strip()
                if not type_part or len(type_part) > 350:
                    i = j
                    continue

                # Active namespace
                ns_parts = [ns for ns, _ in scope_stack if ns]
                full_name = ".".join(ns_parts + [short_name]) if ns_parts else short_name

                # Active typeclass brackets
                brackets: list[str] = []
                seen_b: set[str] = set()
                for _, layer_b in scope_stack:
                    for b in layer_b:
                        if b not in seen_b:
                            seen_b.add(b)
                            brackets.append(b)
                for b in re.findall(r"\[([^\]]+)\]", binders_part):
                    if b not in seen_b:
                        seen_b.add(b)
                        brackets.append(b)

                # Split premises and final conclusion
                arrow_parts = split_top_level_arrows(type_part)
                final_concl = arrow_parts[-1]
                arrow_premises = arrow_parts[:-1]
                binder_premises = extract_paren_premises(binders_part)
                all_premises = binder_premises + arrow_premises

                concl_head = extract_head_symbol(final_concl)

                thm_id += 1
                thm_rows.append(
                    (
                        thm_id,
                        full_name,
                        short_name,
                        kind,
                        domain,
                        module,
                        1 if domain in PLUMBING_DOMAINS else 0,
                        json.dumps(brackets, ensure_ascii=False),
                        len(brackets),
                        json.dumps(all_premises, ensure_ascii=False),
                        len(all_premises),
                        final_concl,
                        concl_head,
                        len(final_concl),
                        header[:500],
                    )
                )

                for p_idx, p_text in enumerate(all_premises):
                    p_head = extract_head_symbol(p_text)
                    if p_head:
                        prem_rows.append((thm_id, p_idx, p_head, p_text))

                i = j

        cur.executemany(
            "INSERT INTO module_imports (src_module, src_domain, dst_module, dst_domain) VALUES (?, ?, ?, ?)",
            import_rows,
        )
        cur.executemany(
            """
            INSERT INTO theorems (
                id, full_name, short_name, kind, domain, module, is_plumbing,
                typeclasses_json, num_typeclasses, premises_json, num_premises,
                conclusion, concl_head, concl_len, raw_header
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            thm_rows,
        )
        cur.executemany(
            "INSERT INTO theorem_premises (theorem_id, idx, prem_head, prem_text) VALUES (?, ?, ?, ?)",
            prem_rows,
        )
        conn.commit()
        conn.close()

        return {
            "files_scanned": len(files),
            "import_edges": len(import_rows),
            "theorems_indexed": len(thm_rows),
            "premise_edges": len(prem_rows),
        }

    @staticmethod
    def _init_schema(conn: sqlite3.Connection) -> None:
        conn.executescript(
            """
            CREATE TABLE module_imports (
                src_module TEXT,
                src_domain TEXT,
                dst_module TEXT,
                dst_domain TEXT
            );
            CREATE INDEX idx_imp_domains ON module_imports (src_domain, dst_domain);

            CREATE TABLE theorems (
                id INTEGER PRIMARY KEY,
                full_name TEXT,
                short_name TEXT,
                kind TEXT,
                domain TEXT,
                module TEXT,
                is_plumbing INTEGER,
                typeclasses_json TEXT,
                num_typeclasses INTEGER,
                premises_json TEXT,
                num_premises INTEGER,
                conclusion TEXT,
                concl_head TEXT,
                concl_len INTEGER,
                raw_header TEXT
            );
            CREATE INDEX idx_thm_domain ON theorems (domain, is_plumbing);
            CREATE INDEX idx_thm_concl_head ON theorems (concl_head);

            CREATE TABLE theorem_premises (
                theorem_id INTEGER,
                idx INTEGER,
                prem_head TEXT,
                prem_text TEXT
            );
            CREATE INDEX idx_prem_head ON theorem_premises (prem_head);
            CREATE INDEX idx_prem_tid ON theorem_premises (theorem_id);
            """
        )
