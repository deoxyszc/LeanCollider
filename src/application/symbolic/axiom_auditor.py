from __future__ import annotations

import os
import re
import shlex
import subprocess
import tempfile
from pathlib import Path
from typing import Any

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)\b")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\b")
PUBLIC_THM_RE = re.compile(
    r"^\s*(?:@\[.*?\]\s*)*(?:public\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z0-9_.']+)\b"
)
PRIVATE_RE = re.compile(r"^\s*(?:@\[.*?\]\s*)*private\b")
LOCAL_AXIOM_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.M)
AXIOM_LINE_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.DOTALL,
)
NO_AXIOM_LINE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


def _strip_block_comments(code: str) -> str:
    """Remove nested Lean `/- ... -/` block comments while preserving line structure."""
    out: list[str] = []
    depth = 0
    i = 0
    n = len(code)
    while i < n:
        if code[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and code[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(code[i])
            i += 1
        else:
            if code[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def extract_public_theorems(code: str, max_decls: int = 20) -> list[str]:
    """Extract fully-qualified names of non-private theorem/lemma declarations."""
    ns_stack: list[str] = []
    decls: list[str] = []
    seen: set[str] = set()

    for line in _strip_block_comments(code).splitlines():
        if line.lstrip().startswith("--"):
            continue
        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = END_RE.match(line)
        if m_end and ns_stack:
            target = m_end.group(1)
            if not target or ns_stack[-1] == target:
                ns_stack.pop()
            continue
        if PRIVATE_RE.match(line):
            continue
        m_thm = PUBLIC_THM_RE.match(line)
        if m_thm:
            raw = m_thm.group(1)
            if ns_stack and not raw.startswith("_root_.") and not raw.startswith(ns_stack[-1] + "."):
                full = ".".join([*ns_stack, raw])
            else:
                full = raw.removeprefix("_root_.")
            if full not in seen:
                seen.add(full)
                decls.append(full)
                if len(decls) >= max_decls:
                    break
    return decls


def parse_print_axioms_output(output: str) -> dict[str, list[str]]:
    """Parse Lean `#print axioms` output into `{decl_name: [axiom, ...]}`."""
    result: dict[str, list[str]] = {}
    for m in NO_AXIOM_LINE_RE.finditer(output):
        result[m.group(1)] = []
    for m in AXIOM_LINE_RE.finditer(output):
        decl = m.group(1)
        raw_list = m.group(2)
        axioms = [tok.strip() for tok in raw_list.split(",") if tok.strip()]
        result[decl] = axioms
    return result


def evaluate_axiom_map(axiom_map: dict[str, list[str]]) -> tuple[bool, list[str]]:
    """Verify every audited declaration depends only on standard Lean axioms."""
    if not axiom_map:
        return False, ["no audited declarations found"]
    forbidden: list[str] = []
    for decl, axioms in axiom_map.items():
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if bad:
            forbidden.append(f"{decl}: {bad}")
    return len(forbidden) == 0, forbidden


def audit_lean_file(
    lean_file: Path,
    work_dir: Path,
    env: dict[str, str] | None = None,
    timeout: int = 210,
) -> dict[str, Any]:
    """
    Compile `lean_file` and recursively audit transitive axioms (penetrating all imported
    external libraries) by appending `#print axioms` for every public theorem/lemma.
    """
    if not lean_file.exists():
        return {
            "audit_ok": False,
            "compile_ok": False,
            "audited_decls": {},
            "forbidden_axioms": [f"file not found: {lean_file}"],
            "compile_log": f"Candidate file not found: {lean_file}",
        }

    code = lean_file.read_text(encoding="utf-8", errors="ignore")
    if LOCAL_AXIOM_RE.search(code):
        return {
            "audit_ok": False,
            "compile_ok": False,
            "audited_decls": {},
            "forbidden_axioms": ["file declares custom `axiom`"],
            "compile_log": "Rejected: custom `axiom` declaration is not allowed.",
        }

    decls = extract_public_theorems(code)
    if not decls:
        return {
            "audit_ok": False,
            "compile_ok": False,
            "audited_decls": {},
            "forbidden_axioms": ["no public theorem/lemma declarations found to audit"],
            "compile_log": "Rejected: no public theorem/lemma found for transitive axiom audit.",
        }

    # Build temporary audited file in the same directory so relative imports/paths match
    audit_lines = ["\n-- [auto-axiom-audit]"] + [f"#print axioms {d}" for d in decls]
    run_env = (env or os.environ).copy()
    run_env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{run_env.get('PATH', '')}"

    fd, tmp_name = tempfile.mkstemp(prefix=".audit_", suffix=".lean", dir=str(lean_file.parent))
    tmp_path = Path(tmp_name)
    extra_dirs = [lean_file.parent.resolve()]
    local_olean = lean_file.parent.resolve().parent / "local_olean"
    if local_olean.is_dir():
        extra_dirs.append(local_olean)
    prefix_path = ":".join(str(p) for p in extra_dirs)
    shell_cmd = f'LEAN_PATH={shlex.quote(prefix_path)}:"$LEAN_PATH" exec lean {shlex.quote(str(tmp_path))}'
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(code)
            f.write("\n".join(audit_lines) + "\n")

        proc = subprocess.run(
            ["lake", "env", "sh", "-c", shell_cmd],
            cwd=str(work_dir),
            env=run_env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return {
            "audit_ok": False,
            "compile_ok": False,
            "audited_decls": {},
            "forbidden_axioms": [f"lean compile/audit timed out after {timeout}s"],
            "compile_log": f"Lean compile/audit timed out after {timeout}s.",
        }
    finally:
        tmp_path.unlink(missing_ok=True)

    compile_log = (proc.stdout + "\n" + proc.stderr).strip()
    has_sorry_warn = ("sorryAx" in compile_log) or ("declaration uses 'sorry'" in compile_log)
    compile_ok = (proc.returncode == 0) and (not has_sorry_warn)
    axiom_map = parse_print_axioms_output(compile_log)
    axioms_clean, forbidden = evaluate_axiom_map(axiom_map)
    audit_ok = compile_ok and axioms_clean

    return {
        "audit_ok": audit_ok,
        "compile_ok": compile_ok,
        "audited_decls": axiom_map,
        "forbidden_axioms": forbidden,
        "compile_log": compile_log,
    }
