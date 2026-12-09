from __future__ import annotations

import json
import re
import sqlite3
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path

from src.application.symbolic.indexer import PLUMBING_DOMAINS

# Substantive mathematical typeclasses (exclude low-level syntax/plumbing classes)
MATH_CLASSES = {
    "TopologicalSpace",
    "MetricSpace",
    "PseudoMetricSpace",
    "UniformSpace",
    "CompactSpace",
    "LocallyCompactSpace",
    "T2Space",
    "ConnectedSpace",
    "CompleteSpace",
    "SeparableSpace",
    "SecondCountableTopology",
    "MeasurableSpace",
    "MeasureSpace",
    "IsProbabilityMeasure",
    "IsFiniteMeasure",
    "SigmaFinite",
    "BorelSpace",
    "CompleteLattice",
    "DistribLattice",
    "BooleanAlgebra",
    "Frame",
    "LinearOrder",
    "WellFoundedLT",
    "Group",
    "CommGroup",
    "AddCommGroup",
    "Monoid",
    "CommMonoid",
    "Ring",
    "CommRing",
    "Field",
    "DivisionRing",
    "Module",
    "IsDomain",
    "NoZeroDivisors",
    "NormedAddCommGroup",
    "NormedRing",
    "NormedSpace",
    "InnerProductSpace",
    "StrictConvexSpace",
    "ProperSpace",
    "FiniteDimensional",
    "IsTopologicalGroup",
    "IsTopologicalRing",
    "Category",
    "MonoidalCategory",
    "Abelian",
    "Finite",
    "Countable",
}

INSTANCE_LINE_RE = re.compile(
    r"^(?:@\[.*?\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|scoped\s+|local\s+)*"
    r"instance\b([^\n]*)"
)

# Match `: ClassName (ObjName ...)` or `: ClassName ObjName`
INST_TARGET_RE = re.compile(
    r":\s*(?:[^:=]*?\b)?(" + "|".join(sorted(MATH_CLASSES, key=len, reverse=True)) + r")\s+"
    r"(?:\(([^()]+)\)|([A-Z][A-Za-z0-9_.']*))"
)


@dataclass
class BridgeGap:
    score: float
    obj_name: str
    obj_domain: str
    existing_classes: list[str]
    missing_class: str
    target_domain: str
    direct_domain_links: int
    shared_classes: list[str]
    unlocked_count: int
    sample_theorems: list[dict[str, str]]


class NearMissGapMiner:
    r"""
    Mines high-leverage Near-Miss gaps across Mathlib:
      Object X (in Domain A) has math typeclasses S_X.
      Theorems in distant Domain B require R_T such that:
        - |S_X ∩ R_T| >= 1  (genuine structural overlap, not noise)
        - |R_T \ S_X| == 1  (missing exactly ONE adapter/typeclass C_missing)
    Ranks `(X, C_missing, Domain B)` by unlock leverage and domain distance.
    """

    def __init__(self, mathlib_root: Path, db_path: Path) -> None:
        self.mathlib_root = mathlib_root
        self.db_path = db_path

    def _scan_object_instances(self) -> tuple[dict[str, set[str]], dict[str, Counter]]:
        """Extract `obj_head -> set of implemented MATH_CLASSES` and primary domain."""
        obj_classes: dict[str, set[str]] = defaultdict(set)
        obj_domains: dict[str, Counter] = defaultdict(Counter)

        mathlib_dir = self.mathlib_root / "Mathlib"
        for f in mathlib_dir.rglob("*.lean"):
            rel = f.relative_to(mathlib_dir)
            if len(rel.parts) < 2:
                continue
            domain = rel.parts[0]
            if domain in PLUMBING_DOMAINS:
                continue
            try:
                lines = f.read_text(encoding="utf-8", errors="ignore").splitlines()
            except Exception:
                continue

            for idx, line in enumerate(lines):
                if not INSTANCE_LINE_RE.match(line):
                    continue
                sig = " ".join(l.strip() for l in lines[idx : min(idx + 3, len(lines))])
                header = sig.split(":=", 1)[0].split("where", 1)[0]
                m = INST_TARGET_RE.search(header)
                if not m:
                    continue
                cls_name = m.group(1)
                raw_obj = (m.group(2) or m.group(3) or "").strip()
                if not raw_obj:
                    continue
                # Extract leading capitalized type constructor name (skip single-letter type vars like α, G, R)
                obj_head = raw_obj.split()[0].strip("()")
                if len(obj_head) < 3 or not obj_head[0].isupper():
                    continue
                if obj_head in {"Type", "Sort", "Prop", "Set", "Finset", "List", "Option", "Prod", "Sum", "Subtype", "Quotient"}:
                    continue
                obj_classes[obj_head].add(cls_name)
                obj_domains[obj_head][domain] += 1

        return obj_classes, obj_domains

    def _load_domain_links(self, conn: sqlite3.Connection) -> dict[tuple[str, str], int]:
        rows = conn.execute(
            """
            SELECT src_domain, dst_domain, COUNT(DISTINCT src_module)
            FROM module_imports
            WHERE src_domain != dst_domain
            GROUP BY src_domain, dst_domain
            """
        ).fetchall()
        links: dict[tuple[str, str], int] = defaultdict(int)
        for a, b, cnt in rows:
            pair = (a, b) if a < b else (b, a)
            links[pair] += cnt
        return links

    def mine(
        self,
        max_direct_links: int = 2,
        min_unlocked: int = 3,
        max_results: int = 30,
    ) -> list[BridgeGap]:
        obj_classes, obj_domains = self._scan_object_instances()
        # Keep objects that have at least 2 substantive math classes (stronger structural anchor)
        rich_objects = {
            obj: (cls_set, obj_domains[obj].most_common(1)[0][0])
            for obj, cls_set in obj_classes.items()
            if len(cls_set) >= 2
        }

        conn = sqlite3.connect(self.db_path)
        domain_links = self._load_domain_links(conn)

        # Load theorems with >= 2 substantive MATH_CLASSES in their typeclass constraints
        rows = conn.execute(
            """
            SELECT full_name, domain, module, typeclasses_json, conclusion, concl_len
            FROM theorems
            WHERE is_plumbing = 0 AND num_typeclasses BETWEEN 2 AND 5 AND concl_len BETWEEN 15 AND 140
            """
        ).fetchall()
        conn.close()

        # Group theorems by (domain, frozenset(required_math_classes))
        thm_clusters: dict[tuple[str, frozenset[str]], list[dict[str, str]]] = defaultdict(list)
        for name, dom, mod, tc_json, concl, _ in rows:
            raw_tcs = json.loads(tc_json)
            req: set[str] = set()
            for tc in raw_tcs:
                # Extract known MATH_CLASSES from bracket constraint
                for tok in re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", tc):
                    if tok in MATH_CLASSES:
                        req.add(tok)
            if 2 <= len(req) <= 4:
                thm_clusters[(dom, frozenset(req))].append(
                    {"name": name, "module": mod, "conclusion": concl}
                )

        # Aggregate missing-one gaps: (obj, obj_dom, missing_cls, target_dom) -> unlocked theorems
        gap_map: dict[tuple[str, str, str, str], dict] = {}

        for obj, (s_x, dom_a) in rich_objects.items():
            for (dom_b, req_set), thms in thm_clusters.items():
                if dom_a == dom_b:
                    continue
                pair = (dom_a, dom_b) if dom_a < dom_b else (dom_b, dom_a)
                links = domain_links.get(pair, 0)
                if links > max_direct_links:
                    continue

                missing = req_set - s_x
                shared = req_set & s_x
                if len(missing) == 1 and len(shared) >= 1:
                    missing_cls = next(iter(missing))
                    key = (obj, dom_a, missing_cls, dom_b)
                    if key not in gap_map:
                        gap_map[key] = {
                            "shared": set(),
                            "links": links,
                            "thms": [],
                            "seen_names": set(),
                        }
                    gap_map[key]["shared"].update(shared)
                    for t in thms:
                        if t["name"] not in gap_map[key]["seen_names"]:
                            gap_map[key]["seen_names"].add(t["name"])
                            gap_map[key]["thms"].append(t)

        gaps: list[BridgeGap] = []
        for (obj, dom_a, missing_cls, dom_b), info in gap_map.items():
            count = len(info["thms"])
            if count < min_unlocked:
                continue
            links = info["links"]
            shared_list = sorted(info["shared"])
            # Leverage score: rewards 0-link distance, more shared structure, and higher unlock count
            sparsity_bonus = 40 if links == 0 else (25 if links == 1 else 10)
            score = round(sparsity_bonus + len(shared_list) * 18 + min(count, 80) * 1.2, 1)

            # Pick shortest, cleanest sample theorems
            samples = sorted(info["thms"], key=lambda x: len(x["conclusion"]))[:3]
            gaps.append(
                BridgeGap(
                    score=score,
                    obj_name=obj,
                    obj_domain=dom_a,
                    existing_classes=sorted(rich_objects[obj][0]),
                    missing_class=missing_cls,
                    target_domain=dom_b,
                    direct_domain_links=links,
                    shared_classes=shared_list,
                    unlocked_count=count,
                    sample_theorems=samples,
                )
            )

        gaps.sort(key=lambda x: (x.score, x.unlocked_count), reverse=True)
        # Diversify: at most 2 entries per object so one object doesn't dominate the report
        diverse: list[BridgeGap] = []
        obj_seen: Counter = Counter()
        for g in gaps:
            if obj_seen[g.obj_name] >= 2:
                continue
            obj_seen[g.obj_name] += 1
            diverse.append(g)
            if len(diverse) >= max_results:
                break
        return diverse

    @staticmethod
    def save_jsonl(gaps: list[BridgeGap], out_path: Path) -> None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8") as f:
            for g in gaps:
                f.write(json.dumps(asdict(g), ensure_ascii=False) + "\n")
