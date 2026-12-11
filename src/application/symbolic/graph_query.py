from __future__ import annotations

import json
import math
import re
import sqlite3
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from src.application.symbolic.frontier_miner import extract_concepts
from src.application.symbolic.subgraph_miner import (
    is_valid_bridge_concept,
    split_signature_directed,
)


def _split_csv(value: str | None) -> list[str]:
    if not value:
        return []
    return [part.strip() for part in value.split(",") if part.strip()]


def _has_iff(sig: str) -> bool:
    return "↔" in sig or "<->" in sig or " Iff " in sig


def _shape_of(sig: str) -> str:
    return "iff" if _has_iff(sig) else "implication"


def _match_text_clauses(haystack: str, clauses: list[str]) -> bool:
    """
    Each clause in `clauses` is AND-ed; within a clause, `a|b` is OR-ed (case-insensitive).
    """
    if not clauses:
        return True
    low = haystack.lower()
    for clause in clauses:
        alts = [a.strip().lower() for a in clause.split("|") if a.strip()]
        if alts and not any(a in low for a in alts):
            return False
    return True


def _concept_matches(concept_set: set[str], required: list[str]) -> bool:
    """
    Match each required concept against `concept_set`.
    Supports exact match or suffix match after `.` (e.g. `orderPolytope` matches `MultipleZeta.orderPolytope`).
    """
    if not required:
        return True
    for req in required:
        alts = [a.strip() for a in req.split("|") if a.strip()]
        if not alts:
            continue
        matched_any = False
        for alt in alts:
            suffix = "." + alt
            if alt in concept_set or any(c == alt or c.endswith(suffix) for c in concept_set):
                matched_any = True
                break
        if not matched_any:
            return False
    return True


def _extract_all_sig_concepts(sig: str) -> tuple[set[str], set[str], set[str]]:
    prem, concl = split_signature_directed(sig)
    raw = {c for c in extract_concepts(sig) if is_valid_bridge_concept(c)}
    return prem, concl, prem | concl | raw


@dataclass
class TheoremHit:
    id: int
    source: str
    domain: str
    file: str
    name: str
    proof_lines: int
    shape: str  # "iff" | "implication"
    premise_concepts: list[str]
    conclusion_concepts: list[str]
    signature: str


class MathGraphQuery:
    """
    Structured mathematical graph query engine over `main_theorems.db` (and optionally `mathlib_index.db`).
    Designed to outperform plain `grep` via premise/conclusion separation, logical shape (`iff` vs `implication`),
    proof-depth ranking, cross-corpus definition lookup, module profiling, and 1-2 hop cross-module bridging.
    """

    def __init__(self, main_db: Path, mathlib_db: Path | None = None) -> None:
        self.main_db = main_db
        self.mathlib_db = mathlib_db

    def _connect(self) -> sqlite3.Connection:
        if not self.main_db.exists():
            raise FileNotFoundError(f"Graph database not found: {self.main_db}")
        return sqlite3.connect(self.main_db)

    def _has_column(self, conn: sqlite3.Connection, table: str, col: str) -> bool:
        return any(r[1] == col for r in conn.execute(f"PRAGMA table_info({table})"))

    def _has_table(self, conn: sqlite3.Connection, table: str) -> bool:
        row = conn.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (table,)
        ).fetchone()
        return row is not None

    def _resolve_indexed_concepts(self, conn: sqlite3.Connection, queries: list[str]) -> set[str]:
        """Resolve short or full concept names (with optional `a|b` OR) into exact `main_concepts.concept` values."""
        resolved: set[str] = set()
        for q in queries:
            for alt in (a.strip() for a in q.split("|") if a.strip()):
                rows = conn.execute(
                    "SELECT DISTINCT concept FROM main_concepts WHERE concept = ? OR concept LIKE ? LIMIT 50",
                    (alt, f"%.{alt}"),
                ).fetchall()
                for (c,) in rows:
                    resolved.add(c)
        return resolved

    def search_theorems(
        self,
        *,
        premise: str | None = None,
        conclusion: str | None = None,
        any_concept: str | None = None,
        text: str | None = None,
        exclude: str | None = None,
        shape: str = "any",
        min_lines: int = 0,
        max_lines: int | None = None,
        source: str | None = None,
        domain: str | None = None,
        file_pattern: str | None = None,
        limit: int = 20,
    ) -> list[dict[str, Any]]:
        prem_req = _split_csv(premise)
        concl_req = _split_csv(conclusion)
        any_req = _split_csv(any_concept)
        text_clauses = _split_csv(text)
        excl_req = _split_csv(exclude)
        sources = _split_csv(source)
        domains = _split_csv(domain)

        conn = self._connect()
        has_source = self._has_column(conn, "main_theorems", "source")
        src_expr = "COALESCE(mt.source, 'paperlib')" if has_source else "'paperlib'"

        where_clauses: list[str] = ["mt.proof_lines >= ?"]
        params: list[Any] = [min_lines]

        if max_lines is not None:
            where_clauses.append("mt.proof_lines <= ?")
            params.append(max_lines)
        if sources and has_source:
            ph = ",".join("?" for _ in sources)
            where_clauses.append(f"COALESCE(mt.source, 'paperlib') IN ({ph})")
            params.extend(sources)
        if domains:
            ph = ",".join("?" for _ in domains)
            where_clauses.append(f"mt.domain IN ({ph})")
            params.extend(domains)
        if file_pattern:
            where_clauses.append("LOWER(mt.rel_file) LIKE ?")
            params.append(f"%{file_pattern.lower()}%")
        if shape == "iff":
            where_clauses.append("(mt.signature LIKE '%↔%' OR mt.signature LIKE '%<->%')")
        elif shape == "implication":
            where_clauses.append("(mt.signature NOT LIKE '%↔%' AND mt.signature NOT LIKE '%<->%')")

        # Pre-filter with SQL LIKE on signature/name/rel_file for text clauses without OR
        for clause in text_clauses:
            if "|" not in clause:
                pat = f"%{clause.lower()}%"
                where_clauses.append(
                    "(LOWER(mt.name) LIKE ? OR LOWER(mt.rel_file) LIKE ? OR LOWER(mt.signature) LIKE ?)"
                )
                params.extend([pat, pat, pat])

        # Use concept index when possible to avoid full table scans on 270k rows
        join_sql = ""
        first_concept_group = prem_req[:1] or concl_req[:1] or any_req[:1]
        if first_concept_group:
            resolved = self._resolve_indexed_concepts(conn, first_concept_group)
            if resolved:
                ph = ",".join("?" for _ in resolved)
                join_sql = "JOIN main_concepts mc ON mc.thm_id = mt.id"
                where_clauses.append(f"mc.concept IN ({ph})")
                params.extend(sorted(resolved))
            else:
                # Fallback to signature substring filter if concept wasn't indexed (e.g. high-df or raw token)
                alts = [a.strip() for a in first_concept_group[0].split("|") if a.strip()]
                if alts:
                    or_sql = " OR ".join("mt.signature LIKE ?" for _ in alts)
                    where_clauses.append(f"({or_sql})")
                    params.extend([f"%{a}%" for a in alts])

        # Also add lightweight SQL prefilters for remaining concept clauses
        for req in (prem_req + concl_req + any_req)[1:]:
            alts = [a.strip() for a in req.split("|") if a.strip()]
            if alts:
                or_sql = " OR ".join("mt.signature LIKE ?" for _ in alts)
                where_clauses.append(f"({or_sql})")
                params.extend([f"%{a}%" for a in alts])

        sql = f"""
            SELECT DISTINCT mt.id, {src_expr}, mt.domain, mt.rel_file, mt.name, mt.proof_lines, mt.signature
            FROM main_theorems mt
            {join_sql}
            WHERE {' AND '.join(where_clauses)}
            ORDER BY mt.proof_lines DESC, mt.id ASC
            LIMIT ?
        """
        # Fetch enough candidates for exact structural premise/conclusion verification in Python
        fetch_cap = max(limit * 15, 300)
        rows = conn.execute(sql, [*params, fetch_cap]).fetchall()
        conn.close()

        hits: list[dict[str, Any]] = []
        for tid, src, dom, rfile, name, plines, sig in rows:
            if text_clauses and not _match_text_clauses(f"{name} {rfile} {sig}", text_clauses):
                continue
            prem_set, concl_set, all_set = _extract_all_sig_concepts(sig)
            if prem_req and not _concept_matches(prem_set, prem_req):
                continue
            if concl_req and not _concept_matches(concl_set, concl_req):
                continue
            if any_req and not _concept_matches(all_set, any_req):
                continue
            if excl_req and _concept_matches(all_set, excl_req):
                continue

            hits.append(
                asdict(
                    TheoremHit(
                        id=tid,
                        source=src,
                        domain=dom,
                        file=rfile,
                        name=name,
                        proof_lines=plines,
                        shape=_shape_of(sig),
                        premise_concepts=sorted(prem_set)[:12],
                        conclusion_concepts=sorted(concl_set)[:12],
                        signature=sig[:260],
                    )
                )
            )
            if len(hits) >= limit:
                break

        return hits

    def find_upgrade_targets(
        self,
        *,
        conclusion: str | None = None,
        text: str | None = None,
        source: str | None = "paperlib",
        domain: str | None = None,
        file_pattern: str | None = None,
        min_lines: int = 35,
        limit: int = 20,
    ) -> list[dict[str, Any]]:
        """
        Scan for high-depth one-way theorems (`implication`, no `↔`) whose conclusion matches
        the target predicate/text and which have NO corresponding `*_iff` theorem in the same file.
        """
        candidates = self.search_theorems(
            conclusion=conclusion,
            text=text,
            shape="implication",
            min_lines=min_lines,
            source=source,
            domain=domain,
            file_pattern=file_pattern,
            limit=limit * 4,
        )
        if not candidates:
            return []

        conn = self._connect()
        files = sorted({c["file"] for c in candidates})
        ph = ",".join("?" for _ in files)
        iff_rows = conn.execute(
            f"""
            SELECT rel_file, name
            FROM main_theorems
            WHERE rel_file IN ({ph})
              AND (signature LIKE '%↔%' OR signature LIKE '%<->%' OR name LIKE '%_iff%')
            """,
            files,
        ).fetchall()
        conn.close()

        iff_by_file: dict[str, set[str]] = {}
        for rfile, iname in iff_rows:
            iff_by_file.setdefault(rfile, set()).add(iname.lower())

        results: list[dict[str, Any]] = []
        for c in candidates:
            base = c["name"].lower()
            existing_iffs = iff_by_file.get(c["file"], set())
            # Skip if the same file already has an obvious `<name>_iff` counterpart
            if any(base in iname or iname.replace("_iff", "") == base for iname in existing_iffs):
                continue
            c["same_file_iff_count"] = len(existing_iffs)
            results.append(c)
            if len(results) >= limit:
                break

        return results

    def module_profile(
        self,
        module_query: str,
        *,
        top_theorems: int = 15,
        source: str | None = None,
    ) -> dict[str, Any]:
        """Holographic summary of a module or directory prefix: definitions, top theorems, premise/conclusion profile, sibling files."""
        conn = self._connect()
        has_source = self._has_column(conn, "main_theorems", "source")
        src_expr = "COALESCE(source, 'paperlib')" if has_source else "'paperlib'"

        like_pat = f"%{module_query.replace('.', '/').lower()}%"
        where = ["LOWER(rel_file) LIKE ?"]
        params: list[Any] = [like_pat]
        if source and has_source:
            where.append("COALESCE(source, 'paperlib') = ?")
            params.append(source)

        rows = conn.execute(
            f"""
            SELECT id, {src_expr}, domain, rel_file, name, proof_lines, signature
            FROM main_theorems
            WHERE {' AND '.join(where)}
            ORDER BY proof_lines DESC, id ASC
            """,
            params,
        ).fetchall()

        defs: list[dict[str, Any]] = []
        if self._has_table(conn, "definitions"):
            def_rows = conn.execute(
                """
                SELECT source, domain, rel_file, name, full_name, body_concepts_json
                FROM definitions
                WHERE LOWER(rel_file) LIKE ?
                ORDER BY rel_file, name
                LIMIT 40
                """,
                (like_pat,),
            ).fetchall()
            for dsrc, ddom, dfile, dname, dfull, dbody in def_rows:
                defs.append(
                    {
                        "source": dsrc,
                        "domain": ddom,
                        "file": dfile,
                        "name": dname,
                        "full_name": dfull,
                        "body_concepts": json.loads(dbody)[:10] if dbody else [],
                    }
                )

        # Find sibling files in the same parent directory
        matched_files = sorted({r[3] for r in rows})
        siblings: list[str] = []
        if matched_files:
            parent_dir = str(Path(matched_files[0]).parent)
            if parent_dir and parent_dir != ".":
                sib_rows = conn.execute(
                    "SELECT DISTINCT rel_file FROM main_theorems WHERE rel_file LIKE ? ORDER BY rel_file LIMIT 30",
                    (f"{parent_dir}/%",),
                ).fetchall()
                siblings = [r[0] for r in sib_rows]
        conn.close()

        prem_counter: Counter[str] = Counter()
        concl_counter: Counter[str] = Counter()
        iff_count = 0
        imp_count = 0
        top_list: list[dict[str, Any]] = []

        for idx, (tid, src, dom, rfile, name, plines, sig) in enumerate(rows):
            p_set, c_set, _ = _extract_all_sig_concepts(sig)
            prem_counter.update(p_set)
            concl_counter.update(c_set)
            sh = _shape_of(sig)
            if sh == "iff":
                iff_count += 1
            else:
                imp_count += 1
            if idx < top_theorems:
                top_list.append(
                    {
                        "id": tid,
                        "source": src,
                        "domain": dom,
                        "file": rfile,
                        "name": name,
                        "proof_lines": plines,
                        "shape": sh,
                        "signature": sig[:240],
                    }
                )

        return {
            "module_query": module_query,
            "matched_files": matched_files[:20],
            "total_theorems": len(rows),
            "iff_count": iff_count,
            "implication_count": imp_count,
            "definitions": defs,
            "top_premise_concepts": prem_counter.most_common(12),
            "top_conclusion_concepts": concl_counter.most_common(12),
            "top_theorems": top_list,
            "sibling_files": siblings,
        }

    def _collect_side(self, conn: sqlite3.Connection, query: str, cap: int = 400) -> list[tuple[int, str, str, str, int, str]]:
        """Collect theorems belonging to a concept, file path fragment, or keyword."""
        has_source = self._has_column(conn, "main_theorems", "source")
        src_expr = "COALESCE(mt.source, 'paperlib')" if has_source else "'paperlib'"
        q_path = query.replace(".", "/").lower()
        q_low = query.lower()

        rows = conn.execute(
            f"""
            SELECT mt.id, {src_expr}, mt.rel_file, mt.name, mt.proof_lines, mt.signature
            FROM main_theorems mt
            WHERE LOWER(mt.rel_file) LIKE ? OR LOWER(mt.name) LIKE ? OR LOWER(mt.signature) LIKE ?
            ORDER BY mt.proof_lines DESC
            LIMIT ?
            """,
            (f"%{q_path}%", f"%{q_low}%", f"%{q_low}%", cap),
        ).fetchall()
        return rows

    def find_bridge(
        self,
        query_a: str,
        query_b: str,
        *,
        max_df: int = 800,
        limit: int = 12,
    ) -> dict[str, Any]:
        """Find shared non-trivial concepts, aligned conclusions, and direct/1-hop bridges between two modules or concepts."""
        conn = self._connect()
        side_a = self._collect_side(conn, query_a)
        side_b = self._collect_side(conn, query_b)
        total_thms = max(1, conn.execute("SELECT COUNT(*) FROM main_theorems").fetchone()[0])

        a_ids = {r[0] for r in side_a}
        b_ids = {r[0] for r in side_b}
        direct_overlap = [
            {"source": r[1], "file": r[2], "name": r[3], "proof_lines": r[4], "shape": _shape_of(r[5]), "signature": r[5][:220]}
            for r in side_a
            if r[0] in b_ids
        ][:limit]

        a_prem, a_concl, a_all = Counter(), Counter(), Counter()
        for r in side_a:
            p, c, a = _extract_all_sig_concepts(r[5])
            a_prem.update(p)
            a_concl.update(c)
            a_all.update(a)

        b_prem, b_concl, b_all = Counter(), Counter(), Counter()
        for r in side_b:
            p, c, a = _extract_all_sig_concepts(r[5])
            b_prem.update(p)
            b_concl.update(c)
            b_all.update(a)

        shared_all = set(a_all.keys()) & set(b_all.keys())
        df_map: dict[str, int] = {}
        if shared_all:
            ph = ",".join("?" for _ in shared_all)
            for c, cnt in conn.execute(
                f"SELECT concept, COUNT(*) FROM main_concepts WHERE concept IN ({ph}) GROUP BY concept",
                sorted(shared_all),
            ):
                df_map[c] = cnt
        conn.close()

        shared_ranked = []
        for c in shared_all:
            df = df_map.get(c, 0)
            if df > max_df:
                continue
            idf = round(math.log(total_thms / (1.0 + max(df, 1))), 3)
            shared_ranked.append(
                {
                    "concept": c,
                    "global_df": df,
                    "idf": idf,
                    "a_count": a_all[c],
                    "b_count": b_all[c],
                    "a_role": "concl" if a_concl[c] >= a_prem[c] else "prem",
                    "b_role": "concl" if b_concl[c] >= b_prem[c] else "prem",
                }
            )
        shared_ranked.sort(key=lambda x: (-x["idf"], -(x["a_count"] + x["b_count"]), x["concept"]))

        shared_conclusions = sorted(set(a_concl.keys()) & set(b_concl.keys()), key=lambda c: df_map.get(c, 10**9))

        return {
            "query_a": query_a,
            "query_b": query_b,
            "side_a_count": len(side_a),
            "side_b_count": len(side_b),
            "direct_overlap": direct_overlap,
            "shared_rare_concepts": shared_ranked[:limit],
            "shared_conclusion_predicates": shared_conclusions[:12],
            "top_a": [
                {"file": r[2], "name": r[3], "proof_lines": r[4], "shape": _shape_of(r[5]), "signature": r[5][:200]}
                for r in side_a[:5]
            ],
            "top_b": [
                {"file": r[2], "name": r[3], "proof_lines": r[4], "shape": _shape_of(r[5]), "signature": r[5][:200]}
                for r in side_b[:5]
            ],
        }

    def find_defs(
        self,
        pattern: str,
        *,
        source: str | None = None,
        limit: int = 25,
    ) -> list[dict[str, Any]]:
        """Search mathematical definitions (`def`/`structure`/`class`/`inductive`) across corpora."""
        conn = self._connect()
        results: list[dict[str, Any]] = []
        like_pat = f"%{pattern.lower()}%"

        if self._has_table(conn, "definitions"):
            where = ["(LOWER(name) LIKE ? OR LOWER(full_name) LIKE ? OR LOWER(rel_file) LIKE ?)"]
            params: list[Any] = [like_pat, like_pat, like_pat]
            if source:
                where.append("source = ?")
                params.append(source)
            rows = conn.execute(
                f"""
                SELECT source, domain, rel_file, name, full_name, body_concepts_json
                FROM definitions
                WHERE {' AND '.join(where)}
                ORDER BY CASE WHEN LOWER(name) = ? THEN 0 ELSE 1 END, length(name), rel_file
                LIMIT ?
                """,
                [*params, pattern.lower(), limit],
            ).fetchall()
            for src, dom, rfile, name, full_name, body_json in rows:
                results.append(
                    {
                        "source": src,
                        "domain": dom,
                        "file": rfile,
                        "name": name,
                        "full_name": full_name,
                        "body_concepts": json.loads(body_json)[:10] if body_json else [],
                    }
                )
        conn.close()
        return results

    def concept_stats(self, concept: str, *, top_k: int = 8) -> dict[str, Any]:
        """Show cross-corpus frequency, premise vs conclusion ratio, and top deep theorems for a concept."""
        conn = self._connect()
        has_source = self._has_column(conn, "main_theorems", "source")
        src_expr = "COALESCE(mt.source, 'paperlib')" if has_source else "'paperlib'"

        resolved = sorted(self._resolve_indexed_concepts(conn, [concept]))
        if resolved:
            ph = ",".join("?" for _ in resolved)
            rows = conn.execute(
                f"""
                SELECT DISTINCT mt.id, {src_expr}, mt.domain, mt.rel_file, mt.name, mt.proof_lines, mt.signature
                FROM main_theorems mt
                JOIN main_concepts mc ON mc.thm_id = mt.id
                WHERE mc.concept IN ({ph})
                ORDER BY mt.proof_lines DESC
                LIMIT 500
                """,
                resolved,
            ).fetchall()
            exact_df = conn.execute(
                f"SELECT COUNT(DISTINCT thm_id) FROM main_concepts WHERE concept IN ({ph})",
                resolved,
            ).fetchone()[0]
        else:
            rows = conn.execute(
                f"""
                SELECT mt.id, {src_expr}, mt.domain, mt.rel_file, mt.name, mt.proof_lines, mt.signature
                FROM main_theorems mt
                WHERE mt.signature LIKE ?
                ORDER BY mt.proof_lines DESC
                LIMIT 500
                """,
                (f"%{concept}%",),
            ).fetchall()
            exact_df = len(rows)

        mathlib_df = None
        if self._has_table(conn, "core_concepts"):
            m_row = conn.execute(
                "SELECT mathlib_df FROM core_concepts WHERE concept = ?", (concept,)
            ).fetchone()
            if m_row:
                mathlib_df = m_row[0]
        conn.close()

        by_source: Counter[str] = Counter()
        by_domain: Counter[str] = Counter()
        as_premise = 0
        as_conclusion = 0
        iff_cnt = 0
        imp_cnt = 0
        top_thms: list[dict[str, Any]] = []

        for idx, (tid, src, dom, rfile, name, plines, sig) in enumerate(rows):
            by_source[src] += 1
            by_domain[dom] += 1
            p_set, c_set, _ = _extract_all_sig_concepts(sig)
            if _concept_matches(p_set, [concept]):
                as_premise += 1
            if _concept_matches(c_set, [concept]):
                as_conclusion += 1
            sh = _shape_of(sig)
            if sh == "iff":
                iff_cnt += 1
            else:
                imp_cnt += 1
            if idx < top_k:
                top_thms.append(
                    {
                        "source": src,
                        "domain": dom,
                        "file": rfile,
                        "name": name,
                        "proof_lines": plines,
                        "shape": sh,
                        "signature": sig[:220],
                    }
                )

        return {
            "query": concept,
            "resolved_concepts": resolved[:10],
            "total_indexed_hits": exact_df,
            "sampled_count": len(rows),
            "mathlib_df": mathlib_df,
            "by_source": dict(by_source),
            "top_domains": by_domain.most_common(8),
            "as_premise_in_sample": as_premise,
            "as_conclusion_in_sample": as_conclusion,
            "iff_in_sample": iff_cnt,
            "implication_in_sample": imp_cnt,
            "top_theorems": top_thms,
        }
