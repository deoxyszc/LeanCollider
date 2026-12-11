from __future__ import annotations

import argparse
import json
from pathlib import Path

from src.application.symbolic.candidate_meta import load_candidate_meta
from src.application.symbolic.corpus_ingestor import CorpusIngestor
from src.application.symbolic.cut_synthesizer import CutSynthesizer
from src.application.symbolic.frontier_miner import FrontierMiner
from src.application.symbolic.gap_miner import NearMissGapMiner
from src.application.symbolic.indexer import MathlibIndexer
from src.application.symbolic.main_theorem_miner import MainTheoremMiner
from src.application.symbolic.novelty_checker import NoveltyChecker
from src.application.symbolic.roundtrip_miner import RoundTripMiner
from src.application.symbolic.strengthen_miner import StrengthenMiner
from src.application.symbolic.subgraph_miner import SubgraphMiner

DEFAULT_MATHLIB = Path("data/mathlib4")
DEFAULT_DB = Path("data/mathlib_index.db")
DEFAULT_OUT = Path("data/symbolic_cuts.jsonl")
DEFAULT_GAPS_OUT = Path("data/nearmiss_gaps.jsonl")
DEFAULT_RT_OUT = Path("data/roundtrip_cuts.jsonl")
DEFAULT_PAPERLIB = Path("data/formal-papers")
DEFAULT_CONJECTURES = Path("data/formal-conjectures")
DEFAULT_FRONTIER_DB = Path("data/frontier_index.db")
DEFAULT_FRONTIER_OUT = Path("data/frontier_matches.jsonl")
DEFAULT_MAIN_DB = Path("data/main_theorems.db")
DEFAULT_MAIN_OUT = Path("data/main_collisions.jsonl")
DEFAULT_SUBGRAPH_OUT = Path("data/subgraph_candidates.jsonl")


def cmd_index(args: argparse.Namespace) -> None:
    indexer = MathlibIndexer(Path(args.mathlib), Path(args.db))
    stats = indexer.build()
    print("Indexed Mathlib into SQLite:")
    for k, v in stats.items():
        print(f"  {k}: {v:,}")


def cmd_bridges(args: argparse.Namespace) -> None:
    synth = CutSynthesizer(Path(args.db))
    bridges = synth.find_bridge_concepts(min_domains=args.min_domains)
    print(f"Found {len(bridges)} cross-domain bridge predicates (showing top {args.limit}):\n")
    for b in bridges[: args.limit]:
        print(
            f"  - {b['bridge']:<28} | prod={b['prod_count']:>4} ({len(b['prod_domains']):>2} doms) "
            f"| cons={b['cons_count']:>4} ({len(b['cons_domains']):>2} doms)"
        )
        print(f"      P: {', '.join(b['prod_domains'][:6])}")
        print(f"      C: {', '.join(b['cons_domains'][:6])}")


def cmd_synthesize(args: argparse.Namespace) -> None:
    synth = CutSynthesizer(Path(args.db))
    bridges = args.bridge if args.bridge else None
    candidates = synth.synthesize(
        max_direct_links=args.max_links,
        max_candidates=args.limit,
        per_bridge_limit=args.per_bridge,
        target_bridges=bridges,
    )
    out_path = Path(args.out)
    synth.save_jsonl(candidates, out_path)
    print(f"Synthesized {len(candidates)} cross-domain 2-hop cut candidates -> {out_path}\n")

    for idx, c in enumerate(candidates[: args.show], 1):
        print(
            f"[{idx:02d}] Score={c.score} | {c.domain_a}  --({c.bridge_head})-->  {c.domain_b} "
            f"| direct_links={c.direct_domain_links} | compress={c.compression_ratio}x"
        )
        print(f"     T1 ({c.t1_module} :: {c.t1_name})")
        print(f"        P1: {c.t1_premises}  ==>  M: {c.t1_conclusion}")
        print(f"     T2 ({c.t2_module} :: {c.t2_name})")
        print(f"        M: {c.t2_matched_premise}  &  P2: {c.t2_other_premises}  ==>  C: {c.t2_conclusion}")
        print(f"     CUT (eliminated `{c.bridge_head}`):")
        print(f"        {c.cut_premises}  ==>  {c.cut_conclusion}\n")


def cmd_gaps(args: argparse.Namespace) -> None:
    miner = NearMissGapMiner(Path(args.mathlib), Path(args.db))
    gaps = miner.mine(
        max_direct_links=args.max_links,
        min_unlocked=args.min_unlocked,
        max_results=args.limit,
    )
    out_path = Path(args.out)
    miner.save_jsonl(gaps, out_path)
    print(f"Mined {len(gaps)} high-leverage Near-Miss adapter gaps -> {out_path}\n")

    for idx, g in enumerate(gaps[: args.show], 1):
        print(
            f"[{idx:02d}] Score={g.score} | {g.obj_name} ({g.obj_domain})  ==>  {g.target_domain} "
            f"| direct_links={g.direct_domain_links} | unlocks={g.unlocked_count} thms"
        )
        print(f"     Has    : {g.existing_classes}")
        print(f"     Shared : {g.shared_classes}  |  MISSING 1: [{g.missing_class}]")
        for s in g.sample_theorems[:2]:
            print(f"       -> {s['name']} ({s['module']}): {s['conclusion']}")
        print()


def cmd_roundtrip(args: argparse.Namespace) -> None:
    miner = RoundTripMiner(Path(args.db))
    items = miner.mine(max_results=args.limit)
    out_path = Path(args.out)
    miner.save_jsonl(items, out_path)
    print(f"Mined {len(items)} Elementary->Machinery->Elementary round-trip cuts -> {out_path}\n")

    for idx, it in enumerate(items[: args.show], 1):
        print(
            f"[{idx:02d}] Score={it.score} | {it.domain_a}  --({it.hidden_machinery})-->  {it.domain_b}"
        )
        print(f"     T1 ({it.t1_module} :: {it.t1_name})")
        print(f"        {it.t1_premises}  ==>  {it.t1_middle}")
        print(f"     T2 ({it.t2_module} :: {it.t2_name})")
        print(f"        [{it.hidden_machinery}] & {it.t2_other_premises}  ==>  {it.t2_conclusion}")
        print(f"     ELEMENTARY CUT:  {it.elementary_premises}  ==>  {it.elementary_conclusion}\n")


def cmd_frontier_index(args: argparse.Namespace) -> None:
    miner = FrontierMiner(Path(args.paperlib), Path(args.conjectures), Path(args.db))
    stats = miner.build_index()
    print("Indexed DeepMind PaperLib + FormalConjectures into SQLite:")
    for k, v in stats.items():
        print(f"  {k}: {v:,}")


def cmd_frontier_match(args: argparse.Namespace) -> None:
    miner = FrontierMiner(Path(args.paperlib), Path(args.conjectures), Path(args.db))
    items = miner.match_conjectures(
        min_shared=args.min_shared,
        max_concept_df=args.max_df,
        limit=args.limit,
    )
    out_path = Path(args.out)
    miner.save_jsonl(items, out_path)
    print(f"Found {len(items)} PaperLib <-> Open Conjecture rare-concept bridges -> {out_path}\n")

    for idx, m in enumerate(items[: args.show], 1):
        print(f"[{idx:02d}] IDF-Score={m.score} | Shared rare concepts: {m.shared_concepts}")
        print(f"     OPEN CONJECTURE ({m.conj_file} :: {m.conj_name})")
        print(f"       {m.conj_sig[:180]}")
        print(f"     PAPERLIB [{m.paper_domain}] ({m.paper_file} :: {m.paper_thm_name})")
        print(f"       {m.paper_sig[:180]}\n")


def cmd_main_index(args: argparse.Namespace) -> None:
    miner = MainTheoremMiner(Path(args.paperlib), Path(args.db))
    stats = miner.build_index()
    print("Purified PaperLib top-level main theorems into SQLite:")
    for k, v in stats.items():
        if isinstance(v, int):
            print(f"  {k}: {v:,}")
        else:
            print(f"  {k}: {v}%")


def cmd_main_collide(args: argparse.Namespace) -> None:
    miner = MainTheoremMiner(Path(args.paperlib), Path(args.db))
    items = miner.collide(
        min_shared=args.min_shared,
        max_concept_df=args.max_df,
        limit=args.limit,
        complementary_only=not args.all_roles,
    )
    out_path = Path(args.out)
    miner.save_jsonl(items, out_path)
    print(f"Found {len(items)} cross-domain Main-Theorem collisions -> {out_path}\n")

    for idx, c in enumerate(items[: args.show], 1):
        print(
            f"[{idx:02d}] Score={c.score} | {c.dom_a} × {c.dom_b} "
            f"| Pattern: {c.role_pair} | Shared: {c.shared_concepts}"
        )
        print(f"     A ({c.file_a} :: {c.name_a})")
        print(f"       {c.sig_a[:170]}")
        print(f"     B ({c.file_b} :: {c.name_b})")
        print(f"       {c.sig_b[:170]}\n")


def _pick_hops(hops: int, hops_weights: str | None, seed: int | None) -> int:
    if not hops_weights:
        return hops
    import random

    choices: list[int] = []
    weights: list[float] = []
    for part in hops_weights.split(","):
        part = part.strip()
        if not part or ":" not in part:
            continue
        k_str, w_str = part.split(":", 1)
        k_val = int(k_str.strip())
        w_val = float(w_str.strip())
        if 2 <= k_val <= 6 and w_val > 0:
            choices.append(k_val)
            weights.append(w_val)
    if not choices:
        return hops
    rng = random.Random(seed)
    return rng.choices(choices, weights=weights, k=1)[0]


def cmd_subgraph_mine(args: argparse.Namespace) -> None:
    import random

    effective_seed = args.seed if args.seed is not None else random.SystemRandom().randrange(1, 2**31 - 1)
    miner = SubgraphMiner(Path(args.db))
    explored_path = None if args.ignore_explored else (Path(args.explored_file) if args.explored_file else None)
    chosen_hops = _pick_hops(args.hops, args.hops_weights, effective_seed)
    items = miner.mine(
        min_proof_lines=args.min_proof_lines,
        max_df=args.max_df,
        hops=chosen_hops,
        limit=args.limit,
        jitter=args.jitter,
        seed=effective_seed,
        domain_filter=args.domain,
        explored_file=explored_path,
        record_top=args.show if explored_path else 0,
    )
    out_path = Path(args.out)
    miner.save_jsonl(items, out_path)
    print(
        f"Seed: {effective_seed} | Mined {len(items)} K={chosen_hops} cross-domain directed subgraphs & 1-hole bridges -> {out_path}\n"
    )

    for idx, c in enumerate(items[: args.show], 1):
        dom_str = " × ".join(c.domains)
        src_str = "+".join(c.sources)
        print(
            f"[{idx:02d}] Score={c.score} | [{c.pattern}] {dom_str} "
            f"| src={src_str} | depth={c.total_proof_lines}L | ext={c.external_concept_count} | core={c.core_ratio:.0%}"
        )
        print(f"     Eliminated: {c.eliminated_concepts}")
        if c.hole_hint:
            print(f"     HOLE      : {c.hole_hint}")
        for node in c.nodes:
            print(f"     - {node['role']} [{node['domain']}] ({node['file']} :: {node['name']}, {node['proof_lines']}L)")
            print(f"         {node['signature']}")
        print()


def cmd_ingest(args: argparse.Namespace) -> None:
    ingestor = CorpusIngestor(Path(args.db))
    stats = ingestor.ingest_directory(
        source=args.source,
        root=Path(args.root),
        min_proof_lines=args.min_proof_lines,
    )
    print(f"Ingested corpus `{args.source}` from {args.root} into {args.db}:")
    for k, v in stats.items():
        print(f"  {k}: {v:,}")


def cmd_refresh_core(args: argparse.Namespace) -> None:
    ingestor = CorpusIngestor(Path(args.db))
    total = ingestor.refresh_core_concepts(Path(args.mathlib_db))
    print(f"Refreshed core_concepts table in {args.db} from {args.mathlib_db}: {total:,} core concepts")


def cmd_strengthen_search(args: argparse.Namespace) -> None:
    frontier_db = Path(args.frontier_db) if args.frontier_db else None
    miner = StrengthenMiner(Path(args.db), frontier_db=frontier_db)
    report = miner.search(
        target_file=Path(args.target),
        min_proof_lines=args.min_proof_lines,
        max_df=args.max_df,
        per_direction=args.per_direction,
    )
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")

    prof = report["profile"]
    print(f"Target: {prof['target_file']} ({prof['decl_count']} public decls)")
    print(f"Active rare concepts ({len(report['active_concepts'])}): {report['active_concepts'][:15]}\n")
    for idx, h in enumerate(report["hits"], 1):
        print(
            f"[{idx:02d}] [{h['direction']}] Score={h['score']} | [{h['source']}:{h['domain']}] "
            f"Shared={h['shared_concepts']}"
        )
        print(f"     {h['file']} :: {h['name']} ({h['proof_lines']}L)")
        print(f"     {h['signature']}\n")


def cmd_check_novelty(args: argparse.Namespace) -> None:
    terms = list(args.term or [])
    if not terms and args.meta_file:
        terms, _ = load_candidate_meta(Path(args.meta_file), min_groups=1)
    if not terms:
        raise SystemExit("error: provide at least one --term or --meta-file")

    checker = NoveltyChecker()
    report = checker.check(
        terms,
        max_results=args.max_results,
        use_cache=not args.no_cache,
        openalex_only=args.openalex_only,
    )
    print(f"Query     : {'  AND  '.join(f'({t})' for t in report.query_terms)}")
    print(f"arXiv hits: {report.arxiv_total}  |  OpenAlex hits: {report.openalex_total}")
    print(f"Signal    : {report.signal}\n")
    for idx, h in enumerate(report.top_hits, 1):
        cite_str = f" | cites={h.citations}" if h.citations is not None else ""
        print(f"  [{idx:02d}] ({h.source}, {h.year}{cite_str}) {h.title}")
        print(f"       {h.url}")
        if h.abstract_snippet:
            print(f"       {h.abstract_snippet}...")
        print()


def main() -> None:
    parser = argparse.ArgumentParser(description="Symbolic Cross-Domain Cut Synthesizer for Mathlib")
    sub = parser.add_subparsers(dest="command", required=True)

    p_idx = sub.add_parser("index", help="Index Mathlib .lean files into SQLite")
    p_idx.add_argument("--mathlib", default=str(DEFAULT_MATHLIB))
    p_idx.add_argument("--db", default=str(DEFAULT_DB))
    p_idx.set_defaults(func=cmd_index)

    p_br = sub.add_parser("bridges", help="List top cross-domain bridge predicates")
    p_br.add_argument("--db", default=str(DEFAULT_DB))
    p_br.add_argument("--min-domains", type=int, default=3)
    p_br.add_argument("--limit", type=int, default=20)
    p_br.set_defaults(func=cmd_bridges)

    p_syn = sub.add_parser("synthesize", help="Run 2-hop cross-domain cut elimination")
    p_syn.add_argument("--db", default=str(DEFAULT_DB))
    p_syn.add_argument("--out", default=str(DEFAULT_OUT))
    p_syn.add_argument("--max-links", type=int, default=2, help="Max direct import links between domains")
    p_syn.add_argument("--limit", type=int, default=40)
    p_syn.add_argument("--per-bridge", type=int, default=3)
    p_syn.add_argument("--show", type=int, default=12)
    p_syn.add_argument("--bridge", action="append", help="Specific bridge predicate(s) to target")
    p_syn.set_defaults(func=cmd_synthesize)

    p_gap = sub.add_parser("gaps", help="Mine high-leverage Near-Miss adapter gaps (missing 1 typeclass)")
    p_gap.add_argument("--mathlib", default=str(DEFAULT_MATHLIB))
    p_gap.add_argument("--db", default=str(DEFAULT_DB))
    p_gap.add_argument("--out", default=str(DEFAULT_GAPS_OUT))
    p_gap.add_argument("--max-links", type=int, default=1, help="Max direct import links between domains")
    p_gap.add_argument("--min-unlocked", type=int, default=3, help="Min theorems unlocked by bridging gap")
    p_gap.add_argument("--limit", type=int, default=30)
    p_gap.add_argument("--show", type=int, default=12)
    p_gap.set_defaults(func=cmd_gaps)

    p_rt = sub.add_parser("roundtrip", help="Mine Elementary -> High-Machinery -> Elementary cuts")
    p_rt.add_argument("--db", default=str(DEFAULT_DB))
    p_rt.add_argument("--out", default=str(DEFAULT_RT_OUT))
    p_rt.add_argument("--limit", type=int, default=30)
    p_rt.add_argument("--show", type=int, default=12)
    p_rt.set_defaults(func=cmd_roundtrip)

    p_fi = sub.add_parser("frontier-index", help="Index DeepMind PaperLib + FormalConjectures")
    p_fi.add_argument("--paperlib", default=str(DEFAULT_PAPERLIB))
    p_fi.add_argument("--conjectures", default=str(DEFAULT_CONJECTURES))
    p_fi.add_argument("--db", default=str(DEFAULT_FRONTIER_DB))
    p_fi.set_defaults(func=cmd_frontier_index)

    p_fm = sub.add_parser("frontier-match", help="Match PaperLib theorems against open conjectures")
    p_fm.add_argument("--paperlib", default=str(DEFAULT_PAPERLIB))
    p_fm.add_argument("--conjectures", default=str(DEFAULT_CONJECTURES))
    p_fm.add_argument("--db", default=str(DEFAULT_FRONTIER_DB))
    p_fm.add_argument("--out", default=str(DEFAULT_FRONTIER_OUT))
    p_fm.add_argument("--min-shared", type=int, default=2)
    p_fm.add_argument("--max-df", type=int, default=300)
    p_fm.add_argument("--limit", type=int, default=30)
    p_fm.add_argument("--show", type=int, default=12)
    p_fm.set_defaults(func=cmd_frontier_match)

    p_mi = sub.add_parser("main-index", help="Purify top-level main theorems from PaperLib (Stage 1)")
    p_mi.add_argument("--paperlib", default=str(DEFAULT_PAPERLIB))
    p_mi.add_argument("--db", default=str(DEFAULT_MAIN_DB))
    p_mi.set_defaults(func=cmd_main_index)

    p_mc = sub.add_parser("main-collide", help="Collide cross-domain main theorems by complementary roles (Stage 2)")
    p_mc.add_argument("--paperlib", default=str(DEFAULT_PAPERLIB))
    p_mc.add_argument("--db", default=str(DEFAULT_MAIN_DB))
    p_mc.add_argument("--out", default=str(DEFAULT_MAIN_OUT))
    p_mc.add_argument("--min-shared", type=int, default=2)
    p_mc.add_argument("--max-df", type=int, default=80)
    p_mc.add_argument("--limit", type=int, default=30)
    p_mc.add_argument("--show", type=int, default=10)
    p_mc.add_argument("--all-roles", action="store_true", help="Include non-complementary role pairs")
    p_mc.set_defaults(func=cmd_main_collide)

    p_sg = sub.add_parser("subgraph-mine", help="Mine K-hop cross-domain directed subgraphs and 1-hole bridges")
    p_sg.add_argument("--db", default=str(DEFAULT_MAIN_DB))
    p_sg.add_argument("--out", default=str(DEFAULT_SUBGRAPH_OUT))
    p_sg.add_argument("--min-proof-lines", type=int, default=12)
    p_sg.add_argument("--max-df", type=int, default=50)
    p_sg.add_argument("--hops", type=int, default=3, help="Number of distinct-domain theorem nodes K (2..6, default 3)")
    p_sg.add_argument(
        "--hops-weights",
        default=None,
        help="Optional weighted random K distribution, e.g. '2:0.05,3:0.55,4:0.30,5:0.10' (overrides --hops)",
    )
    p_sg.add_argument("--limit", type=int, default=30)
    p_sg.add_argument("--show", type=int, default=8)
    p_sg.add_argument("--jitter", type=float, default=0.0, help="Random multiplicative score noise in [0, 0.95] for run-to-run diversity")
    p_sg.add_argument("--seed", type=int, default=None, help="Optional RNG seed for exact replay (auto-generated and printed if omitted)")
    p_sg.add_argument("--ignore-explored", action="store_true", help="Ignore explored-file history (useful when replaying a --seed)")
    p_sg.add_argument("--domain", default=None, help="Optional domain filter (require at least one node in this domain)")
    p_sg.add_argument("--explored-file", default=None, help="Optional path to record/skip previously surfaced subgraph fingerprints")
    p_sg.set_defaults(func=cmd_subgraph_mine)

    p_ing = sub.add_parser("ingest", help="Incrementally ingest an external Lean 4 corpus into main_theorems.db")
    p_ing.add_argument("--source", required=True, help="Corpus source tag (e.g. grh-compact, discoveries)")
    p_ing.add_argument("--root", required=True, help="Directory or file containing .lean sources")
    p_ing.add_argument("--db", default=str(DEFAULT_MAIN_DB))
    p_ing.add_argument("--min-proof-lines", type=int, default=4)
    p_ing.set_defaults(func=cmd_ingest)

    p_rc = sub.add_parser("refresh-core", help="Sync Mathlib core_concepts table into main_theorems.db")
    p_rc.add_argument("--db", default=str(DEFAULT_MAIN_DB))
    p_rc.add_argument("--mathlib-db", default=str(DEFAULT_DB))
    p_rc.set_defaults(func=cmd_refresh_core)

    p_st = sub.add_parser("strengthen-search", help="Search upstream/downstream neighbors and open conjectures around a target .lean file")
    p_st.add_argument("--target", required=True, help="Path to target .lean file to strengthen")
    p_st.add_argument("--db", default=str(DEFAULT_MAIN_DB))
    p_st.add_argument("--frontier-db", default=str(DEFAULT_FRONTIER_DB))
    p_st.add_argument("--out", default=None, help="Optional JSON output path")
    p_st.add_argument("--min-proof-lines", type=int, default=12)
    p_st.add_argument("--max-df", type=int, default=120)
    p_st.add_argument("--per-direction", type=int, default=5)
    p_st.set_defaults(func=cmd_strengthen_search)

    p_nv = sub.add_parser("check-novelty", help="Check literature co-occurrence via free arXiv + OpenAlex APIs")
    p_nv.add_argument(
        "--term",
        action="append",
        help="Concept group (comma-separated synonyms, repeat --term for AND)",
    )
    p_nv.add_argument(
        "--meta-file",
        help="Path to structured candidate_meta.json containing `novelty_terms`",
    )
    p_nv.add_argument("--max-results", type=int, default=4)
    p_nv.add_argument("--no-cache", action="store_true")
    p_nv.add_argument("--openalex-only", action="store_true", help="Query OpenAlex only (avoids arXiv 429 rate limits)")
    p_nv.set_defaults(func=cmd_check_novelty)

    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
