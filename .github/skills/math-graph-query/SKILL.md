---
name: math-graph-query
description: Structured mathematical graph query tool over LeanCollider's 270k+ theorem index (PaperLib, GRH-compact, Discoveries, Lib patches). Use instead of plain grep whenever searching for theorems by premise/conclusion role, one-way theorems missing an iff characterization, proof depth, cross-module bridges, definitions, or concept statistics.
---

# Math Graph Query (`symbolic_discover.py query`)

Use `python3 symbolic_discover.py query <subcommand>` to perform **structure-aware mathematical research** across `data/main_theorems.db` (270k+ theorems across `paperlib`, `grh-compact`, `discoveries`, `lib-patches`).

## Why prefer this over plain `grep`

Plain `grep` searches raw text and cannot distinguish:
1. **Premise vs. Conclusion**: `grep IntegrableOn` returns thousands of lemmas that only *assume* `IntegrableOn` as a hypothesis; `query search --conclusion IntegrableOn` returns only theorems whose *conclusion* establishes integrability.
2. **Logical shape (`↔` vs `→`)**: `query upgrade-targets` specifically hunts deep one-way theorems (`proof_lines >= 35`, no `↔`, no matching `*_iff` in the same file)—the highest-leverage targets for upgrading sufficient conditions into exact characterizations.
3. **Proof depth**: results are ranked by `proof_lines DESC`, filtering out 1-line trivial wrappers so substantive main theorems surface first.
4. **Module & cross-module structure**: `module-profile` and `bridge` give instant holographic summaries and verify whether two modules are genuinely disconnected (`direct_overlap: 0`).

Reserve `grep` / file reads for inspecting exact Lean syntax and proof details *after* you have identified target modules with `query`.

---

## Subcommands & High-Leverage Workflows

### 1. Hunt one-way upgrade targets (`upgrade-targets`)
Find deep theorems (`proof_lines >= N`) that only prove one direction (`→`) and lack a matching `_iff` theorem in the same file.
**Prefer structural predicate combinations (`--conclusion "Pred1,Pred2"`) over surface formula tokens (`∏`, `Ioo`, `^`)**, because substantive theorems usually hide formula details behind named definitions (e.g. `selbergAbsKernel`):
```bash
# Best: zero-keyword structural query (finds all deep one-way integrability theorems on product domains)
python3 symbolic_discover.py query upgrade-targets \
  --conclusion "IntegrableOn,Set.pi" \
  --min-lines 20 --limit 15

# Optional: combine conclusion predicate with broad domain/topic keywords
python3 symbolic_discover.py query upgrade-targets \
  --conclusion IntegrableOn \
  --domain Analysis \
  --text "Kernel|Polytope|Simplex|Beta" \
  --min-lines 30 --limit 15
```

### 2. Structured theorem search (`search`)
Combine premise concepts, conclusion concepts, logical shape, proof depth, corpus source, domain, and keyword filters (`comma = AND`, `| = OR`):
```bash
python3 symbolic_discover.py query search \
  --premise "IsUpperSet|IsLowerSet" \
  --conclusion IntegrableOn \
  --shape any \
  --min-lines 20 \
  --limit 15
```
Key flags:
- `--premise C1,C2` / `--conclusion C1,C2` / `--concept C1,C2` (supports short names like `orderPolytope` or qualified names, and `A|B` OR)
- `--text "K1|K2,K3"` (case-insensitive match across theorem name, file path, and signature)
- `--shape {any,iff,implication}`
- `--min-lines N` / `--max-lines N`
- `--source paperlib,grh-compact,discoveries,lib-patches`
- `--domain Analysis,NumberTheory,...`
- `--exclude C1,C2` (exclude noisy predicates)
- `--json` (machine-readable output)

### 3. Holographic module overview (`module-profile`)
Inspect a module or directory prefix without reading dozens of `.lean` files—lists exported definitions, `(↔ vs →)` counts, top premise/conclusion concepts, deepest theorems, and sibling files:
```bash
python3 symbolic_discover.py query module-profile SelbergIntegral/Cluster --top 10
```

### 4. Cross-module / cross-concept bridge analysis (`bridge`)
Check whether two modules or concepts are isolated (`direct_overlap: 0`) and discover their shared rare concepts (ranked by IDF) and aligned conclusion predicates:
```bash
python3 symbolic_discover.py query bridge PosetIntegral SelbergIntegral --limit 12
```

### 5. Definition lookup (`defs`)
Find `def` / `structure` / `class` / `inductive` declarations without theorem/proof noise:
```bash
python3 symbolic_discover.py query defs orderPolytope
```

### 6. Concept diagnostic (`concept-stats`)
Check in 0.1s whether a concept is a generic Mathlib utility or a rare domain anchor, plus its premise-vs-conclusion ratio and deepest theorems:
```bash
python3 symbolic_discover.py query concept-stats IsLowerSet
```

---

## Recommended Research Loop for Strengthening or Discovery

1. **Profile the target**: run `query module-profile <module>` and `query concept-stats <key_concept>` to separate genuine domain anchors from generic Mathlib predicates.
2. **Hunt homologous modules & upgrade targets (structure first!)**: start with `--conclusion "<CorePred>,<DomainType>"` (e.g. `"IntegrableOn,Set.pi"`) in `query upgrade-targets` rather than `--text` on raw formula symbols (`∏`, `∑`, `Ioo`), which miss theorems that encapsulate formulas inside `def`s.
3. **Verify cross-module novelty**: run `query bridge <module_A> <module_B>` to confirm `direct_overlap: 0` and identify alignment points.
4. **Inspect exact Lean signatures**: only now read the specific `.lean` files surfaced by `query`, then validate literature novelty with `python3 symbolic_discover.py check-novelty`.

## Common Pitfalls to Avoid
- **Do not query surface notation with `--text` (e.g. `--text "Ioo,∏"`)**: named kernels/operators hide notation inside `def` bodies. Query the *conclusion predicate + structural type* via `--conclusion` / `--premise` instead, or use `query defs <pattern>` to inspect definitions.
- **Do not trust raw co-occurrence of generic predicates (`IsLowerSet`, `MeasurableSet`, `ContinuousOn`)**: always check `query concept-stats <pred>` first—if its domains are scattered and `mathlib_df` is high, exclude it with `--exclude` or require a second domain-specific concept.
