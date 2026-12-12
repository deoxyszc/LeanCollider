# LeanCollider

**English** | [简体中文](./README.zh-CN.md)

A **forward, cross-domain Lean 4 mathematical discovery engine** refactored from `auto-res/LeanConjecturer`.

Rather than starting from a human-posed conjecture and searching backward for a proof, LeanCollider builds on a **continuously updated, large-scale formal corpus** (Mathlib 4, DeepMind `PaperLib`, OpenAI `openai/math`, `FormalConjectures`, `grh-compact`, and self-generated discoveries). It combines **zero-token structured graph mining & query tools**, **modular `.olean` incremental proving**, **transitive Lean 4 axiom auditing**, **literature novelty checking**, and **strict multi-track review** to surface concise, verifiable cross-domain theorems directly from existing formal mathematics.

> **Three-Track Output Separation (Compact Index + Per-Item Detail Pages)**:
> - **Formalized Discoveries (`Tier S++ / S+ / S / A / B`)**: [DISCOVERIES.md](./DISCOVERIES.md) & [discoveries/](./discoveries/) (0 `sorry`, transitive standard-axiom audit, non-degenerate `example` witnesses; supports multi-file packages)
> - **Library Formalization Patches (`Lib`)**: [lib_patches/](./lib_patches/) (fills upstream formalization gaps and is ingested back into the graph, excluded from the discovery index)
> - **Open Conjectures (`C-Tier S++ / S+ / S / A / B`)**: [CONJECTURES.md](./CONJECTURES.md) & [conjectures/](./conjectures/) (only when all buildable infrastructure is in place and a genuine mathematical bottleneck remains; must type-check in Lean 4 with concrete `example` witnesses and counterexample stress-testing; never ingested into the proved-theorem graph)

---

## Core Paradigm: Dual Engines (Seed Sampling × Iterative Strengthening)

LeanCollider is designed to uncover non-obvious cross-domain connections across large formal libraries and grow them into clean, standalone mathematical results through two complementary engines:

### 1. Engine I · Stochastic Multi-Hop Seed Sampling (Exploration: New Families `D-xxx`)
Deterministic static ranking over a large directed theorem graph repeatedly surfaces the same top hub nodes, hiding the vast majority of cross-domain connections. `subgraph-mine` addresses this via **reproducible stochastic sampling**:
- **Full-reserve weighted shuffling**: samples entry points across the entire theorem reserve to avoid head-node monopoly.
- **Weighted random hop count (`--hops-weights`)**: dynamically samples $K \in [3, 6]$ cross-domain hops to balance tight mid-range bridges with longer-range combinations.
- **Controlled score jitter (`--jitter`) & soft cooldown (`--explored-file`)**: previously surfaced subgraph fingerprints decay softly (`0.45^seen`) rather than being permanently banned, preventing repetition while allowing rich intersections to spawn multiple distinct lines of inquiry.
- **100% deterministic `--seed` replay**: every run prints its RNG seed for exact cross-process reproduction.

### 2. Engine II · Cyclic Iterative Strengthening (Exploitation: Family Evolution `D-xxx → D-xxx.1 → D-xxx.2`)
High-extensibility seeds enter limitation-driven iterative refinement:
- **Structured Graph Radar (`math-graph-query` Skill)**: queries theorems by **premise vs. conclusion role**, **logical shape (`↔` vs. one-way `→`)**, and **proof depth (`proof_lines`)** to locate disconnected homologous modules and one-way upgrade targets without relying on brittle surface notation.
- **Limitation-driven problem generation**: each round examines the exact gap left by the previous generation (e.g., testing whether an obstruction still holds under tighter structural constraints), pivots tools or constructs counterexamples, and formalizes the next self-contained step.
- **Checkpointed progression**: every verified round is archived, pushed, and ingested into the graph immediately so prior gains are permanently preserved.

---

## Two Core Workflows

### Workflow A: Cross-Domain Exploration (Explore & Discover)

```mermaid
flowchart LR
    DB[("Continuously Updated SQLite Graph<br/>Mathlib / PaperLib / OpenAI Math / grh-compact")] -->|"0-token K-Hop / 1-Hole Sampling"| Pool["Candidate Subgraph Pool"]
    Pool --> Advisor["Advisor<br/>math-graph-query Skill<br/>Triage + Blueprint"]
    Advisor -->|"0 worthy candidates"| Stop0(["Early Stop"])
    Advisor -->|"Dynamic Fan-Out 1~3 Branches"| Prover["Parallel Provers<br/>Modular Helper*.olean Compilation"]
    Prover --> Verifier["Hard Gate Verifier (0-token)<br/>Transitive Axiom Audit + example + OpenAlex"]
    Verifier -->|"Failed"| Prover
    Verifier -->|"Passed"| Referee["Referee<br/>10-Point Pure-Math Rubric (Formalization = 0 weight)"]
    Referee -->|"Rejected"| Reject(["Reject"])
    Referee -->|"Approved"| Archivist["Archivist<br/>Detail Page + git push"]
    Archivist -->|"Tier S/A/B & Lib ingest"| DB
    Archivist -->|"Conjecture (no ingest)"| Conj[("CONJECTURES.md")]
```

### Workflow B: Cyclic Iterative Strengthening

```mermaid
flowchart LR
    Seed["Baseline Discovery<br/>e.g. discoveries/D005_1_..."] --> Advisor["Advisor<br/>math-graph-query Skill<br/>Autonomous Step Sizing"]
    Advisor -->|"Ceiling Reached"| StopA(["Graceful Stop"])
    Advisor -->|"Focused Step Blueprint"| Prover["Prover<br/>Incremental Helper*.olean Reuse"]
    Prover --> Verifier["Hard Gate Verifier (0-token)<br/>Transitive Axioms + example + OpenAlex"]
    Verifier -->|"Failed"| Prover
    Verifier -->|"Passed"| Referee["Referee<br/>4D Pure-Math Delta + Extensibility Score"]
    Referee -->|"Duplicate / No Gain"| StopR(["Stop Without Archiving"])
    Referee -->|"Non-Duplicate Gain"| Archivist["Archivist<br/>Family Numbering D-xxx.1/.2 + ingest + push"]
    Archivist --> Gate{"Score Gain ≥ +0.2<br/>& Extensible & Under Iter Cap?"}
    Gate -->|"Yes: Next Generation"| Advisor
    Gate -->|"No: Converged / Cap Reached"| Done(["Complete"])
```

---

## Key Capabilities

1. **Structured Mathematical Graph Query CLI & Agent Skill (`symbolic_discover.py query`)**
   - Implemented in [graph_query.py](./src/application/symbolic/graph_query.py) and packaged as a standard Agent Skill in [.github/skills/math-graph-query/SKILL.md](./.github/skills/math-graph-query/SKILL.md):
     - `query upgrade-targets`: finds deep one-way theorems (`→`) lacking a matching `_iff` characterization in the same file.
     - `query search`: filters by `--premise`, `--conclusion`, `--shape {iff,implication}`, `--min-lines`, `--source`, and `--domain`.
     - `query module-profile` / `query bridge` / `query defs` / `query concept-stats`: instant module summaries, zero-overlap cross-module bridge analysis, definition lookup, and generic-predicate diagnostics.
2. **Modular `.olean` Incremental Compilation & Transitive Axiom Auditing**
   - [axiom_auditor.py](./src/application/symbolic/axiom_auditor.py) automatically mounts the candidate directory (and `data/local_olean`) onto `LEAN_PATH` and recursively audits `#print axioms` across all imported libraries, strictly enforcing `{propext, Classical.choice, Quot.sound}` with zero `sorryAx` and zero custom axioms.
3. **Strict Pure-Math Evaluation & Honest Novelty Checking**
   - **Formalization carries 0 score weight** (pass/fail verification gate only); the 10-point 4-dimension rubric evaluates pure mathematics (`Originality 35%`, `Depth 30%`, `Simplicity & Generality 20%`, `Sharpness & Reuse 15%`), anchored on a logarithmic scale (`Tier B 5.0–6.9`, `Tier A 7.0–8.4`, `Tier S 8.5–9.0`, `Tier S+ 9.1–9.5`, `Tier S++ 9.6–10.0`), alongside a standalone **Extensibility** score.
   - [novelty_checker.py](./src/application/symbolic/novelty_checker.py) reports failed API queries (HTTP 429/503 or timeouts) explicitly as `UNKNOWN` rather than `0 hits`.

---

## Upstream Corpora & Index Acquisition

The graph index aggregates upstream open-source Lean 4 repositories alongside local self-expanding discoveries (and supports adding any new Lean 4 corpus via `ingest`):

| Corpus | Upstream Repository | Local Directory (gitignored) | Role |
| :--- | :--- | :--- | :--- |
| **Mathlib 4** | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | `data/mathlib4` | Core mathematical vocabulary (`core_concepts`) and standard theorem base |
| **PaperLib** | [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | `data/formal-papers` | Research-paper formalization corpus (continuously synced) |
| **OpenAI Math** | [openai/math](https://github.com/openai/math) (`lean/OAI`) | `data/openai-math` | Formalized research manuscripts across major mathematical disciplines |
| **FormalConjectures** | [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | `data/formal-conjectures` | Open conjecture index for frontier matching |
| **GRH-compact** | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (`grh-compact`) | `data/grh-lean` | Compact large-scale formalization in analytic number theory & arithmetic geometry |
| **Discoveries & Lib** | `discoveries/` & `lib_patches/` in this repo | Tracked in git | Verified discoveries & library patches ingested back into the graph |

### Quick Acquisition (Choose One)

- **Option A (Fastest, Recommended)**: Download the daily cloud-built SQLite graph indexes from the **[graph-index-latest](https://github.com/deoxyszc/LeanCollider/releases/tag/graph-index-latest)** GitHub Release (`main_theorems.db.gz`, `mathlib_index.db.gz`, `frontier_index.db.gz`) and decompress into `data/`.
- **Option B (Build locally from source)**:
  ```bash
  mkdir -p data
  git clone --depth 1 https://github.com/leanprover-community/mathlib4.git data/mathlib4
  git clone --depth 1 https://github.com/google-deepmind/formal-papers.git data/formal-papers
  git clone --depth 1 https://github.com/google-deepmind/formal-conjectures.git data/formal-conjectures
  git clone --depth 1 --filter=blob:none --sparse https://github.com/lsernau/grh-lean.git data/grh-lean
  git -C data/grh-lean sparse-checkout set grh-compact
  git clone --depth 1 --filter=blob:none --sparse https://github.com/openai/math.git data/openai-math
  git -C data/openai-math sparse-checkout set lean/OAI
  ```

---

## Quick Start (`symbolic_discover.py`)

The unified CLI [symbolic_discover.py](./symbolic_discover.py) has **zero third-party Python dependencies** (standard library `python3` only):

```bash
# 1. Build / incrementally update graph indexes
python3 symbolic_discover.py index
python3 symbolic_discover.py main-index
python3 symbolic_discover.py refresh-core
python3 symbolic_discover.py ingest --source discoveries --root discoveries

# 2. Structured mathematical graph queries (outperforms plain grep)
python3 symbolic_discover.py query upgrade-targets \
  --conclusion "IntegrableOn,Set.pi" --min-lines 20
python3 symbolic_discover.py query search \
  --premise "IsUpperSet|IsLowerSet" --conclusion IntegrableOn --min-lines 20
python3 symbolic_discover.py query module-profile SelbergIntegral/Cluster --top 10
python3 symbolic_discover.py query bridge PosetIntegral SelbergIntegral
python3 symbolic_discover.py query defs orderPolytope
python3 symbolic_discover.py query concept-stats IsLowerSet

# 3. Stochastic K-Hop cross-domain subgraph & 1-Hole mining (with deterministic --seed replay)
python3 symbolic_discover.py subgraph-mine \
  --hops-weights "3:0.40,4:0.40,5:0.15,6:0.05" \
  --jitter 0.25 \
  --explored-file data/explored_subgraphs.txt \
  --max-df 50 --show 8

# 4. Literature co-occurrence check (OpenAlex + arXiv)
python3 symbolic_discover.py check-novelty \
  --meta-file data/tmp/candidate_meta.json \
  --openalex-only --max-results 4
```

### Run Unit Tests

```bash
python3 -m unittest discover -s tests -p "test_*.py" -v
```

---

## Repository Layout

```text
LeanCollider/
├── symbolic_discover.py               # Zero-dependency unified CLI entry point
├── README.md                          # English documentation (default)
├── README.zh-CN.md                    # Chinese documentation
├── DISCOVERIES.md                     # Verified discovery index (Tier S++/S+/S/A/B)
├── CONJECTURES.md                     # Open conjecture index (C-Tier S++/S+/S/A/B)
├── discoveries/                       # Verified Lean 4 sources & per-item detail pages
├── conjectures/                       # Open conjecture Lean 4 statements & detail pages
├── lib_patches/                       # Upstream formalization patches (ingested only)
├── .github/
│   ├── skills/
│   │   └── math-graph-query/SKILL.md  # Structured math graph query Agent Skill
│   └── workflows/                     # Unit-test CI + daily cloud graph-index Release
├── src/application/symbolic/          # Graph indexing, querying, mining, auditing & novelty checking
├── tests/                             # Unit tests (unittest)
└── data/                              # Local corpora & SQLite indexes (gitignored)
```

---

## Roadmap (With Dedicated Compute / Full Precompiled `.olean` Caches)

To keep local setup lightweight, the current version parses `.lean` source files in pure Python and only compiles upstream `.olean` dependencies on demand. When full precompiled `.olean` caches become available:

1. **Kernel-Level Elaborated Symbol Indexer**: Load precompiled `.olean` binaries via ~50 lines of Lean 4 metaprogramming to extract `ConstantInfo.type.getUsedConstants` and `ConstantInfo.value.getUsedConstants`, eliminating regex aliasing/notation noise and enabling instant cross-module imports.
2. **Proof-Body Tool Coupling & Structural Analogy Retrieval**: Combine elaborated proof-body co-citations (strictly excluding shared proprietary imports) with de-lexicalized proof-mechanism descriptors to detect deeper cross-domain technique transfers.
3. **Automatic Local `.olean` Cache (`data/local_olean/`)**: Precompile archived `discoveries/` and `lib_patches/` on ingest for one-line reuse across strengthening generations.

---

## Requirements & Legacy Compatibility

- **Python 3.11+** (no third-party packages required for `symbolic_discover.py`)
- **Lean 4 (`elan` / `lake`)** for local kernel verification and axiom auditing
- Original `auto-res/LeanConjecturer` scripts ([generation.py](./generation.py), [problem_prepare.py](./problem_prepare.py)) remain available for legacy compatibility.
