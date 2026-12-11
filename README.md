# LeanCollider

基于 `auto-res/LeanConjecturer` 深度重构的**前向（Forward）跨领域 Lean 4 自动数学发现引擎**。

与传统“先拍大猜想、再倒推找证明”的范式相反，LeanCollider 立足于数十万条已验证的形式化定理地基（Mathlib 4、DeepMind `PaperLib`、`FormalConjectures`、`grh-compact` 及自产定理），通过 **0-token 结构化数学图谱查询 Skill + 分模块 `.olean` 增量构造 + Lean 4 传递公理审计 + 免费文献查重 + 10 分制多轨审稿**，让新定理、新结构与高价值开放猜想从底层证明中逐代前向生长出来。

> **三轨成果沉淀（索引表 + 独立详情页分离）**：
> - **正式新发现（`Tier S++ / S+ / S / A / B`）**：[DISCOVERIES.md](./DISCOVERIES.md) 及 [discoveries/](./discoveries/)（0 `sorry` + 传递公理审计 + 非退化 `example`；含多文件目录打包）
> - **形式化库补全（`Lib`）**：[lib_patches/](./lib_patches/)（补齐上游库缺口并静默回灌图谱，不写入发现榜）
> - **开放猜想（`C-Tier S++ / S+ / S / A / B`）**：[CONJECTURES.md](./CONJECTURES.md) 及 [conjectures/](./conjectures/)（仅在可补基础设施完备、卡在真正数学瓶颈时准入；须过类型检查、附具体 `example` 与反例压测，绝不回灌已证图谱）

---

## 跨界对撞玩法：如何从潜在跨界中发现新命题

LeanCollider 的核心目标，是帮使用者在 50 万+ 条跨学科形式化定理中**捕捉原本难以察觉的潜在跨界关联**，并顺着这些关联生长出简洁、原创的新命题。整体玩法分为两级推进：

1. **第一级 · 0-token 静态图谱“摆圆桌”**
   - **随机多跳对撞（`subgraph-mine`）**：按 `3~6`-hop 沿稀缺概念桥接，自动把原本分散在 3 个以上一级学科目录里的硬核定理拉到同一张桌子上（例如沿 `IncidenceAlgebra + IsUpperTriangular` 自动拼出 `Order × Combinatorics × LinearAlgebra` 三域链条）；
   - **结构定向雷达（`query upgrade-targets` / `query bridge`）**：不靠表面字面关键词，而是按“前提/结论逻辑角色 + 单向缺口（无 `↔`）+ 证明深度”直接定位零直接重叠但结论形态天然对齐的跨模块桥梁（例如以 `--conclusion "IntegrableOn,Set.pi"` 零剧透命中 `PosetIntegral × SelbergIntegral`）。
2. **第二级 · 借势跨出更远一跳，消元提炼新命题**
   - 站在图谱摆好的跨学科切口上，用 `math-graph-query` Skill 快速透视各模块全貌、剔除同名泛词假桥接，顺势把外部领域成熟的不变量或工具嫁接进来（例如借图论色数 $\chi$ 刻画偏序关联代数的对合分解宽度，或将序凸商偏序 $P/K$ 接入复参数多面体积分的留数分裂）；
   - 通过 Lean 4 内核验真并消去中间脚手架，得到陈述极简的新命题，回灌进图谱后继续作为下一代跨界碰撞的垫脚石。

### 为什么引入“定理抽卡”机制？

在 50 万+ 条定理的庞大图谱里，如果只做确定性静态排序，每次输出都会死锁在同一批 Top 10 热门节点上，其余十万级跨界矿脉永远不见天日。为此 `subgraph-mine` 引入了**可复现的“定理抽卡”采样**：
- **全矿区加权洗牌**：打破头部垄断，让十万级候补跨界入口都有机会被抽中；
- **动态随机跳数（`--hops-weights`）**：按概率在 `3~6`-hop 之间抽样，平衡稳健的中距融合与偶发的远距奇遇；
- **受控扰动（`--jitter`）+ 软衰减冷却（`--explored-file`）**：已抽过的子图指纹按 `0.45^seen` 软衰减而非永久拉黑，既防重复刷屏，又允许极品方向二次深挖；
- **100% 确定性 `--seed` 回放**：每次抽卡输出种子号，凭 `--seed` 即可跨进程精确复现任意一手“神抽”，兼顾探索多样性与科研可复现性。

---

## 两套核心工作流

### 工作流 A：跨领域探索发现流（Explore & Discover）

从 27 万+ 定理图谱中按 $K$-Hop 跨领域有向子图与 1-Hole 断口抽样，经导师排雷动态扇出 0–3 路并行攻关、横向 PK 审稿并三轨回灌：

```mermaid
flowchart LR
    DB[(270k+ SQLite 图谱基座<br/>Mathlib / PaperLib / grh-compact)] -->|0-token K-Hop / 1-Hole| Pool[候选子图池]
    Pool --> Advisor[数学导师 Advisor<br/>挂载 math-graph-query Skill<br/>排雷 + 选题 + 开题蓝图]
    Advisor -->|0 路值得做| Stop0([提前止损结案])
    Advisor -->|动态扇出 1~3 路| Prover[多路并行证明者<br/>分模块 Helper*.olean 增量编译]
    Prover --> Verifier[硬门禁验证器 0-token<br/>传递公理审计 + 非退化 example + OpenAlex 查重]
    Verifier -->|未通过| Prover
    Verifier -->|通过| Referee[冷面审稿人 Referee<br/>10 分制 4 维打分 + 横向 PK]
    Referee -->|不达标| Reject([拒绝结案])
    Referee -->|批准分流| Archivist[归档员 Archivist<br/>生成详情页 + git push]
    Archivist -->|Tier S/A/B & Lib 回灌| DB
    Archivist -->|Conjecture 不回灌| Conj[(CONJECTURES.md)]
```

### 工作流 B：定向螺旋强化流（Cyclic Strengthening）

围绕已有发现（如 `L002 → D003 (6.5) → D004 (7.8) → ...`），由导师自主判断可否升级及合理步幅，每轮聚焦 1 个稳妥可落地的核心台阶，过审即落袋归档，满足进步门槛自动进入下一轮螺旋爬坡：

```mermaid
flowchart LR
    Seed[已有基准定理<br/>如 discoveries/D004_.../] --> Advisor[数学导师 Advisor<br/>主动调用 math-graph-query Skill<br/>自主判断能否升级与步幅]
    Advisor -->|已触顶 / 无空间| StopA([优雅结案])
    Advisor -->|单轮稳妥蓝图| Prover[主力证明者 Prover<br/>复用旧版 .olean + 分模块增量编译]
    Prover --> Verifier[硬门禁验证器 0-token<br/>传递公理 + example + OpenAlex]
    Verifier -->|未通过| Prover
    Verifier -->|通过| Referee[冷面审稿人 Referee<br/>对照上一轮 10 分制 4 维打分]
    Referee -->|重复或无新意| StopR([不入库并终止])
    Referee -->|不重复即入库| Archivist[归档员 Archivist<br/>独立详情页 + ingest 回灌 + git push]
    Archivist --> Gate{净涨 >= +0.3 分<br/>且未达 Tier S 且未超轮数上限?}
    Gate -->|是：携带新路径进入下一轮| Advisor
    Gate -->|否：已达 Tier S / 触顶 / 达上限| Done([凯旋 / 触顶结案])
```

---

## 核心能力亮点

1. **结构化数学图谱查询引擎 & Agent Skill（全面超越 `grep`）**
   - 提供 [graph_query.py](./src/application/symbolic/graph_query.py) 与标准 Agent Skill [.github/skills/math-graph-query/SKILL.md](./.github/skills/math-graph-query/SKILL.md)，支持按**前提 vs 结论分离**、**逻辑形态（`↔` vs 单向 `→`）**、**证明深度（`proof_lines`）**毫秒级查询 27 万+ 定理：
     - `query upgrade-targets`：一键扫出全库仅有单向充分性、缺少 `_iff` 的硬核半成品主定理；
     - `query search`：按 `--premise` / `--conclusion` / `--shape` / `--min-lines` 组合检索；
     - `query module-profile` / `query bridge` / `query defs` / `query concept-stats`：模块全息透视、跨模块零重叠桥接分析、纯定义速查与泛词排雷。
2. **$K$-Hop 跨领域有向子图与 1-Hole 断口挖掘（0 token）**
   - [subgraph_miner.py](./src/application/symbolic/subgraph_miner.py) 使用有界 DFS 跨 $K \in [2, 6]$ 个学科搜索有向消元链、闭环与 1-Hole 断口，过滤 `Fin.*`/`List.*` 等容器噪声，按压缩比排序，支持 `--hops-weights`、全矿区洗牌、软衰减冷却与 100% 确定性 `--seed` 回放。
3. **分模块 `.olean` 增量编译与传递公理硬门禁**
   - 长证明支持按逻辑分层拆出 `Helper*.lean` 并用 `lean -R "<dir>" -o` 预编 `.olean` 增量复用，大幅降低大证明迭代耗时；
   - [axiom_auditor.py](./src/application/symbolic/axiom_auditor.py) 自动挂载 `candidate.lean` 同目录（及 `data/local_olean`）至 `LEAN_PATH`，递归穿透所有外部及本地依赖执行 `#print axioms` 审计（严格仅允许 `[propext, Classical.choice, Quot.sound]`）。
4. **10 分制 4 维分级标尺（不膨胀对数刻度）**
   - **已证发现**（[DISCOVERIES.md](./DISCOVERIES.md)）：`9.6–10.0` `Tier S++`（千禧年/菲尔兹级）· `9.1–9.5` `Tier S+`（四大顶刊级）· `8.5–9.0` `Tier S`（一流专业期刊研究论文级）· `7.0–8.4` `Tier A`（硕士论文主定理/短注级）· `5.0–6.9` `Tier B`（高质量小命题）；
   - **开放猜想**（[CONJECTURES.md](./CONJECTURES.md)）：独立 4 维（可信度与实证压测 35% · 规范质量 25% · 核心瓶颈清晰度 20% · 潜在价值 20%），锚定 `C-Tier S++ / S+ / S / A / B`，严禁将“缺前置基础设施”当作猜想凑数。

---

## 数据源与索引获取

图谱基座整合了以下上游开源 Lean 4 语料库及本地自生长库（均支持通过 `ingest` 随时扩展新的外部 Lean 4 仓库）：

| 语料源 | 上游仓库 | 本地目录（gitignored） | 角色说明 |
| :--- | :--- | :--- | :--- |
| **Mathlib 4** | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | `data/mathlib4` | 基础数学核心概念词表（`core_concepts`）与标准定理底座 |
| **PaperLib** | [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | `data/formal-papers` | 科研论文级形式化定理主矿库（26.8 万+ 定理，跨 4.3 万+ 文件） |
| **FormalConjectures** | [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | `data/formal-conjectures` | 开放猜想索引库（用于前沿匹配与定向邻域检索） |
| **GRH-compact** | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (`grh-compact`) | `data/grh-lean` | 社区最新前沿大证明压缩版（解析数论 / 自守形式 / 算术几何） |
| **OpenAI Math** | [openai/math](https://github.com/openai/math) (`lean/OAI`) | `data/openai-math` | 300+ 前沿研究论文的形式化 Lean 4 库（19 万+ 文件，跨 35 个数学大类） |
| **Discoveries & Lib** | 本仓库 `discoveries/` & `lib_patches/` | 仓库内直接追踪 | 过审新发现与形式化补丁，自动回灌进图谱驱动多代螺旋生长 |

### 获取方式（二选一）

- **方式 A（最快，推荐）**：直接从本仓库 GitHub Releases 的 **[graph-index-latest](https://github.com/deoxyszc/LeanCollider/releases/tag/graph-index-latest)** 下载每日云端自动构建好的 SQLite 图谱（`main_theorems.db.gz`、`mathlib_index.db.gz`、`frontier_index.db.gz`），解压到 `data/` 即可立刻使用全部 `query` 与 `subgraph-mine` 命令（如需本机运行 Lean 4 验证，仍需本地具备 `data/formal-papers` 的 Lake 环境）。
- **方式 B（本机从源码建库）**：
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

## 快速上手（CLI：`symbolic_discover.py`）

核心 CLI [symbolic_discover.py](./symbolic_discover.py) **零第三方 Python 依赖**，直接使用 `python3` 运行：

```bash
# 1. 构建 / 增量更新图谱基座（也可直接从 GitHub Releases `graph-index-latest` 下载每日云端预构建库）
python3 symbolic_discover.py index                      # 索引本地 data/mathlib4
python3 symbolic_discover.py main-index                 # 提纯 data/formal-papers 主定理
python3 symbolic_discover.py refresh-core               # 同步 Mathlib 核心基础概念表
python3 symbolic_discover.py ingest \
  --source discoveries --root discoveries               # 增量吸收外部或本地 Lean 语料

# 2. 结构化数学图谱查询（推荐给导师/研究者替代 plain grep）
python3 symbolic_discover.py query upgrade-targets \
  --conclusion "IntegrableOn,Set.pi" --min-lines 20     # 零关键词直击跨模块单向升级金矿
python3 symbolic_discover.py query search \
  --premise "IsUpperSet|IsLowerSet" --conclusion IntegrableOn --min-lines 20
python3 symbolic_discover.py query module-profile SelbergIntegral/Cluster --top 10
python3 symbolic_discover.py query bridge PosetIntegral SelbergIntegral
python3 symbolic_discover.py query defs orderPolytope
python3 symbolic_discover.py query concept-stats IsLowerSet

# 3. K-Hop 跨领域有向子图 & 1-Hole 断口挖掘（支持加权随机跳数与确定性 --seed 回放）
python3 symbolic_discover.py subgraph-mine \
  --hops-weights "2:0.05,3:0.55,4:0.30,5:0.10" \
  --jitter 0.25 \
  --explored-file data/explored_subgraphs.txt \
  --max-df 50 --show 8

# 4. 免费学术文献查重（OpenAlex + arXiv，支持结构化 candidate_meta.json）
python3 symbolic_discover.py check-novelty \
  --meta-file data/tmp/candidate_meta.json \
  --openalex-only --max-results 4
```

### 运行单元测试

```bash
python3 -m unittest discover -s tests -p "test_*.py" -v
```

---

## 目录结构

```text
LeanCollider/
├── symbolic_discover.py               # 零依赖统一 CLI 入口
├── DISCOVERIES.md                     # 过审新发现总览索引（Tier S++/S+/S/A/B）
├── CONJECTURES.md                     # 开放猜想总览索引（C-Tier S++/S+/S/A/B）
├── discoveries/                       # 过审正式发现源码（单文件或 Dxxx_<slug>/ 多文件包）与独立 .md 详情页
├── conjectures/                       # 开放猜想陈述源码与独立 .md 详情页
├── lib_patches/                       # 形式化库补全积木（仅回灌图谱，不写发现榜）
├── .github/
│   ├── skills/
│   │   └── math-graph-query/SKILL.md  # 结构化数学图谱查询 Agent Skill
│   └── workflows/                     # CI 单测 + 每日云端构建 graph-index-latest Release
├── src/
│   └── application/
│       └── symbolic/
│           ├── indexer.py             # Mathlib 依赖与谓词图谱索引
│           ├── main_theorem_miner.py  # PaperLib 主定理提纯与角色分类
│           ├── corpus_ingestor.py     # 多仓库幂等增量吸收、定义表与核心概念同步
│           ├── graph_query.py         # 结构化数学图谱查询引擎（6 大子命令）
│           ├── subgraph_miner.py      # K-Hop 有向子图、1-Hole 断口与压缩比排序
│           ├── strengthen_miner.py    # 围绕目标 .lean 的上下游与近邻情报挖掘
│           ├── frontier_miner.py      # PaperLib × FormalConjectures 开放猜想匹配
│           ├── gap_miner.py           # Near-Miss 缺口适配器挖掘
│           ├── roundtrip_miner.py     # 初等 → 高阶工具 → 初等往返消元
│           ├── axiom_auditor.py       # 递归穿透外部与本地 .olean 的传递公理审计
│           ├── candidate_meta.py      # 结构化 candidate_meta.json 解析与泛词拦截
│           └── novelty_checker.py     # OpenAlex / arXiv 免费共现查重
├── tests/                             # 单元测试（unittest）
├── data/                              # 本地语料库与 SQLite 索引（已 gitignore）
├── generation.py                      # [Legacy] 原版单文件/多文件猜想生成脚本
└── problem_prepare.py                 # [Legacy] 原版单文件猜想准备脚本
```

---

## Roadmap（算力条件具备后的后续演进方向）

当前版本为了在普通个人开发机上零编译门槛运行，采用纯 Python 源码级解析来索引 4.3 万+ 个 `PaperLib` 文件（本地仅需按需编译少量上游 `.olean`）。在具备高配算力或上游提供全量预编译 `.olean` 缓存后，可平滑升级以下方向：

1. **Lean 4 内核级符号归一化索引（Elaborated `.olean` Indexer）**
   - 通过 ~50 行 Lean 4 元编程直接加载全量预编译 `.olean`，提取每条定理的 `ConstantInfo.type.getUsedConstants` 与 `ConstantInfo.value.getUsedConstants`；
   - 彻底消除源码正则中的别名分裂、语法糖漏检（如 `∫`）、声明边界与局部变量污染，使图谱检索达到 100% 编译器内核级精度，并让所有跨模块证明实现零 `lake build` 等待的秒级 `import`。
2. **证明体底层工具共引（Proof-Body Coupling）与中层证明模式类比**
   - 在严格排除直接/传递 `import` 依赖与共享专有子库的前提下，结合内核级 `value.getUsedConstants` 共引与硬核主定理的“去名词化证明机制卡”，系统化发掘表面符号零重合但底层招数同构的跨学科深层类比。
3. **本地 `discoveries/` 与 `lib_patches/` 自动预编缓存（`data/local_olean/`）**
   - 每次归档自动增量编出 `.olean`，让后续螺旋强化轮次一行 `import` 直接站到上一代发现的肩膀上。

---

## 本地环境要求

- **Python 3.11+**（运行 `symbolic_discover.py` 无需额外安装包）
- **Lean 4 (`elan` / `lake`)**：用于本机真实内核编译与公理审计
- 本地语料与 SQLite 索引存放于 `data/`（已在 `.gitignore` 中忽略）

## Legacy 兼容说明

原版 `auto-res/LeanConjecturer` 的单文件猜想生成脚本 [generation.py](./generation.py) 与 [problem_prepare.py](./problem_prepare.py) 仍保留在仓库根目录，如需使用可通过 `uv sync` 安装依赖并配置 `.env` 中的 API Key 后运行。
