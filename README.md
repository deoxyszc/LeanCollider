# LeanCollider

基于 `auto-res/LeanConjecturer` 深度重构的**跨领域 Lean 4 自动数学发现引擎（形式化定理对撞机）**。

核心范式是以 **纯代码图谱分析（0 token）+ Lean 4 内核严格验真 + 免费文献查重 + 强模型冷面分级审稿** 为主线，从百万级形式化数学代码库（Mathlib 4、DeepMind `PaperLib`、`FormalConjectures` 及社区最新 Lean 证明库）中，通过**有向子图组合、1-Hole 填坑与消元压缩**，挖掘陈述简短、具备实质新数学增量的跨领域定理。

> 已通过 Lean 4 内核（0 `sorry` + 标准公理 + 非退化 `example`）与严格审稿的正式发现见 [DISCOVERIES.md](./DISCOVERIES.md) 及 [discoveries/](./discoveries/)。

---

## 核心工作流

1. **图谱基座与多仓库增量吸收（0 token）**
   - 将 Mathlib、`PaperLib` 以及外部新证明库（如 `grh-compact`、本地 `discoveries/`）解析为**有向接口图（前提概念 → 结论概念）**，同时索引 `def`/`structure`/`class`/`abbrev` 定义表与 Mathlib 核心基础概念表（`core_concepts`）。
2. **$K$-Hop 跨领域有向子图与 1-Hole 断口挖掘（0 token）**
   - 使用有界 DFS 跨 $K \in [2, 6]$ 个不同学科搜索有向消元链（`DIRECTED_{K}CHAIN`）、闭环（`CONVERGENT_CYCLE_{K}`）及缺失 1 条边的断口（`ONE_HOLE_BRIDGE`）；
   - 按**压缩比**（证明总深度 × 平均桥接稀有度 × 外部基础概念占比 × 跨仓库加权 / 外部概念数）排序，并支持加权随机跳数（`--hops-weights`）、分数扰动（`--jitter`）和已探索去重（`--explored-file`）。
3. **LLM 缝合、消元压缩与内核验真**
   - LLM 仅针对筛出的高潜力组合填补缺失引理、消去中间脚手架，并必须提供 **0 `sorry` 的 Lean 4 证明**、至少 1 个**顶层非退化 `example`** 以及结构化查重元数据 `data/tmp/candidate_meta.json`；
   - 由本机 Lean 4 工具链真实编译、审计公理（仅限 `[propext, Classical.choice, Quot.sound]`）并调用 OpenAlex / arXiv 免费 API 查重。
4. **冷面分级审稿与飞轮回灌**
   - 按原创数学增量严格评定 **`Tier S`（研究论文/开放猜想突破级）**、**`Tier A`（硕士论文主定理级）**、**`Tier B`（含实质新数学增量的高质量命题/积木级）**；退化或纯胶水推论直接拒绝；
   - 过审发现归档至 [DISCOVERIES.md](./DISCOVERIES.md) 后，可通过 `ingest` 回灌进图谱基座作为下一轮组合的积木。

---

## 快速上手（CLI：`symbolic_discover.py`）

核心发现与查重 CLI [symbolic_discover.py](./symbolic_discover.py) **零第三方 Python 依赖**，直接使用 `python3` 运行：

```bash
# 1. 构建 / 增量更新图谱基座
python3 symbolic_discover.py index                      # 索引本地 data/mathlib4
python3 symbolic_discover.py main-index                 # 提纯 data/formal-papers 主定理
python3 symbolic_discover.py refresh-core               # 同步 Mathlib 核心基础概念表
python3 symbolic_discover.py ingest \
  --source discoveries --root discoveries               # 增量吸收外部或本地 Lean 语料

# 2. K-Hop 跨领域有向子图 & 1-Hole 断口挖掘（支持加权随机跳数、扰动与去重）
python3 symbolic_discover.py subgraph-mine \
  --hops-weights "2:0.05,3:0.55,4:0.30,5:0.10" \
  --jitter 0.25 \
  --explored-file data/explored_subgraphs.txt \
  --max-df 50 --show 8

# 3. 其他经典挖掘模式（Mathlib 桥接 / 缺口 / 往返消元 / 开放猜想匹配）
python3 symbolic_discover.py bridges --limit 20
python3 symbolic_discover.py gaps --max-links 1 --show 12
python3 symbolic_discover.py roundtrip --show 12
python3 symbolic_discover.py frontier-match --min-shared 2 --max-df 200 --show 10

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
├── DISCOVERIES.md                     # 过审发现总览表与详情卡片（含评级、查重与审稿评语）
├── discoveries/                       # 通过 Lean 4 内核验证的正式发现源码
├── src/
│   └── application/
│       └── symbolic/
│           ├── indexer.py             # Mathlib 依赖与谓词图谱索引
│           ├── main_theorem_miner.py  # PaperLib 主定理提纯与角色分类
│           ├── corpus_ingestor.py     # 多仓库幂等增量吸收、定义表与核心概念同步
│           ├── subgraph_miner.py      # K-Hop 有向子图、1-Hole 断口与压缩比排序
│           ├── frontier_miner.py      # PaperLib × FormalConjectures 开放猜想匹配
│           ├── gap_miner.py           # Near-Miss 缺口适配器挖掘
│           ├── roundtrip_miner.py     # 初等 → 高阶工具 → 初等往返消元
│           ├── candidate_meta.py      # 结构化 candidate_meta.json 解析与校验
│           └── novelty_checker.py     # OpenAlex / arXiv 免费共现查重
├── tests/                             # 单元测试（unittest）
├── data/                              # 本地语料库与 SQLite 索引（已 gitignore）
├── generation.py                      # [Legacy] 原版单文件/多文件猜想生成脚本
└── problem_prepare.py                 # [Legacy] 原版单文件猜想准备脚本
```

---

## 本地环境要求

- **Python 3.11+**（运行 `symbolic_discover.py` 无需额外安装包）
- **Lean 4 (`elan` / `lake`)**：用于本机真实内核编译与公理审计
- 本地语料与 SQLite 索引存放于 `data/`（已在 `.gitignore` 中忽略）

## Legacy 兼容说明

原版 `auto-res/LeanConjecturer` 的单文件猜想生成脚本 [generation.py](./generation.py) 与 [problem_prepare.py](./problem_prepare.py) 仍保留在仓库根目录，如需使用可通过 `uv sync` 安装依赖并配置 `.env` 中的 API Key 后运行。
