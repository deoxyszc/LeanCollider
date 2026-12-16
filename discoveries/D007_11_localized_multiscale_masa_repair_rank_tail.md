# D-007.11 — 近最优对易 MASA 修复的低秩维数分布界

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 + D-007.3 + D-007.4 + D-007.5 + D-007.6 + D-007.7 + D-007.8 + D-007.9 + D-007.10 + D-007.11 · Tier A · 8.4/10 · 可扩展性 9.0/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.7 | 8.8 | 8.1 | 8.7 | 8.610 | 9.0 | 8.8 |
| 质疑 | 8.2 | 8.1 | 7.8 | 7.9 | 8.045 | 8.7 | 8.0 |
| 技术 | 8.7 | 8.8 | 8.1 | 8.6 | 8.595 | 9.0 | 8.5 |

<details><summary>学术评语</summary>

- **核心贡献**：在HS诱导算子范数下，任意正交换子预算的单边修复上确界为1。仿射族以小块混合和大块稀疏对偶匹配中点，双边渐近最优√3/2。2q⁹混合族的共同基平方误差超过3/4+10⁻⁴，二阶Hadamard块却达不限秩渐近最优。稀疏混合下的扭转中点刚性结合隔离支撑上的中心化混合，代入该族m=2、R=1、δ=1/q可知近达界时一维块至多占总维数的1/2+o(1)，余块不限。
- **主要局限**：近反厄米性只控制平均平方缺陷，不保证算子范数修复。尾界需要逐列精确均衡和有向尺度分离，R≥m时不再限制占比。Hermitian插值只在标量谱模型最优，倍维扩张不能直接给原维上界。arXiv:1911.07326核到相对隐私结论；Zenodo 24699547仅据所附截断摘要为非交换因子、cb范数与双向近包含，全文推论未核实。
- **后续方向**：目标：确定交换子预算趋零时，跨有限维输入的原维双边最优对易MASA修复距离上确界之极限，判定等于√3/2、严格介于√3/2与1之间或等于1；联系：从仿射匹配界出发，用扭转反厄米刚性和小块占比界定位未排除的大块，与秩二达界构造对照；贡献：判明任意块混合能否普遍消除同基超额，并给出一般酉阵的全局尖锐修复常数。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线在HS→HS算子范数下刻画有限维MASA秩一压缩近对易稳定性：q³仿射族证得单边上确界为1、全秩双边最优常数√3/2；交换子&lt;1/2的厄米酉阵经非对称插值得一致&lt;1界；2q⁶/2q⁹混合族证得秩二达√3/2而同基留10⁻⁴间隙；一般混合稀疏酉阵建立全秩扭转反厄米刚性‖D−(P+UQKᴴ)/√2‖_F²+‖V+Vᴴ‖_F²≤Ant，并在多尺度均衡染色与尺度分离下得小块占比界s≤R/m+2Rδ+t⁵+√(At)(对2q⁹族即给s≤1/2+o(1))。He(2026)仅核截断摘要(不确定)。
- **主要局限**：局限有四：一、仅在R&lt;m低秩类及小块占比上给出约束，原文未构造m≥3显式见证(讨论补出的多色张量族至多排除对数级块秩R=O(log n/log log n)且在秩m仍达3/4)，尚未在允许任意大块(R≥m直至R=n)时突破√3/2；二、正向上界限于零测度厄米化或扭转子类，一般非厄米U(n)的全局常数C_MASA未定；三、精确1/m均衡与t⁵混合非交换子小的推论，刚性常数A未显式化且非算子范数充分条件；四、He(2026)全文未核(不确定)。
- **后续方向**：目标：突破大秩块(R≥m直至R=n)逃逸，在原维U(n)内判定一般非厄米几乎对易MASA对的全局全秩双边修复常数C_MASA∈[√3/2,1]，构造全秩严格大于√3/2的显式族或建立一般U(n)的一致&lt;1修复机制；联系：承接全秩扭转反厄米刚性V=PᴴUQKᴴ≈−Vᴴ与小块占比上界s≤R/m+2Rδ+t⁵+√(At)，突破对数级块秩上限与R∼n时√R支撑界失效；贡献：彻底解决有限维MASA条件期望在HS算子范数下的全局双边定量稳定性并刻画是否与稳定化分离。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：在HS诱导算子范数下，任意正交换子预算的单边修复上确界为1；仿射族与双稀疏扭转族的异基全秩渐近最优值均为√3/2，后族秩二达界而共同基有固定间隙。近等号给出单项对齐后的扭转中点与反厄米平均刚性。小块占比界用于已构造的双色族，迫使一维块在近达界时至多占一半加趋零项，即使其余维数都落在一个大块。
- **主要局限**：√3/2是所证族的全秩最优值，不是一般酉阵界。刚性是强混合与列稀疏下的平均Frobenius必要条件，不是算子范数的充分条件；占比界另需精确列染色均衡与有序尺度分离，允许全部质量落于大块，未证尖锐。Hermitian插值仅在标量族及谱包络上最优。He预印本全文未核。
- **后续方向**：目标：判定是否存在交换子趋零的显式原维酉族及固定η&gt;0，使所有块秩的异基对易修复平方距离至少为3/4+η；联系：将已证小块占比约束与能排除近达界大块的独立估计结合，并与双稀疏扭转族的秩二达界对照；贡献：决定√3/2能否被全块秩问题突破，而非只在共同基或小块类中突破。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.10
- **自然语言表述（中文）**：存在绝对常数 A>0。设 U,D,G 为同一非空有限指标集上的复酉矩阵，n 为维数，0<t≤1/1000，M_{ij}=|U_{ij}|²，J_{ij}=1/n。假定 ‖M−J‖₂→₂≤t⁵，每列 ℓ¹ 范数 ≤√n t⁵，D 与 G 的秩一 MASA 压缩对易，且双边修复距离平方 ≤3/4+t。对任意整数 m≥2、R≥1，以及使 U 每列在每种颜色上的平方质量恰为 1/m 的行染色 c，若 δ≥0 且对所有 c(i)<c(k) 及所有 j 都有 (∑ₗ|U_{il}|)|U_{kj}|≤δ，令 s 为 K=DᴴG 中支撑大小至多 R 的行所占比例，则 s(s−R/m)≤At+2sRδ+t⁵s(1−s)，并且 s≤R/m+2Rδ+t⁵+√(At)。不限制其余块的秩。
- **Informal Statement (English)**：There is an absolute constant A>0. Let U,D,G be complex unitary matrices on a common nonempty finite index set of size n, let 0<t≤1/1000, and set M_{ij}=|U_{ij}|² and J_{ij}=1/n. Assume ‖M−J‖₂→₂≤t⁵, every column of U has ℓ¹ norm at most √n t⁵, the rank-one MASA pinchings for D and G commute, and the squared bilateral repair distance is at most 3/4+t. For any integers m≥2 and R≥1, let c be a row coloring giving each color exactly 1/m of every column's squared mass. Suppose δ≥0 and (∑ₗ|U_{il}|)|U_{kj}|≤δ whenever c(i)<c(k), for every j. If s is the fraction of rows of K=DᴴG with support size at most R, then s(s−R/m)≤At+2sRδ+t⁵s(1−s) and s≤R/m+2Rδ+t⁵+√(At). The ranks of the remaining blocks are unrestricted.
- **Lean 代码**：[D007_11_localized_multiscale_masa_repair_rank_tail](./D007_11_localized_multiscale_masa_repair_rank_tail/candidate.lean) — 0 sorry · localized_multiscale_skew_bound, multiscale_repair_rank_tail, multiscale_repair_rank_tail_explicit
- **组合来源**：复用父代中点斜 Hermitian 刚性和多尺度均衡染色配对；由对易压缩的平坦块结构自动提取阈值支撑的等势行列集，再以局部 Parseval 和中心化扩张混合控制局部能量。
- **内核验证**：Mathlib (v4.36.0) · `verify-result-2c4a90f172`
- **文献查重**：验真报告 verify-result-2c4a90f172 检索：(commuting MASA bilateral repair OR maximal abelian subalgebra conditional expectation) AND (centered expander mixing lemma OR unistochastic flat Hadamard block Parseval) AND (multiscale skew rigidity OR block rank distribution)。OpenAlex 0 命中；arXiv 未查（UNKNOWN）；最接近的已核对先例是父代 D-007.10，外部最近先例未确认。 · ["commuting MASA bilateral repair,maximal abelian subalgebra conditional expectation", "centered expander mixing lemma,unistochastic flat Hadamard block Parseval", "multiscale skew rigidity,block rank distribution"]

D-007.10 要求所有行列支撑至多 R，给 1−R/m≤At+2Rδ。本轮原样保留修复假设，对任意 R 限制小块的维数占比，即便其余块超过 R；s=1 时中心化混合罚项恰为零并恢复原式。公开局部桥不要求列稀疏、修复距离或对易，但明确要求给定等势支撑隔离。
