# D-003.2 — 偏序序多面体复参数 Selberg–Beta 积分的全局整函数正则化、商偏序留数分解与主壁无冗余性

- **内部盲审**：v6 · D-003 + D-003.1 + D-003.2 · Tier A · 7.0/10 · 可扩展性 8.2/10（High）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 7.0 | 7.0 | 7.6 | 7.3 | 7.165 | 8.2 | 6.8 |
| 质疑 | 5.5 | 5.2 | 6.5 | 6.0 | 5.685 | 7.4 | 6.5 |
| 技术 | 6.9 | 6.7 | 7.5 | 7.2 | 7.005 | 8.2 | 6.5 |

<details><summary>学术评语</summary>

- **核心贡献**：对任意有限偏序集P的序多面体上含任意复参数（有符号、非对称、可含不可比对）的Selberg–Beta积分建立闭合解析刻画：给出由非空上集、下集与至少两元序凸子集（含不连通块）界定的充要可积管域与全局整函数Gamma正则化；在每面主壁内点沿横截方向证明算子级一阶留数分裂，其中碰撞壁K按传递闭包商偏序P/K、极小/极大元对剥离与指数解耦重组为同类积分乘积且右端自动落入收敛管域；构造实内点证明全非齐次空间内各主壁均不可删。
- **主要局限**：核心解析机制经线性扩张单形剖分完全归约至既有单形理论（Sussman 2024全序单形正则化与非冗余、AHL 2021与Brown–Dupont 2021单形留数分裂；基于公开摘要与正文片段核查）：主壁L_K=0处无跨单形抵消，商偏序留数公式本质由单形分裂、L(P/K)×L(K)双射与指数解耦合成。另反链特化仅为全空间正则化拉回，对称Selberg切片上C(n,k)壁面坍缩致表观极点重数膨胀，且未覆盖平移壁L_w=-k(k≥1)。
- **后续方向**：目标：对任意有限偏序集P的复Selberg–Beta积分，刻画负整数平移壁L_w=-k(k≥1)的高阶留数结构，并在Aut(P)-不变等对称子空间下完整分类可去奇点与剩余不可约极点集；联系：直接建立在本文三类不可约壁面、商偏序P/K留数分裂与实内点分析之上，并与偏序结合多面体A(P)面结构衔接；贡献：突破主壁与无约束参数限制，将对称奇点消去理论实质推广至一般有限偏序集并导出偏序递推关系。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线对任意有限偏序集的序多面体及无对称/符号限制的非齐次实、复 Selberg–Beta 核，建立了由非空上集、非空下集与至少两元序凸子集（含因不可比耦合产生的不连通序凸集）界定的充要可积管域、全局整函数伽马正则化，以及各主壁内点的算子型留数分裂公式（经传递闭包商偏序 P/K、指数解耦与极小/极大元对重组闭合于同类收敛积分），并在无约束全参数空间证明全部主壁留数严格为正、无一冗余。
- **主要局限**：核心解析机制可由经典工具直接合成：按线性扩张剖分为单形之和后，单形收敛域、伽马正则化与维面留数分裂已见于 Sussman (2024)、Arkani-Hamed–He–Lam (2021) 与 Brown–Dupont (2021)（原文仅核查摘要与片段）；主壁 L_K=0 无跨单形抵消，公式由单形留数、L(P/K)×L(K) 双射与指数解耦推出。另非冗余性仅限无约束空间主壁：反链对称切片上 C(n,k) 壁面坍缩导致表观极点阶数膨胀，且未及负整数平移壁 L_w=-k。
- **后续方向**：目标：刻画一般有限偏序集在全部负整数平移壁 L_w=-k (k≥1) 及自同构对称子空间上的精确极点消去条件，并建立由商偏序留数代数驱动的移位递推关系与可积伽马闭式分类；联系：直接承接本文三类不可约壁面、P/K 商偏序留数分裂及反链 Selberg 特化结构；贡献：突破实正性方法局限，将偏序 Selberg 积分推进至跨单形奇点消去分类与扭曲上同调/移位代数层面。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：整线对任意有限偏序集P的序多面体上非齐次有符号Selberg-Beta积分建立闭合完整刻画：给出非空上集、非空下集与至少两元（可不连通）序凸子集三类壁面界定的精确充要可积管域与笛卡尔树单调化全局整函数正则化；在三类主壁内点沿任意横截方向证明留数算子分解，其中碰撞壁经传递闭包商偏序P/K、指数解耦与极小/极大元对内部求和闭合于同类积分且右端自动收敛；并构造实内点证明全非齐次参数空间每个主壁留数严格为正、无一冗余。
- **主要局限**：存在三点明确边界：其一，主壁L_K=0处无跨单形解析抵消，线性扩张拆分后解析核归约至Sussman(2024)、AHL(2021)与Brown–Dupont(2021)单形理论（公开摘要与片段已核，全文细部存不确定性）；其二，主壁无冗余严格依赖全非齐次参数空间，拉回至对称Selberg切片时同基数C(n,k)个壁面坍缩为同一超平面，使伽马前因子表观极点阶数由1膨胀至C(n,k)；其三，未涉及负整数平移壁L_w=-k(k≥1)及高余维壁交集。
- **后续方向**：目标：对任意有限偏序集P在对称或受限参数子空间及全部负整数平移壁L_w∈Z_{≤-1}、高余维壁面交集上，建立跨单形极点消去的充要组合判据与按嵌套管状分解给出的迭代留数/洛朗主部公式；联系：直接承接已证三类壁面、笛卡尔树吹胀、商偏序P/K留数分裂与实内点分析，突破实正性限制以处理跨单形抵消；贡献：将单形对称奇点消去与多面体高余维面分解统一推广至一般有限偏序集，补齐受限切片最小极点集与完整奇点层析。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：给定任意有限偏序集（带先后顺序关系的有限集合），其序多面体由所有取值在 $(0,1)$ 且沿偏序严格递减的坐标向量组成。把 `D-003.1` 中的非齐次有符号 Selberg–Beta 积分推广到任意复数参数 $(a,b,c)$，不仅在由三类不可约“壁面”——非空上集（向上封闭的子集）、非空下集（向下封闭的子集）与至少含两元素的序凸子集（任意两元素间的夹心都在集合内）——所界定的开管域上联合全纯，而且存在唯一的全局整函数 $\widetilde{I}_P$（处处解析无奇点），使得原积分恰好等于 $\widetilde{I}_P$ 乘上只包含这三类不可约壁面的伽马函数乘积，彻底消除了所有可约子集带来的“伪极点”。进一步，在每一面壁的内点沿任意横截复方向取一阶极点留数，结果都能精确拆成两个更小偏序集上同类积分的乘积（算子分解）：上集壁与下集壁分别拆成外部与极小/极大元剥离后的内部积分，而序凸碰撞壁则把整个碰撞子集 $K$ 捏成一个点得到传递闭包商偏序 $P/K$ 上的外部积分，乘上剥离极小/极大元对后的内部积分之和；并且每一面壁都存在实内点使得留数严格为正、$\widetilde{I}_P \ne 0$，证明这组极点超平面一个不多、一个不少（完全无冗余）。特化到无序关系的反链偏序集，即可给出经典复 Selberg 积分的全局整函数正则化，并在 $n=2, \theta=-1/2$ 处精确算出碰撞壁留数 $2 B(2\sigma-1, 2\tau-1)$。
- **Informal Statement (English)**：For any finite poset $P$, consider the complex-parameter inhomogeneous signed Selberg–Beta integral $I_P^{\mathbb{C}}(a,b,c)$ over its open order polytope $\Delta_P \subset (0,1)^P$ (vectors strictly decreasing along the partial order). We prove that $I_P^{\mathbb{C}}$ is jointly holomorphic on the exact open convergence tube $\Omega_P^{\mathbb{C}}$ defined by the three irreducible wall families—nonempty upper sets $U$ (upward-closed), nonempty lower sets $D$ (downward-closed), and order-convex subsets $K$ of size $\ge 2$ (closed under betweenness)—and admits a unique global entire regularization $\widetilde{I}_P$ such that $I_P^{\mathbb{C}} = \widetilde{I}_P \cdot \prod_{w \in \mathcal{F}_P} \Gamma(L_w)$ with zero spurious poles from reducible subsets, achieved via Cartesian-tree / associahedron monomialization and recursive Mellin integration by parts. Along every wall and every transverse complex direction, the simple-pole residue satisfies exact operadic factorization into smaller poset Selberg–Beta integrals—in particular, on an order-convex collision wall $L_K^{\mathrm{cvx}} = 0$, the outer factor lives on the transitive-closure quotient poset $P/K$ (contracting $K$ to a single element) and the inner factor sums over minimal-maximal pairs in $K$. Every wall admits a real interior point with strictly positive real residue and $\widetilde{I}_P(p_0) \ne 0$, proving complete irredundancy of the pole hyperplane arrangement. Specializing to the discrete antichain yields the global entire regularization of the classical complex Selberg integral and the exact $n=2$ collision residue $2 B(2\sigma-1, 2\tau-1)$ at $\theta = -1/2$.
- **Lean 代码**：[D003_2_poset_selberg_meromorphic_residues/candidate.lean](./D003_2_poset_selberg_meromorphic_residues/candidate.lean)（配套辅助模块：`Helper.lean`、`HelperD004.lean`、`HelperCore.lean`、`HelperMellin.lean`、`HelperCartesianTree.lean`、`HelperCartesian.lean`、`HelperResiduesBase.lean`、`HelperResiduesLower.lean`、`HelperResiduesCvx.lean`、`HelperIrredundancySelberg.lean`）— namespace `PosetSelbergMeromorphic`：
  - `main_integrableOn_orderPolytope_selbergℂ_iff`
  - `main_differentiableOn_posetSelbergIntegralℂ`
  - `main_existsUnique_entire_posetSelberg_regularization`
  - `main_posetSelberg_residue_upper`
  - `main_posetSelberg_residue_lower`
  - `main_posetSelberg_residue_ordConnected`
  - `main_posetSelberg_poleHyperplanes_irredundant`
  - `main_selberg_entire_regularization`
  - `main_selberg2_collision_residue`
- **组合来源**：在 `D-003.1`（`PosetSelbergIntegral`）基础上，结合笛卡尔树 / 结合多面体（associahedron）单项化分解、递推 Mellin 分部积分与传递闭包商偏序 $P/K$ 构造，全面升级至复参数全纯管域、零伪极点全局整函数正则化、三类壁面精确算子留数分解与极点超平面排列完全无冗余性，并特化覆盖经典复 Selberg 积分与 $n=2$ 碰撞留数。
- **内核验证**：PaperLib / Lean `v4.36.0`；0 `sorry`，3 个顶层非退化 `example`（`Fin 1`、`AntichainPoset 2` 在 $\theta=-1/2$ 处留数为 `2`、3 元非链非反链 `VPoset` 商偏序 `VPoset / {bot, left}` 无冗余极点验证）；全部主定理传递公理仅 `[propext, Classical.choice, Quot.sound]`，无禁用公理（核验报告 `verify-result-4930a13a66`）。
- **文献查重与逐项先例对标**：
  - 自动检索状态：本轮终审时 OpenAlex 返回 `HTTP 503`、arXiv 返回 `HTTP 429`，故自动 API 查重状态记为 **`UNKNOWN`**（严禁当作 0 命中）；
  - 独立人工/原文对标结果：
    1. **复收敛域与全局 Gamma 正则化**：Ethan Sussman, *The Singularities of Selberg- and Dotsenko–Fateev-Like Integrals* (*Annales Henri Poincaré*, 2024, [arXiv:2301.03750v2](https://arxiv.org/abs/2301.03750v2)) 式 (1.2)/(1.7) 与定理 1.1 已覆盖全序单形情形；任意偏序区域拆为兼容全序的有限和即可得偏序版本；
    2. **任意偏序商偏序 $P/K$ 显式留数分裂**：Arkani-Hamed–He–Lam ([arXiv:1912.08707v3](https://arxiv.org/abs/1912.08707v3)) 式 (63) 已给出单个有序区域的乘积留数分解；本结果的最核心新增量是将碰撞块 $K$ 压为单点构造传递闭包商偏序 $P/K$、按极小/极大元对重组内部求和的显式偏序公式（两篇原文均未直接给出）；
    3. **逐主壁非消去证明**：对每个主壁 $L_w = 0$（注：定理量词针对主壁 $L_w = 0$，不含 Gamma 的负整数平移壁 $L_w = -1, -2, \dots$）构造实内点证明留数严格为正且 $\widetilde{I}_P \ne 0$，严格证明每个主壁均不可删。
