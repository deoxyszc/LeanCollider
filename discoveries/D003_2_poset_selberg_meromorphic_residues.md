# D-003.2 — 偏序序多面体复参数 Selberg–Beta 积分的全局整函数正则化、商偏序留数分解与主壁无冗余性

- **内部盲审**：v6 · D-003 + D-003.1 + D-003.2 · Tier A · 7.0/10 · 可扩展性 8.2/10（High）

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
