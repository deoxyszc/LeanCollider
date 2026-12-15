# D-007 — 近似对易秩一矩阵压缩通道的双边对易修复障碍与单边精确上确界

- **内部盲审**：v6 · D-007 · Tier A · 7.2/10 · 可扩展性 7.5/10（High）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 7.5 | 7.2 | 7.0 | 7.2 | 7.265 | 7.8 | 6.8 |
| 质疑 | 7.2 | 6.8 | 6.8 | 7.0 | 6.970 | 7.2 | 6.5 |
| 技术 | 7.5 | 7.2 | 6.8 | 7.3 | 7.240 | 7.5 | 6.5 |

<details><summary>学术评语</summary>

- **核心贡献**：整线在Hilbert-Schmidt诱导范数下证明极大交换子代数（MASA）条件期望的维数无关几乎对易稳定性彻底破裂。对素数q，在q^3维构造支撑于有限域仿射平面并配加性特征相位的显式酉阵U_q，精确算出‖E_1E_{U_q}-D_n‖=q^{-1/2}与‖[E_1,E_{U_q}]‖=√(q-1)/q；结合精确对易秩一压缩的平坦/公共无迹不动向量二分律、碰撞概率排列匹配与U_q的l_1稀疏性，证得双边修复距离≥√((1-q^{-1/2})/2)→1/√2，单边修复上确界精确为1。
- **主要局限**：主要局限有三：其一，双边修复距离下界极限为1/√2，且证明仅用到行碰撞和界而非精确谱式√(1-σ_min(P_B)^2)，与上界1间仍有间隙；其二，l_1稀疏扩张子机制与1→1/cb/钻石范数下的几乎对易本质不相容（混合稀疏酉阵满足‖[E_1,E_U]‖_{1→1}+‖E_1E_U-D_n‖_{1→1}≥2-o(1)），故结论实质限于HS范数且未覆盖一般有限维*-子代数；其三，反例限于q^3维，且提及的He非交换因子cb范数预印本未公开核实。
- **后续方向**：目标：在HS诱导范数下确定MASA条件期望双边修复距离的精确跨维上确界，并将维数无关修复障碍推广至一般有限维*-子代数条件期望；联系：直接延续本文的有限域仿射平面稀疏扩张子U_q、精确对易二分律及双随机谱刻画√(1-σ_min(P_B)^2)，突破2d^2&lt;1匹配阈值并将秩一二分推广至一般子代数块结构；贡献：若完成，将消除HS双边紧性缺口并建立有限维算子代数条件期望几乎对易稳定性的完整定量分类。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：在 HS 诱导范数下，整线证明 MASA 条件期望不具 Halmos 型维数无关稳定性：在 n=q^3 维用仿射平面 AG(2,q) 傅里叶提升（部分 DFT 夹仿射剪切）构造显式酉阵 U_q，精确算得 ||E_1 E_{U_q}-D_n||=q^{-1/2} 与 ||[E_1,E_{U_q}]||=sqrt(q-1)/q。结合对易二分律，以碰撞匹配、调相 Frobenius 桥与 l_1 稀疏性封死含 B!=C 互无偏在内的两支，得双边下界趋于 1/sqrt(2)、单边上确界精确为 1。
- **主要局限**：第一，核心机制具有强范数局限：任何满足 ||U||_{l_1}=o(n^{3/2}) 且两步游走全变差混合的酉阵（含 U_q）必满足 ||[E_1,E_U]||_{1-&gt;1}+||E_1 E_U-D_n||_{1-&gt;1}&gt;=2-o(1)，故本线无法迁至 1-&gt;1/钻石/cb 范数；第二，双边仅证下界趋于 1/sqrt(2)，与上界 1 间的紧性缺口未决；第三，仅限秩一 MASA 与素数立方维，工具初等；第四，He(Zenodo) 先例未获公开核实，先例边界存不确定性。
- **后续方向**：目标：在 HS 范数下确定 MASA 双边修复距离的精确跨维上确界（解决 [1/sqrt(2),1] 缺口），并将不可修复障碍推广至一般交换 *-子代数条件期望与充分大维数；联系：沿用本线的精确谱刻画 ||E_1-E_B||=sqrt(1-sigma_min(P_B)^2)、对易二分律及稀疏酉扩张子框架（转向 cb 范数则须另辟非稀疏机制）；贡献：完成有限维交换子代数条件期望在 HS 范数下的紧稳定性分类。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：在Hilbert-Schmidt诱导算子范数下，对素数q与n=q^3构造基于有限域仿射平面与部分DFT的显式酉族U_q，精确证得‖E_1 E_{U_q}-D_n‖=q^{-1/2}、‖[E_1,E_{U_q}]‖=√(q-1)/q。对任意精确对易秩一MASA压缩对(E_B,E_C)建立“B^*C平坦(MUB)”或“存在公共无迹不动向量”二分律（核空间论证仅覆盖B=C，对一般B≠C两支架构不可替代），借双随机匹配+平坦桥与夹角界证双边下界→1/√2、固定一端下界→1，并得单边跨维上确界精确为1。
- **主要局限**：第一，机制本质锁定于HS范数：对任意满足平坦桥ℓ_1条件∑|U_{ij}|=o(n^{3/2})且两步游走全变差混合的酉阵，必有‖[E_1,E_U]‖_{1→1}+‖E_1 E_U-D_n‖_{1→1}≥2-o(1)，故无法原样推广至cb/钻石范数。第二，精确等式‖E_1-E_B‖=√(1-σ_min(P_B)^2)表明现有平坦支仅用较弱行碰撞界，双边上确界在[1/√2,1]内仍未确定。第三，仅覆盖n=q^3与秩一MASA，未涵盖一般维数与高秩条件期望；He(2026)未公开核实。
- **后续方向**：目标：在HS范数下确定双边修复的精确跨维上确界（闭合[1/√2,1]间隙），并将障碍推广至一般维数n与一般有限维条件期望（非秩一MASA）；联系：直接沿用已证对易二分律、平坦桥与精确谱式‖E_1-E_B‖=√(1-σ_min(P_B)^2)，只需将行碰撞界升级为最小奇异值控制并处理高秩块投影；贡献：形成有限维条件期望在HS范数下几乎对易稳定性的完整定量刻画。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：给定一个 n×n 酉矩阵 A，把任意矩阵 X 在 A 的列基下只保留对角元、抹去所有非对角元，就得到一个“秩一矩阵压缩”（即量子信息中的完全退相干/极大交换子代数条件期望通道 E_A）。在 Hilbert-Schmidt（Frobenius）内积空间上，E_A 是正交投影；对一般无约束正交投影，只要交换子范数 ‖E_A E_B - E_B E_A‖ 很小，就能用 O(ε) 微调变成精确对易的投影。本定理证明，若要求微调后的算子仍保持为秩一矩阵压缩，这种维数无关的稳定性会彻底失效：对任意素数 q，在 n=q^3 维空间上存在显式酉矩阵 U_q（支撑在有限域仿射平面 y=mx+b 上并附加加性特征相位），使得 E_1 E_{U_q} 与完全去极化通道（把矩阵映为迹平均乘单位阵）的距离恰好为 q^{-1/2}、交换子范数恰好为 √(q-1)/q（均随 q→∞ 趋于 0），但对任意精确对易的秩一压缩对 (E_B, E_C)，最大修复距离必满足 max(‖E_1 - E_B‖, ‖E_{U_q} - E_C‖) ≥ √((1 - q^{-1/2})/2) → 1/√2；若固定一端 B=1，则 ‖E_{U_q} - E_C‖ ≥ √(1 - 1/q) → 1，从而对任意误差预算 ε>0，所有满足 ‖[E_1, E_A]‖ ≤ ε 的有限维酉矩阵 A 的单边对易修复距离上确界精确等于 1。
- **Informal Statement (English)**：For an n×n unitary matrix A, the rank-one pinching E_A (the trace-preserving conditional expectation onto the maximal abelian *-subalgebra diagonal in the columns of A) keeps the diagonal entries in the A-basis and zeros out off-diagonal entries. Viewed on Hilbert-Schmidt space, E_A is an orthogonal projection; for unconstrained orthogonal projections, small commutator norm ‖[P, Q]‖ ≤ ε always allows O(ε) perturbation to commuting projections (Halmos). This theorem proves that dimension-independent stability fails catastrophically when the commuting approximants must remain rank-one pinchings: for every prime q and dimension n = q^3, an explicit unitary U_q supported on the affine-plane incidence relation y = mx + b over F_q with additive character phases satisfies exact HS-to-HS operator norms ‖E_1 E_{U_q} - D_n‖ = q^{-1/2} (where D_n is the complete depolarizing channel X ↦ (Tr X / n) I_n) and ‖[E_1, E_{U_q}]‖ = √(q-1)/q → 0, yet every commuting pair of rank-one pinchings (E_B, E_C) obeys the two-sided lower bound max(‖E_1 - E_B‖, ‖E_{U_q} - E_C‖) ≥ √((1 - q^{-1/2})/2) → 1/√2. Fixing one endpoint B = 1 sharpens the bound to ‖E_{U_q} - E_C‖ ≥ √(1 - 1/q) → 1, proving that for every ε > 0 the supremum over all finite dimensions of the fixed-endpoint commuting repair distance among ε-almost-commuting pairs (E_1, E_A) is identically 1.
- **Lean 代码**：[D007_rank_one_pinching_commuting_obstruction](./D007_rank_one_pinching_commuting_obstruction/candidate.lean) — 0 sorry · RankOnePinchingObstruction.U_unitary, RankOnePinchingObstruction.exact_centered_product_norm, RankOnePinchingObstruction.exact_composite_to_depol_norm, RankOnePinchingObstruction.exact_commutator_norm, RankOnePinchingObstruction.two_sided_commuting_distance_lower_bound, RankOnePinchingObstruction.fixed_endpoint_commuting_distance_lower_bound, RankOnePinchingObstruction.fixed_endpoint_repair_dist_lower_bound, RankOnePinchingObstruction.fixed_endpoint_repair_dist_arbitrarily_close_to_one, RankOnePinchingObstruction.fixed_endpoint_repair_dist_le_one, RankOnePinchingObstruction.fixed_endpoint_repair_dist_isLUB_one, RankOnePinchingObstruction.sSup_fixed_endpoint_repair_dist_eq_one, RankOnePinchingObstruction.rank_one_pinching_two_sided_obstruction
- **组合来源**：paperlib:Analysis/Matrix/MatrixPinching/Pinching.lean × openai-math:NumberTheory/DukePrimeDegree/Dynamics/BlockMatrixProjection.lean
- **内核验证**：Mathlib (v4.36.0) · `branch-verify-b1-3fe6994877`
- **文献查重**：首轮 OpenAlex 限流（HTTP 429）；2026-12-14 复查原三组关键词命中 14 篇。另查 `("almost commuting conditional expectations" OR "almost commuting projections") AND ("MASAs" OR "commuting square" OR "mutually unbiased bases")` 命中 He 的直接相关预印本，见下表。不能主张首先发现一般条件期望的双边修复障碍；本次检索未发现覆盖相同 MASA 限制、范数与定量结论的结果，不构成首创性证明。 · ["almost commuting conditional expectations,MASA,dimension independent stability", "approximate quasiorthogonality,mutually unbiased bases,induced Schatten 2 norm", "commuting squares,sparse unistochastic expanders,perturbation"]

| 维度 / 结论 | 最接近先例原文 | 本分支 (b1) 新增内容与区别 |
| :--- | :--- | :--- |
| **一般条件期望的双边修复障碍** | [Zixuan He，2026-12-01](https://doi.org/10.5281/zenodo.24699547) 用非交换矩阵因子构造交换子 cb 范数至多 $2/k$、双向近包含参数 $1/512$ 内不可同时修复的例子。 | 本文输入与修复对象限于极大交换子代数（MASA）的条件期望，采用 HS→HS 范数。两种距离不可直接比较常数；该因子反例本身不推出本文的 MASA 结论。 |
| **近似准正交与相对隐私** | Kribs、Levick、Nelson、Pereira、Rahaman（[Thm. 3.3](https://arxiv.org/html/1911.07326v1)）：$\mathcal{Q}\le 1+\epsilon^2/(d^{\max}-1)$ 足以推出相对隐私；反向只给出 $\mathcal{Q}\le 1+(d^{\min}-1)\epsilon^2$。 | 在 $n=q^3$ 给出精确算子范数 $\|E_1 E_{U_q}-\mathcal{D}_n\|=q^{-1/2}$ 与 $\|[E_1,E_{U_q}]\|=\sqrt{q-1}/q$，并证明近似隐私/近似对易**不能**推出靠近任何精确对易（含精确 MUB/准正交）秩一压缩对。 |
| **精确准正交子代数结构** | Weiner (`arXiv:1002.0017`, §3, Lem. 3.1 & Thm. 3.6–3.7)：研究 $M_n(\mathbb{C})$ 中精确准正交子代数系统（MASA 与矩阵因子）的存在性障碍。 | 针对**精确对易**秩一压缩建立完整二分律（`commute_pinchOp_flat_or_exists_common_traceless`：要么 $B^*C$ 平坦/互无偏，要么存在公共无迹不动向量），并用双随机碰撞概率匹配 + 调相 Frobenius 内积与 $U_q$ 的 $\ell_1$ 稀疏性同时封死两支。 |
| **几乎对易投影的稳定性** | Halmos 两投影定理（1969）：Hilbert 空间上任意两正交投影若 $\|[P,Q]\|\le\varepsilon$，必存在精确对易正交投影在 $O(\varepsilon)$ 距离内逼近。 | 证明一旦要求逼近投影保持**秩一矩阵压缩（MASA 条件期望）**结构，维数无关稳定性彻底破裂：双边修复距离下界 $\sqrt{(1-q^{-1/2})/2}\to 1/\sqrt{2}$，单边修复距离在任意 $\varepsilon>0$ 下跨维上确界精确为 $1$。 |
