# D-005.4 — 关联代数半准素/有限维代数的 Jacobson 根不变性完整分类与非平凡矩阵环精确一致对合宽度 `= 4`

- **内部盲审**：v6 · D-005 + D-005.1 + D-005.2 + D-005.3 + D-005.4 · Tier A · 8.2/10 · 可扩展性 8.5/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.6 | 8.3 | 8.3 | 8.3 | 8.405 | 8.8 | 7.0 |
| 质疑 | 8.0 | 7.6 | 8.2 | 7.8 | 7.890 | 7.8 | 7.0 |
| 技术 | 8.4 | 8.2 | 8.3 | 8.0 | 8.260 | 8.5 | 7.0 |

<details><summary>学术评语</summary>

- **核心贡献**：整线将全序上三角阵对合分解（Słowik 2013；Hou-Li-Zheng 2017）推进至一般有限偏序集关联代数I_1(P,A)：给出域与除环零误差极值高度宽度（特征2小1）；借瓶颈外积秩证二分哈斯图亦无界（紧高度间隙仅1）；以迹2-路染色证全体有限结合环无界；用中心谱Peirce-Sylvester消元建立全体有限维与无限域半准素代数的完整TFAE二分（一致界≤6或∞），并由M_2(D)的12-染色障碍定出精确宽度4。公开检索未见先例（部分付费文仅读摘要，存不确定性）。
- **主要局限**：一是上界绕开Bien–Dung–Ha–Son(2023)交换子宽度依赖限定于对角全1子群I_1(P,A)，且组合了循环阵分解与幂零核提升等经典工具；二是即使在单Artin环内，无足够中心代数元的有限中心无限除环（如自由群Malcev–Neumann除环）上M_n(D)仍超出无限基域TFAE且卡住Bézout–Sylvester对角化；三是n≥3单代数不存在到M_2(D)的环同态且2×2标量引理失效，故奇阶M_n(D)、偶阶n≥4及特征2的M_2(D)均缺&gt;3下界机制。
- **后续方向**：目标：确定所有阶数n≥2与全特征下I_1(P,M_n(D))的精确一致对合宽度，并去掉半准素分类的无限基域假设（攻克无足够中心代数元的有限中心无限除环上单Artin环）及向一般对角块拓展；联系：直接承接现有的Peirce-Sylvester消元框架、四类下界染色/秩障碍与M_2(D)的12-染色下界；贡献：消除n≥3与特征2常数缺口并突破单Artin环内中心有限瓶颈，形成关联代数对合宽度的完备定量分类。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线建立有限偏序集关联代数I_1(P,A)的对合宽度理论：对域证出覆盖割色数下界、全特征零误差极值高度公式（⌈log_2 h⌉+1与⌈log_2 h⌉）及二分哈斯图瓶颈外积秩无界构造；借循环迹2-路染色证全体有限环与交换环无界；以Peirce-Sylvester消元与幂零核提升，给出有限维及无限域半准素代数的四重等价二分（有界⇔无限且无除环商⇔≤6），并覆盖M_2(K[x])、Weyl代数与M_2(ℤ)；借2×2标量12-染色定出M_2(D)(char≠2)精确宽度4。
- **主要局限**：经核对主要局限有三：一、精确一致宽度=4仅对特征≠2的M_2(D)及夹心代数成立，因三对合标量刚性在n≥3失效，对n≥3（偶维上界4、奇维上界6）与特征2均缺高阶下界；二、即便在单Artin环内，对中心有限且缺足够中心代数元的无限除环（如自由群Malcev-Neumann除环），中心谱与Bézout-Sylvester消元均失效，分类未闭环；三、上界绕开交换子宽度以限定单位上三角I_1(P,A)为前提，未覆盖一般可逆对角块。
- **后续方向**：目标：确定所有n≥2及全特征下M_n(D)在I_1(P,M_n(D))上的精确一致宽度，并判定有限中心且缺中心代数元的无限除环上M_n(D)的有界性；联系：承接现有Peirce-Sylvester上界4/6、2×2的12-染色下界及Bézout-Sylvester代数谱边界分析；贡献：突破n≥3非标量三对合障碍与无中心谱除环的对角化瓶颈，将分类真正闭环至全体单Artin环及更广含幺环。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：整线系统建立有限偏序集关联代数对合宽度理论：以哈斯图色数得特征≠2下界，在任意含幺环给紧高度上界，借唯一二路染色、瓶颈外积秩与循环加法迹障碍将无界性推至特征2、全体非平凡交换环、除环及有限结合环，得零误差极值高度公式（特征2反小1）与二分哈斯图无界反例；进一步以Peirce分块Sylvester消元与幂零核矩阵单位提升完成无限域上半准素与全体有限维代数的TFAE分类（覆盖多项式矩阵环与零特征Weyl代数），并以3对合标量引理导出12染色障碍，证得特征≠2无限中心M_2(D)一致宽度为4。
- **主要局限**：核实后的精确局限：一、非交换分类与上界均限定于单位上三角群I_1(P,A)（借此绕开一般GL_n(D)的交换子宽度障碍），未覆盖一般可逆对角块；二、单Artin环内仍有未闭环瓶颈：对缺中心代数元的有限中心无限除环（如自由群Malcev–Neumann除环），代数谱Bézout–Sylvester对角化失效；三、一致宽度常数未完全收口：奇阶n≥3仅得上界6，偶阶n≥4单代数及特征2的M_2(D)未区分3与4；四、二分哈斯图紧界留1阶间隙（{k+1,k+2}）；五、文献查重限公开索引。
- **后续方向**：目标：确定全体n≥2与全特征下I_1(P,M_n(D))的精确一致对合宽度，攻克缺乏中心代数元的有限中心无限除环上的单Artin环情形，并推广至一般可逆对角块；联系：直接收口现有M_2(D)的12染色下界、奇阶上界6、Sylvester对角化在自由群除环上的失效边界及I_1对交换子宽度障碍的回避；贡献：若攻克，将把有限维与半准素关联代数的定性二分推进为无常数缺口、无基域与对角块限制的完整定量分类，并揭示高阶矩阵对合分解的精确组合障碍。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：在有限偏序集 $P$ 上取系数在代数 $A$ 中的**关联代数** $I(P, A)$（只在满足 $x \le y$ 的位置非零的上三角矩阵代数）中，对角元全为 $1$ 的元素组成群 $I_1(P, A)$，把平方等于单位元的元素叫**对合**，把一个元素写成最少多少个对合的乘积叫它的**对合宽度**。在 [D-005.3](./D005_3_incidence_algebra_noncommutative_involution_width_dichotomy.md) 刻画有限维单代数的基础上，本工作完成了两大收口突破：
  1. **全体有限维代数与半准素代数的完整分类及 Jacobson 根不变性**：借助 Peirce 幂等元分块 Sylvester 方程（适用于任意接收 $\prod M_{n_i}(K)$ 同态的无限维/非半准素 $K$-代数）与无特征限制的幂零理想模矩阵单位提升，证明对无限域 $K$ 上任意**半准素** $K$-代数 $A$（即模掉幂零 Jacobson 根 $J(A)$ 后半单的代数，允许无限维与非半单），$I_1(P, A)$ 在所有有限偏序集上对合宽度一致有界，**当且仅当**商代数 $A / J(A)$ 一致有界，**当且仅当** $A$ 不存在到任何除环的环同态，**当且仅当**一致上界 $\le 6$；对**任意**域 $K$ 上全体非平凡有限维 $K$-代数，上述条件与“$A$ 为无限环且无除环商”完全等价，彻底消除了半单性、可分性与 Wedderburn–Malcev 分裂假设。
  2. **矩阵环及夹心代数的精确一致对合宽度 `= 4`**：证明对任意特征 $\ne 2$ 的除环 $D$（含四元数体 $\mathbb{H}$），若 $M_2(D)$ 中三个对合之积为 $I_2$ 则必有一个是 $\pm I_2$；将其沿覆盖边推演，得出只要 $\zeta_P \in I_1(P, M_2(D))$ 能写成 $3$ 个对合之积，偏序集的哈斯图就必可 $12$-染色。代入色数为 $13$ 的 `ZykovPoset 12` 立即证明 $3$ 个对合不够，结合偶维上界 $\le 4$ 确定 $M_2(D)$（中心无限）以及一切夹在偶维矩阵直积与 $M_2(D)$ 之间的非半单/非半准素代数（如 $M_2(\mathbb{Q}[\varepsilon]/(\varepsilon^2))$ 与 $M_2(\mathbb{Q}[X])$）的一致对合宽度精确等于 **`4`**。
- **Informal Statement (English)**：In the **incidence algebra** $I(P, A)$ of a finite poset $P$ over an algebra $A$ (upper-triangular matrices supported on pairs $x \le y$), let $I_1(P, A)$ be the group of unit-diagonal elements; an **involution** satisfies $M^2 = 1$, and the **involution width** of an element is the fewest involutions whose product equals it. Building on D-005.3's simple-algebra dichotomy, we establish two closing breakthroughs:
  1. **Jacobson-radical invariance and complete classification for all semiprimary & finite-dimensional algebras**: Combining a universal Peirce-block Sylvester solver (which collapses width to $\le 4$ for even sizes and $\le 6$ in general for *any* $K$-algebra receiving a unital homomorphism from $\prod M_{n_i}(K)$ over an infinite field $K$) with characteristic-free matrix-unit lifting modulo nil ideals, we prove that for any **semiprimary** $K$-algebra $A$ over an infinite field $K$ (meaning $A / J(A)$ is semisimple with nilpotent Jacobson radical $J(A)$), $I_1(P, A)$ has uniformly bounded involution width across all finite posets **if and only if** $A / J(A)$ does, **if and only if** $A$ admits no ring homomorphism to a division ring, **if and only if** the uniform width is $\le 6$. Over *any* field $K$ (finite or infinite), the same 4-way equivalence holds for every nontrivial finite-dimensional $K$-algebra $A$ (with the algebraic condition `Infinite A ∧ ∀ D, IsEmpty (A →+* D)`), removing all semisimplicity, separability, and Wedderburn–Malcev hypotheses.
  2. **First exact non-trivial matrix-ring uniform width `= 4`**: For any division ring $D$ with $\operatorname{char} D \neq 2$ (including $\mathbb{H}$), if three involutions in $M_2(D)$ multiply to $I_2$ then at least one is $\pm I_2$; propagating this along covering edges forces the Hasse graph of $P$ to be $12$-colorable whenever $\zeta_P \in I_1(P, M_2(D))$ is a product of $3$ involutions. Evaluating on `ZykovPoset 12` (Hasse chromatic number $13$) rules out width $\le 3$, pinning down the exact uniform involution width to **`4`** for $M_2(D)$ (with infinite center) and for every algebra sandwiched between an even matrix product and $M_2(D)$ (including non-semisimple $M_2(\mathbb{Q}[\varepsilon]/(\varepsilon^2))$ and non-semiprimary $M_2(\mathbb{Q}[X])$).
- **Lean 代码**：[D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/](./D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/candidate.lean)（含配套复用模块 [HelperD005_1.lean](./D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/HelperD005_1.lean)、[HelperD005_2.lean](./D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/HelperD005_2.lean)、[HelperD005_3.lean](./D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/HelperD005_3.lean)）— 核心声明：
  - `IncidenceAlgebra.uniformlyBoundedInvolutionWidth_of_surjective`
  - `IncidenceAlgebra.involution_width_le_of_algHom_pi_matrix`
  - `IncidenceAlgebra.exists_algHom_pi_matrix_of_isNilpotent_ker`
  - `IncidenceAlgebra.semiprimary_involution_width_tfae`
  - `IncidenceAlgebra.finiteDim_algebra_involution_width_tfae`
  - `IncidenceAlgebra.matrix2_three_involutions_has_scalar`
  - `IncidenceAlgebra.hasse_colorable_twelve_of_zeta_three_involutions_matrix2`
  - `IncidenceAlgebra.not_isProdInvolutionsLe_three_zeta_zykov12_matrix2`
  - `IncidenceAlgebra.exact_uniform_involution_width_eq_four`
  - `IncidenceAlgebra.exact_uniform_involution_width_eq_four_of_algHom_and_hom`
- **组合来源**：`[D-005.3 定向强化升级版] Order × Combinatorics × NoncommutativeAlgebra × RingTheory`（在 [D-005.3](./D005_3_incidence_algebra_noncommutative_involution_width_dichotomy.md) 基础上引入 Peirce 分块 Sylvester 方程、无特征限制幂零理想模矩阵单位提升，以及 `M₂(D)` 三对合 12-染色哈斯图障碍与 `ZykovPoset 12` 精确下界）
- **内核验证**：`Mathlib (v4.37.0-rc2)`，纯 Mathlib 增量构建（主源码 `candidate.lean` 2015 行 + `HelperD005_1.lean` + `HelperD005_2.lean` + `HelperD005_3.lean`），0 `sorry`，10 个核心声明全部通过传递公理审计，仅依赖 `[propext, Classical.choice, Quot.sound]`，含 4 个顶层非退化 `example`（涵盖非半单 $M_2(\mathbb{Q}[\varepsilon]/(\varepsilon^2))$、无界 $T_2(\mathbb{Q})$、非半准素无限维 $M_2(\mathbb{Q}[X])$ 与特征 2 非半单 $M_2(\mathbb{F}_2(t)[\varepsilon]/(\varepsilon^2))$）。
- **文献查重**：
  - 查询词：`(incidence algebra product of involutions Jacobson radical) AND (semiprimary algebra incidence algebra involution width) AND (incidence algebra matrix ring four involutions sharp bound)`
  - OpenAlex 命中数：`0`（arXiv 已跳过）
  - 最相关先例：
    1. W. H. Gustafson, P. R. Halmos, H. Radjavi (1976, *Linear Algebra Appl.* 13, 157–162)：证明域上 $GL_n(F)$ 中 $\det=\pm 1$ 的单个矩阵为 $\le 4$ 个对合之积；本工作研究一般有限偏序集关联代数 $I_1(P, A)$，并证明 $M_2(D)$（$\operatorname{char} D \neq 2$，中心无限）及夹心代数在全体有限偏序集上的一致宽度精确等于 $4$。
    2. C. de Seguins Pazzis (2018, *J. Algebra*, `arXiv:1808.01579`, Prop. 3.7)：证明任意域上 $\det=\pm 1$ 的循环矩阵可写为 3 个对合之积；本工作通过 Peirce 分块 Sylvester 消元将常数坍缩（偶维 $\le 4$、一般 $\le 6$）推广至任意接收 $\prod M_{n_i}(K)$ 同态的（可非半单、非半准素）$K$-代数。
    3. X. Hou, Y. Li, M. Zheng (2017, *Linear Algebra Appl.* 532, `S0024379517304111`)：研究全序链上三角矩阵群 $UT(n, R)$ 的对合分解；本工作面向一般有限偏序集关联代数，借助哈斯图 12-染色障碍给出非平凡下界 $>3$。
    4. N. Jacobson (*Structure of Rings*, Ch. III §8) / T. Y. Lam (*A First Course in Noncommutative Rings*, §21)：幂零理想模下提升矩阵单位属经典环论结果，在本工作中作为无 Wedderburn–Malcev 依赖的桥接引理。
