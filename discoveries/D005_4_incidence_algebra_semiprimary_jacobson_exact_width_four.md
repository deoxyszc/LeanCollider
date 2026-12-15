# D-005.4 — 关联代数半准素/有限维代数的 Jacobson 根不变性完整分类与非平凡矩阵环精确一致对合宽度 `= 4`

- **内部盲审**：v6 · D-005 + D-005.1 + D-005.2 + D-005.3 + D-005.4 · Tier S · 8.5/10 · 可扩展性 8.7/10（High）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.6 | 8.2 | 8.7 | 8.3 | 8.455 | 8.7 | 7.5 |
| 质疑 | 7.5 | 7.1 | 7.9 | 7.3 | 7.430 | 8.0 | 6.5 |
| 技术 | 8.6 | 8.2 | 8.7 | 8.5 | 8.485 | 8.8 | 7.0 |

<details><summary>学术评语</summary>

- **核心贡献**：整线建立有限偏序集关联代数I_1(P,R)对合宽度理论：由Hasse图色数与特征2唯一中间元2-路染色导出零误差极值高度公式（1+⌈log_2 h⌉与⌈log_2 h⌉），反驳全序常数界并揭示特征2更小；构造SplitBlowSub证二分哈斯图无界及共对合双向分离；用循环迹2-路染色证有限环及一切具有限商环（含M_n(Z)）无界；以Peirce–Sylvester坍缩与幂零提升完成有限维及无限域半准素代数TFAE刻画，并借12-染色定出无限中心M_2(D)（特征!=2）精确一致宽度4。
- **主要局限**：主要局限：上界侧（Peirce–Sylvester、幂零提升、de Seguins Pazzis）以经典工具整合为主；M_2(D)三对合含标量元刚性对n&gt;=3与特征2结构性失效，致奇维（上界6）、偶维n&gt;=4与特征2矩阵环均缺匹配下界；二分哈斯图高度界仍有±1间隙；半准素TFAE依赖无限基域，未覆盖中心有限的无限除环上矩阵环等既无有限商又无除环商的环。文献核查限于公开检索，未排除未索引或异名文献。
- **后续方向**：目标：确定任意n&gt;=2与任意特征下M_n(D)的精确一致对合宽度，并判定中心为有限域的无限维除环上M_2(D)等无无限中心环的有界性；联系：承接已证Peirce–Sylvester 4/6上界、循环迹2-路染色与M_2的12-染色障碍，突破互异中心谱与三对合标量刚性的结构限制；贡献：闭合高维奇偶及特征2宽度间隙，将半准素分类推进至无基域无限性假设的一般Artin/结合环。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线建立有限偏序集关联代数对合宽度理论：给出特征≠2与特征2零误差高度公式（⌈log₂h⌉+1 与 ⌈log₂h⌉）；以 SplitBlowSub 秩瓶颈证二分哈斯图无界；用循环加法迹 2-路染色证有限环及具有限商环（含 M_n(Z)）无界；以 Peirce-Sylvester 消元与幂零提升完成有限维及无限域半准素代数有界性二分（U=D_U(D_U U) 使其等价于对合对角情形），并借覆盖边翻转 12-染色定出特征≠2无限中心 M_2(D) 精确宽度 4。未见直接先例（存未核尽不确定性）。
- **主要局限**：上界与极值见证主要为经典工具整合（块折半、Peirce-Sylvester 消元、de Seguins Pazzis、Trotter-Wang 与 Jacobson 幂零提升），M_2(D) 三对合含标量引理本身仅 3 行交换对合论证；核心未解边界含中心有限的无限除环（如 Z(D)=F_p）上矩阵环及既无有限商又无除环商的非半准素环；一致宽度精确值仅定出特征≠2无限中心 M_2(D) 及其夹心代数（对 U(x,x)^2=1 仅得 ≤5），奇维 n≥3、偶维 n≥4 及特征 2 均缺匹配下界。
- **后续方向**：目标：确定任意除环 D（含特征 2 及中心有限无限除环）上全部 n≥2 的 I_1(P,M_n(D)) 精确一致宽度，并刻画既无有限商又无除环商的一般非半准素环有界性判据；联系：承接 Peirce-Sylvester 4/6 上界、循环迹 2-路障碍与 M_2(D) 12-染色下界，突破无限中心谱分离与 n=2 三对合标量刚性限制；贡献：补齐奇维 4–6 间隙与 n≥4/特征 2 下界空白，将有限维与无限域半准素二分推进为一般结合环关联代数对合宽度的完整理论。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：整线建立有限偏序集关联代数对合宽度理论，量词与范围核验严谨：给出两特征零误差极值高度公式（⌈log₂h⌉+1对⌈log₂h⌉）；以SplitBlowSub秩瓶颈与循环加法迹2-路染色障碍证明全体非平凡交换环、有限结合环及一切存在有限商环的环（含Mₙ(Z)）均无界；借Peirce–Sylvester消元与幂零核提升完成有限维及无限域半准素代数一致有界性TFAE分类（且对有界性I₁(P,A)与U(x,x)²=1等价）；以M₂(D)覆盖边翻转12-染色定出精确宽度4。公开检索未见直接先例。
- **主要局限**：核验后的核心局限集中在机制边界与未定常数：第一，上界侧（Peirce–Sylvester、幂零提升、de Seguins Pazzis）与极值偏序集存在性（Trotter–Wang）以经典工具整合为主，且M₂(D)三对合含标量元引理仅需3行特征空间论证并止步于n=2、特征非2；第二，n≥3（奇维4–6间隙与偶维n≥4下界）及特征2矩阵环无匹配下界；第三，半准素TFAE要求基域无限，未覆盖有限中心无限维除环上矩阵环等无有限商、无除环商环；第四，二分哈斯图紧高度界留±1间隙。
- **后续方向**：目标：确定无限中心Mₙ(D)（全体n≥3及特征2）的精确一致对合宽度，并突破基域无限性限制，判定中心为有限域的无限维除环上矩阵环等无有限商、无除环商环的有界性；联系：直接承接本文Peirce–Sylvester坍缩（4/6界）、循环迹2-路障碍及M₂(D)覆盖边翻转12-染色框架；贡献：消除高维奇偶与特征2宽度间隙并摆脱中心谱依赖，使关联代数对合宽度分类在维数、特征与环类上全面收口。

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
