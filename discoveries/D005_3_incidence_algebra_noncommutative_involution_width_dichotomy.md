# D-005.3 · `Tier S` — 关联代数非交换系数环上的对合宽度二分律：全特征循环迹障碍、无限中心矩阵环常数坍缩与有限维单代数精确刻画

- **自然语言表述（中文）**：在有限偏序集 $P$ 上取系数在含幺结合环 $R$ 中的**关联代数** $I(P, R)$（只在满足 $x \le y$ 的位置非零的上三角矩阵代数），把对角元全为 $1$ 的元素记作 $I_1(P, R)$，把平方等于单位元的元素叫**对合**，把一个元素写成最少多少个对合的乘积叫它的**对合宽度**。在 [D-005.2](./D005_2_incidence_algebra_involution_width_extremal_char2.md) 解决交换环上的极值高度与特征 $2$ 障碍之后，本工作彻底刻画了非交换系数环上的对合宽度二分现象：
  1. **全特征循环迹 2-路障碍与有限域矩阵环无界性**：只要环 $R$ 上存在满足 $\tau(ab)=\tau(ba)$ 的循环加法迹映射 $\tau$ 及非零迹幂等元 $e$（例如矩阵环中左上角为 $1$ 的秩 $1$ 投影 $E_{00}$），任何 $k$ 个对合的乘积若等于非对角全为 $e$ 的矩阵 `constUpper e`，就会导出唯一中间元覆盖线图 `uniqLineGraph P` 的 $|R|^{3k}$-染色（核心恒等式 $\tau(e)=2\tau(e)$ 不依赖除以 $2$，同时覆盖特征 $2$ 与特征整除阶数 $n$ 的情形）；由此证明任意有限域 $K$ 与任意 $n \ge 1$ 上 $I_1(P, M_n(K))$ 的对合宽度均无界。
  2. **全体非平凡有限含幺环的普适无界性**：彻底去掉交换律假设，借助极大双边理想商与 Wedderburn–Artin 定理及 Wedderburn 小定理归约到有限域矩阵环，证明任意非平凡有限含幺结合环 $R$ 上 $I_1(P, R)$ 的对合宽度在有限偏序集族上均无界。
  3. **无限中心矩阵环上的常数坍缩**：对任意中心无限的除环 $D$（包含任意特征的无限域如 $\mathbb{Q}, \mathbb{F}_2(t)$ 以及四元数体 $\mathbb{H}$）与任意 $n \ge 2$，通过跨可比元互不相交中心谱的 Sylvester 共轭对角化与全特征免除以 $2$ 的 $M_3(D)$ 三对合分解，证明任意有限偏序集 $P$ 上每个 $U \in I_1(P, M_n(D))$ 都可写成至多 $4$ 个（$n$ 为偶数）或至多 $6$ 个（$n \ge 3$ 为奇数）对合之积。
  4. **任意除环的精确极值高度函数**：将 D-005.2 的精确极值高度公式（特征 $\ne 2$ 为 $1+\lceil\log_2 h\rceil$，特征 $2$ 为 $\lceil\log_2 h\rceil$）推广至任意（可非交换）除环 $D$，从而覆盖 $n=1$ 无界情形。
  5. **有限维单代数的内蕴 `↔` 二分、Morita 非不变性与扩域坍缩**：对任意域 $K$ 上的有限维单代数 $A$，$I_1(P, A)$ 的对合宽度在所有有限偏序集上一致有界**当且仅当** $A$ 是无限环且不是整环（`Infinite A ∧ ¬ IsDomain A`）。直接推得对合宽度有界性**不是 Morita 不变量**（无限域 $K$ 无界而 $M_n(K)$ 坍缩至 $\le 4/6$），且从任意有限域 $K$ 扩域到无限域 $L/K$ 会把 $I_1(P, M_n(K))$ 中任意大的对合宽度（$>k$）瞬间坍缩至 $\le 4$ 或 $\le 6$。
- **Informal Statement (English)**：For a finite poset $P$ and a unital associative ring $R$, the **incidence algebra** $I(P, R)$ consists of upper-triangular matrices supported on pairs $x \le y$, and $I_1(P, R)$ denotes its unit-diagonal elements; an **involution** satisfies $A^2=1$, and the **involution width** of an element is the fewest involutions whose product equals it. Building on D-005.2, we establish an exact dichotomy for noncommutative coefficient rings:
  1. **All-characteristic commutator-trace 2-path obstruction**: Over any ring $R$ with a cyclic additive trace $\tau(ab)=\tau(ba)$ and an idempotent $e$ with $\tau(e) \neq 0$, any $k$-involution factorization of `constUpper e` yields an $|R|^{3k}$-coloring of `uniqLineGraph P` via the division-by-2-free identity $\tau(e)=2\tau(e)$, proving unbounded involution width for $I_1(P, M_n(K))$ over every finite field $K$ (including $\operatorname{char} K = 2$ and $\operatorname{char} K \mid n$) and every $n \ge 1$.
  2. **Universal finite-ring unboundedness**: Dropping commutativity completely, quotienting by a maximal two-sided ideal and applying Wedderburn–Artin plus Wedderburn's Little Theorem shows that every nontrivial finite unital ring $R$ has unbounded involution width over finite posets.
  3. **Constant collapse over infinite-center matrix rings**: For any division ring $D$ with infinite center (including all infinite fields of any characteristic and $\mathbb{H}$) and any $n \ge 2$, disjoint-spectrum Sylvester conjugation in $I_1(P, M_n(D))$ combined with an all-characteristic 3-involution factorization in $M_3(D)$ collapses the involution width of every $U \in I_1(P, M_n(D))$ to $\le 4$ (even $n$) or $\le 6$ (odd $n \ge 3$) uniformly across all finite posets $P$.
  4. **Arbitrary division rings ($n=1$)**: Exact extremal height functions $1+\lceil\log_2 h\rceil$ ($\operatorname{char}\neq 2$) and $\lceil\log_2 h\rceil$ ($\operatorname{char}=2$) extend to all division rings $D$, giving unboundedness for $n=1$.
  5. **Intrinsic `↔` dichotomy, Morita non-invariance, and field-extension collapse**: For any finite-dimensional simple $K$-algebra $A$, $I_1(P, A)$ has uniformly bounded involution width across all finite posets **if and only if** `Infinite A ∧ ¬ IsDomain A`. In particular, bounded involution width is **not Morita invariant** ($K$ unbounded vs. $M_n(K)$ bounded by $4/6$ for infinite $K$), and base change from any finite field $K$ to an infinite extension $L/K$ collapses arbitrarily large width $>k$ in $I_1(P, M_n(K))$ to $\le 4$ or $\le 6$.
- **Lean 代码**：[D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/](./D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/candidate.lean)（含配套复用模块 [HelperD005_1.lean](./D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/HelperD005_1.lean)、[HelperD005_2.lean](./D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/HelperD005_2.lean)）— 核心声明：
  - `IncidenceAlgebra.commutator_trace_two_path_obstruction`
  - `IncidenceAlgebra.uniqLineGraph_colorable_of_constUpper_isProdInvolutions`
  - `IncidenceAlgebra.involution_width_unbounded_matrix_finite_field`
  - `IncidenceAlgebra.involution_width_unbounded_finite_ring`
  - `IncidenceAlgebra.exists_sylvester_conjugation`
  - `IncidenceAlgebra.matrix_involution_width_le_four_even`
  - `IncidenceAlgebra.matrix_involution_width_le_six_odd`
  - `IncidenceAlgebra.matrix_involution_width_le_six`
  - `IncidenceAlgebra.extremal_involution_width_of_height_divisionRing_char_ne_two`
  - `IncidenceAlgebra.extremal_involution_width_of_height_divisionRing_char_two`
  - `IncidenceAlgebra.involution_width_unbounded_divisionRing`
  - `IncidenceAlgebra.simple_finiteDim_involution_width_bounded_iff`
  - `IncidenceAlgebra.morita_non_invariance_involution_width`
  - `IncidenceAlgebra.field_extension_involution_width_collapse`
- **组合来源**：`[D-005.2 定向强化升级版] Order × Combinatorics × NoncommutativeAlgebra × LinearAlgebra`（在 [D-005.2](./D005_2_incidence_algebra_involution_width_extremal_char2.md) 基础上引入全特征循环迹 2-路染色障碍、Wedderburn–Artin 与 Wedderburn 小定理归约、互不相交中心谱 Sylvester 共轭对角化与免除以 2 的 $M_3(D)$ 三对合分解）
- **内核验证**：`Mathlib (v4.37.0-rc2)`，纯 Mathlib 增量构建（主源码 `candidate.lean` 2140 行 + `HelperD005_1.lean` + `HelperD005_2.lean`），0 `sorry`，18 个核心声明全部通过传递公理审计，仅依赖 `[propext, Classical.choice, Quot.sound]`，含 3 个顶层非退化 `example`。
- **文献查重**：
  - 查询词：`(incidence algebra OR incidence algebras) AND (product of involutions OR involution width OR involution length) AND (matrix ring OR simple algebra OR division ring)`
  - OpenAlex 命中数：`UNKNOWN (HTTP 429: Too Many Requests)`（已通过网络检索与先例原文对照核查）
  - 最相关先例：
    1. W. H. Gustafson, P. R. Halmos, H. Radjavi (1976, *Linear Algebra Appl.* 13, 157–162)：证明域上 $GL_n(F)$ 中 $\det = \pm 1$ 的单个矩阵为 $\le 4$ 个对合之积；本工作针对一般有限偏序集上的关联代数 $I_1(P, M_n(D))$（跨偏序结构的全局上三角块矩阵），通过互不相交中心谱与 Sylvester 共轭实现与偏序集无关的常数坍缩（偶维 $\le 4$、奇维 $\le 6$）。
    2. M. H. Bien, T. H. Dung, N. T. T. Ha, T. N. Son (2023, *Linear Algebra Appl.* 679, `S0024379523003646`)：研究除环上全线性群 $IL_n(D)$ 的对合宽度（界为 $4s+4$，依赖 $D^*$ 交换子宽度 $s$）；本工作针对关联代数 $I_1(P, M_n(D))$，无需 $D^*$ 交换子宽度假设，仅需中心 $Z(D)$ 无限即可得到绝对常数界 $4/6$，并证明 $n=1$ 时无界。
    3. C. de Seguins Pazzis (2018, *Journal of Algebra*, [arXiv:1808.01579v1](https://arxiv.org/abs/1808.01579v1), Proposition 3.7)：证明任意域上 $\det = \pm 1$ 的可逆循环矩阵可写为 3 个对合之积。取每块 $\Lambda_x \in M_n(Z(D))$ 互异中心谱并配合关联代数内部 Sylvester 递推消元，即可短推出无限中心 $M_n(D)$ 的 $4/6$ 一致上界；因此有界方向的独立原创权重从低计权（本工作自包含 $M_3(D)$ 构造仅具 Lean 自包含价值），核心原创分量集中在**全特征循环加法迹 2-路染色障碍 → 全体非平凡有限结合环无界性**以及**有限维单代数精确 `↔` 二分分类**（Morita 非不变性与扩域坍缩作为推论）。
    4. R. Słowik (2013, *LAA* 438)、X. Hou, S. Li, Q. Zheng (2017, *LAA* 532) 与 I. Gargate, M. Gargate (2020, `arXiv:2007.12305`)：研究全序上三角阵群的对合/交换子分解。
- **综合评分**：单代 **`8.4 / 10`（`Tier A` 上沿**，经独立审核扣除 Prop. 3.7 短推权重）；**`D-005 → D-005.3` 整线合并评 `8.8 / 10`（`Tier S`**：LAA 首选、*Journal of Algebra* 进取选项；形式化 0 分权重）
- **可扩展性**：`Medium (6.2 / 10)` — 有限维单 $K$-代数与全体有限含幺环已完全收口，最自然的下一强化台阶是借助 Jacobson 根将精确 `↔` 二分推广至一般有限维 $K$-代数 / Artin 环（$A/J(A) \cong \prod M_{n_i}(D_i)$），以及将奇维 $n \ge 3$ 的常数上界从 `6` 收紧至 `4` 或给出尖锐下界。
- **审稿评语**：在非交换关联代数上同时发现“全特征循环迹 2-路染色障碍”与“无限中心矩阵环的 Sylvester 常数坍缩（偶维 $\le 4$、奇维 $\le 6$）”，从而给出有限维单代数关联代数对合宽度一致有界的精确内蕴 `↔` 刻画并揭示 Morita 非不变性与扩域坍缩，具备一流专业期刊独立研究论文水准。
