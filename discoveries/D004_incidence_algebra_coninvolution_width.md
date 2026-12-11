# D-004 · `Tier A` — 有限偏序关联代数的非交换 Hilbert 90、有限域共对合计数与共对合宽度三分律

- **自然语言表述（中文）**：给定有限偏序集 $P$，其关联代数 $I(P, K)$ 是由满足“仅当 $x \le y$ 时 $(x,y)$ 项非零”的广义上三角阵构成的代数；若域 $K$ 带有一个非平凡对合自同构 $\sigma$（如复共轭），满足 $A \cdot \sigma(A) = 1$ 的元素称为**共对合**。我们证明：（1）对任意有限偏序集 $P$ 与任意带对合 $\sigma \ne \mathrm{id}$ 的域 $K$（含特征 2），$A$ 是共对合当且仅当 $A = S \cdot \sigma(S)^{-1}$（非交换 Hilbert 90），由此立即得出有限域 $\mathbb{F}_{q^2}$ 上共对合的精确个数为 $(q+1)^{|P|} q^{\#\{x < y\}}$；（2）在复关联代数 $I(P, \mathbb{C})$ 中，一个元素可写成 3 个共对合之积当且仅当其所有对角元模长为 1（在所有 $I(P,\mathbb{C})$ 上将经典 4-共对合界严格改进为 3）；（3）若 $P$ 的无向 Hasse 覆盖图（相邻偏序元素连边构成的图）含圈，则存在对角全为 1 的幂幺元无法写成 2 个共对合之积，从而对所有高度 $\le 2$ 的偏序集给出精确三分律：共对合宽度为 1 当且仅当 $P$ 是反链，为 2 当且仅当 Hasse 图为非空森林，为 3 当且仅当 Hasse 图含圈；（4）对上三角 Borel 群 $B_n(\mathbb{C})_{S^1}$，宽度在 $n \le 1$ 为 1、$n=2,3$ 为 2、$n \ge 6$ 为 3；且在高度 3 的无圈 5 点 X-树上宽度已为 3，说明无圈判据在高度 3 不再充分。
- **Informal Statement (English)**：For a finite poset $P$, the incidence algebra $I(P, K)$ consists of generalized upper-triangular matrices supported on $x \le y$; given a nontrivial involutive field automorphism $\sigma$ (such as complex conjugation), an element $A$ is **coninvolutory** if $A \cdot \sigma(A) = 1$. We prove: (1) **Noncommutative Hilbert 90 & exact enumeration**: over any field $(K, \sigma)$ with $\sigma \ne \mathrm{id}$ (including $\mathrm{char}\,K = 2$), $A \cdot \sigma(A) = 1 \iff A = S \cdot \sigma(S)^{-1}$ for some unit $S \in I(P, K)^\times$, yielding $\#\mathrm{Coninv}(I(P, \mathbb{F}_{q^2})) = (q+1)^{|P|} q^{\#\{x < y\}}$; (2) **Universal 3-coninvolution theorem**: in $I(P, \mathbb{C})$, $f$ is a product of 3 coninvolutions iff $\|f(x,x)\|=1$ for all $x$ (sharpening Ballantine's bound of 4 to 3 across all incidence algebras), with a finite-field analog when $|U_1(K)| \ge \mathrm{height}(P)$; (3) **Hasse cycle obstruction & height $\le 2$ trichotomy**: any cycle in the undirected Hasse covering graph $H(P)$ forces a unipotent element that is not even weakly $c$-invertible, yielding an exact trichotomy for height $\le 2$ posets (width 1 iff antichain; width 2 iff $H(P)$ is a nonempty forest; width 3 iff $H(P)$ has a cycle); (4) **Borel phase transition & height-3 counterexample**: $B_n(\mathbb{C})_{S^1}$ has width 1 for $n \le 1$, width 2 for $n = 2, 3$, and width 3 for all $n \ge 6$ (via an explicit 6-term unipotent, sharply contrasting with $GL_n(\mathbb{C})$), while the acyclic 5-point X-tree already has width 3.
- **Lean 代码**：[D004_incidence_algebra_coninvolution_width/candidate.lean](./D004_incidence_algebra_coninvolution_width/candidate.lean)（配套辅助模块：[Helper.lean](./D004_incidence_algebra_coninvolution_width/Helper.lean)）— 核心声明：
  - `hilbert90_incidenceAlgebra`
  - `card_coninvolutory_finiteField`
  - `isProdConinvolutory_three_of_rank_unitary`
  - `isProdConinvolutory_three_iff_complex`
  - `exists_conj_eigenspace_block_diag`
  - `hasse_cycle_obstruction`
  - `height_le_two_trichotomy`
  - `borel_width_one_of_le_one`
  - `borel_width_two_fin_two`
  - `borel_width_two_fin_three`
  - `borel_width_three_ge_six`
  - `x_tree_counterexample`
- **组合来源**：`[DIRECTED_3CHAIN] Order × Combinatorics × LinearAlgebra`（`Order/MobiusInversion/Radical.lean` × `Combinatorics/Enumerative/IncidenceInvolution.lean` × `LinearAlgebra/Matrix/ConinvolutoryFour.lean`）
- **内核验证**：`Mathlib (v4.37.0-rc2)`，纯 Mathlib 自包含（内联 `IncidenceAlgebra`），0 `sorry`，传递公理仅 `[propext, Classical.choice, Quot.sound]`，含 3 个顶层非退化 `example`（$B_6(\mathbb{C})$ 反例、4-冠 $K_{2,2}$、3-链分解）。
- **文献查重**：
  - 查询词：`(coninvolutory OR coninvolution OR product of coninvolutions) AND (incidence algebra OR upper triangular OR Borel subgroup)`
  - OpenAlex 命中数：`15`（`MODERATE_OVERLAP`）
  - 最相关先例：
    1. `arXiv:2008.00575v1` (*Coninvolutions on Upper Triangular Matrix Group over the Ring of Gaussian Integers and Quaternions integers modulo $p$*, 2020)：Theorem 1.1 仅针对全序上三角阵 $T_n(\mathbb{Z}_p[i])$（奇素数 $p$）给出计数 $|U(\mathbb{Z}_p[i])|^n p^{n(n-1)/2}$；本定理通过非交换 Hilbert 90 与陪集纤维将其一次性推广到**任意有限偏序集 $P$ 与任意特征（含 $\mathrm{char}=2$）的有限域 $\mathbb{F}_{q^2}$**。
    2. Ballantine (1978) & `arXiv:2603.10719` (*On the Product of coninvolutory Affine Transformations*, 2026)：Theorem 1.5 对 $GL_n(\mathbb{C})$ 与 $\mathrm{Aff}(n,\mathbb{C})$ 给出 4-共对合上界，Prop. 3.8 证其中任意幂幺元均为 2 个共对合之积；本定理在任意有限偏序关联代数 $I(P, \mathbb{C})$ 上将普适上界严格收紧至 **3**，并揭示 $B_n(\mathbb{C})_{S^1}$ ($n \ge 6$) 与无圈高度-3 X-树中均存在连弱 $c$-可逆都不成立的幂幺反例，与 $GL_n(\mathbb{C})$ 形成尖锐反差。
- **综合评分**：`8.0 / 10`（精确加权 `7.99`：原创增量 `8.2` · 数学深度 `7.6` · 简洁普适 `8.2` · 尖锐复用 `8.0`）
- **可扩展性**：`Medium (7.0 / 10)` — 可自然推进至补齐 Borel 群 $B_4(\mathbb{C})_{S^1}, B_5(\mathbb{C})_{S^1}$ 的精确宽度并刻画高度 $\ge 3$ 中宽度为 2 的偏序集禁子结构。
- **审稿评语**：将非交换 Hilbert 90、有限域精确计数（全面推广 arXiv:2008.00575）、普适 3-共对合定理（将 Ballantine 的 4 降至 3）、高度 $\le 2$ 精确三分律及 $B_n(\mathbb{C})_{S^1}$ ($n \ge 6$) 维度相变统一于任意有限偏序关联代数，结构完整且尖锐。
