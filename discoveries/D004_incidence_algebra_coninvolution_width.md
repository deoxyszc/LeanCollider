# D-004 — 有限偏序关联代数的非交换 Hilbert 90、有限域共对合计数与共对合宽度三分律

- **内部盲审**：v6 · D-004 · Tier B · 6.5/10 · 可扩展性 7.6/10（High）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 7.1 | 6.6 | 7.0 | 6.9 | 6.900 | 7.6 | 5.2 |
| 质疑 | 6.4 | 6.1 | 6.5 | 6.2 | 6.300 | 7.6 | 5.5 |
| 技术 | 6.6 | 6.3 | 6.8 | 6.1 | 6.475 | 7.2 | 5.5 |

<details><summary>学术评语</summary>

- **核心贡献**：在有限偏序集关联代数 I(P,K) 上建立四项结果：(1)全特征非交换 Hilbert 90 与 F_{q^2} 精确计数 (q+1)^|P|q^{#{x&lt;y}}，推广 arXiv:2008.00575；(2)在 |U_1(K,σ)|≥height(P)（含 I(P,C)_{S^1}）上证宽度紧上界 3；(3)借覆盖边 S^1 单值性建立高度≤2 宽度 1/2/3 三分律（反链/森林/含圈）；(4)证 B_n(C)_{S^1} 在 n≤1,2..3,≥6 宽为 1,2,3，无圈 X-树宽 3。
- **主要局限**：局限：(1)定理(1)属分裂可解群 Galois 上同调 H^1=1 的初等特化；(2)同口径下 S^1-谱在 GL_n(C) 宽已为 2（arXiv:2506.15336），故 I(P,C)_{S^1} 的 3-界是约束导致的宽 2 升宽 3 上界而非改进 4-界；(3)B_4,B_5、高度≥3 一般判据及 F_{q^2} 上 q+1&lt;height(P) 未决，X-树仅给出 I_2 特例未抽象为一般障碍；(4)付费全文及 MathSciNet/zbMATH 未核查，存不确定性。
- **后续方向**：目标：借复数域上弱/强 c-可逆等价性求解 UA·bar(U)=A，确定 B_4(C)_{S^1} 与 B_5(C)_{S^1} 精确宽度，建立高度≥3 有限偏序集宽度 2 与 3 的充要组合刻画，并补齐有限域 F_{q^2} 上 q+1&lt;height(P) 紧界与弱/强 c-可逆判定；联系：直接延展覆盖边单值性障碍、特征空间块对角化及 X-树长-2 实部可分性方程；贡献：完成一般有限偏序集关联代数与全部复 Borel 群的共对合宽度完整分类。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：在有限偏序集关联代数I(P,K)上建立全特征非交换Hilbert 90并给出F_{q²}共对合精确计数，将arXiv:2008.00575推广至任意有限偏序集与特征2；在|U_1(K,σ)|≥height(P)（含C及q+1≥height(P)的F_{q²}）证得3-共对合紧上界；发现覆盖边S¹全纯障碍并完成高度≤2精确三分律；在B_n(n≥6)以迫零约化得4-圈矛盾，并在无圈5点X-树揭示独立于Hasse圈的长-2区间实部可分性障碍。
- **主要局限**：第一，I(P,K)^×为分裂可解代数群，Hilbert 90与计数直接源于经典Galois上同调H¹(Γ,G)=1。第二，同口径下特征值全落S¹的矩阵在GL_n(C)中宽已为2（arXiv:2506.15336），故I(P,C)_{S¹}的宽3界是偏序约束下的上界而非对GL_n宽4界的改进，证明仅需对角扰动加Sylvester对角化。第三，X-树仅证单个I_2特例、未提炼一般高度≥3障碍理论，B_4与B_5及小q有限域仍未决；部分LAA文献仅见摘要存不确定性。
- **后续方向**：目标：判定B_4(C)_{S¹}与B_5(C)_{S¹}的共对合宽度，并建立任意有限偏序集在I(P,C)中宽度为2或3的充要组合/高阶障碍刻画及小q有限域紧界；联系：直接承接覆盖边S¹全纯障碍、X-树长-2实部可分性障碍及C上弱/强c-可逆等价性；贡献：突破高度2限制，将现有特例反例升格为关联代数共对合宽度的完整结构分类理论。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：对任意有限偏序集与含特征 2 的带对合域，以区间归纳证得非交换 Hilbert 90 及 F_{q^2} 精确计数；借秩移位与 Sylvester 对角化证得 I(P,C)_{S^1}（及 |U_1(K,sigma)|&gt;=height(P) 的一般带对合域）共对合宽度至多为 3；以覆盖边相位全纯障碍完成高度&lt;=2 偏序集精确三分律；并给出 B_n(n&gt;=6) 与无圈高度-3 X-树的幂幺反例，揭示偏序约束对 S^1-谱宽度的抬升效应。
- **主要局限**：第一，同口径下 GL_n(C) 中全 S^1-谱元素宽度已为 2，I(P,C)_{S^1} 的 3-界是偏序约束下的紧上界而非对 GL_n 4-界的同条件改进；第二，(1) 对分裂可解群属经典 Galois 上同调 H^1=1 特化；第三，B_4,B_5 未决且高度&gt;=3 仅证单点反例（未抽象 X-树的长-2 实部可分性障碍）；第四，有限域 q+1&lt;height(P) 未覆盖，部分付费墙文献全文未独立核验（不确定）。
- **后续方向**：目标：确定 B_4(C)_{S^1} 与 B_5(C)_{S^1} 的精确共对合宽度，给出任意高度有限偏序集 I(P,C)_{S^1} 宽度为 2（等价于 UA\bar U=A 可解）的完整组合刻画，并补齐有限域 q+1&lt;height(P) 的紧界；联系：直接延展已证的特征空间块对角化、高度&lt;=2 三分律及 X-树长-2 区间可分性障碍；贡献：补齐 Borel 群精确阈值并将宽度分类推广至任意高度偏序集与小有限域。

</details>
<!-- blind-review:end -->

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
