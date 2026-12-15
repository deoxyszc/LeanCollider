# D-005 — 有限偏序关联代数对合宽度的 Hasse 色数下界、无界性与共对合宽度双向分离

- **内部盲审**：v6 · D-005 · Tier B · 6.5/10 · 可扩展性 7.8/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 7.4 | 6.6 | 7.1 | 6.1 | 6.905 | 8.2 | 7.0 |
| 质疑 | 6.5 | 5.8 | 6.6 | 5.5 | 6.160 | 7.5 | 6.5 |
| 技术 | 7.0 | 6.0 | 6.8 | 5.8 | 6.480 | 7.8 | 7.0 |

<details><summary>学术评语</summary>

- **核心贡献**：整线将全序上三角阵对合分解推广至一般有限偏序集关联代数I(P,K)（char K≠2），给出四项连贯结论：(1)对角恒1且覆盖边非零元素在I(P,K)/J^2中强迫χ(H(P))≤2^(k-1)；(2)高度h≥2时对角±1元素至多需2⌈log₂ h⌉个对合（高度2精确）；(3)借移位偏序集P_{2^(2^m)+1}否定全序常数界4，构成实质结构反例；(4)在I(P,ℂ)证单位模对角元素共对合宽度恒≤3，并以4-冠K_{2,2}见证双向分离。公开摘要未见直接先例（全文未核实）。
- **主要局限**：核心局限有四：(1)一般偏序集对合宽度上下界存在指数鸿沟（⌈log₂ χ(H(P))⌉+1对2⌈log₂ h⌉），链上不能恢复常数4，P_n上为Θ(log log n)对Θ(log n)；(2)下界止步J^2商且2^(k-1)限对角恒1（任意±1仅得2^k），上界与共对合界3属标准分块折半及上三角对角化迁移；(3)K_{2,2}仅为分离见证，未提炼为一般H^1圈和乐定理，且无圈图仍可有非覆盖元导致的宽3；(4)未覆盖特征2与无穷偏序集，引言误署2017年LAA作者。
- **后续方向**：目标：判定I(P,K)（char K≠2）中对角±1元素的对合宽度是否由χ(H(P))单变量控界——证明O(log χ(H(P)))匹配上界，或在χ(H(P))=2的非欧拉分次偏序集（或一般非ζ元素）上构造宽度无界反例（并收窄P_n上log log n与log n差距）；联系：直接弥合本文J^2覆盖割下界与高度折半上界的指数鸿沟，并检验J^3高阶非线性约束；贡献：给出一般偏序集对合宽度的渐近紧刻画，或揭示超越覆盖边着色的全新高阶代数障碍。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：将Słowik(2013)与Hou–Li–Zheng(2017)全序上三角阵对合宽度问题推广至有限偏序关联代数I(P,K)(char K≠2)：(1)经I(P,K)/J^2覆盖边符号相消导出Hasse图色数下界χ(H(P))≤2^(k-1)；(2)配Erdős–Hajnal移位偏序集否定全序常数界4，构成实质结构反例；(3)证高度折半上界2⌈log_2 h⌉（h=2精确）；(4)证复情形单位圆对角共对合宽度恒≤3，并以K_{2,2}给出双向严格分离。
- **主要局限**：各环节均属初等线性代数与经典工具组合：下界止步于I(P,K)/J^2且2^(k-1)依赖对角恒1与非反链条件（任意±1对角仅得2^k）；上界2⌈log_2 h⌉未用Hasse结构，在链上发散且在移位偏序集上与下界存在指数鸿沟；共对合上界≤3直接移植Hou–Li–Zheng互异对角相似化；K_{2,2}仅给单反例，未提炼一般H^1(H(P),S^1)圈和乐判据，且无圈图亦有非覆盖边约束；仅限有限偏序集，未查付费文献库存在不确定性。
- **后续方向**：目标：判定有限偏序集I(P,K)(char K≠2)中一般±1对角元素的最坏对合宽度是否由χ(H(P))单变量控界，即证明紧上界O(log χ(H(P)))或在χ(H(P))=2的非欧拉分次偏序集/一般元素上给出常数界或发散反例；联系：直接弥合本文I(P,K)/J^2下界⌈log_2 χ(H(P))⌉+1与松高度上界2⌈log_2 h⌉的指数鸿沟，检验J^3奇秩二次约束是否产生新障碍；贡献：形成一般偏序集对合宽度的渐近紧刻画并统一全序常数界4。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：对任意有限偏序集 P 与 char K≠2 域，在关联代数 I(P,K) 中建立四项完整结论：(1)非反链且对角恒 1、覆盖边非零元素写成 k 个对合之积强迫 χ(H(P))≤2^(k-1)，揭示全序常数界 4 依赖 χ(H)=2；(2)高度 h≥2 时对角 ±1 元素至多需 2⌈log_2 h⌉ 个对合（任意特征成立）；(3)借移位偏序集 P_(2^(2^m)+1) 证无界性；(4)在 I(P,ℂ) 中证单位模对角元素共对合宽度恒 ≤3，并以 K_{2,2} 见证双向分离 2&lt;3。
- **主要局限**：核心局限有三：(1)对合宽度下界止步于一阶商 I(P,K)/J^2，上界仅按秩折半，导致 h≥3 时上下界存在指数级鸿沟（全序链上发散而非 4，P_n 上为 log log n 对 2 log n），仅证无界性未得紧阶；(2)共对合上界 ≤3 直接沿用全序互异对角相似化，K_{2,2} 反例未提炼为一般 H^1(H(P),S^1) 圈相位定理，仅作见证；(3)未核查付费文献库，先例查重仍存不确定性。
- **后续方向**：目标：判定 char K≠2 时 I(P,K) 中对角 ±1 元素的最坏对合宽度是否由 O(log_2 χ(H(P))) 紧控，特别在 χ(H(P))=2 的非欧拉分次偏序集或一般非 ζ 元素上检验 J^3 二次约束是否导致宽度无界；联系：直接弥合本文一阶覆盖割下界 χ(H(P))≤2^(k-1) 与松高度上界 2⌈log_2 h⌉ 间的指数鸿沟；贡献：若成立则统一全序常数界 4 与一般偏序集，若否证则揭示超越 J^2 的高阶区间障碍。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：在有限偏序集 $P$ 的关联代数 $I(P, K)$（$\mathrm{char}\,K \ne 2$）中，满足 $A^2 = 1$ 的元素称为**对合**；一个元素至少需要多少个对合相乘称为它的**对合宽度**。我们证明：（1）**覆盖割-色数下界**：若对角全为 1 的元素 $U$ 在每条覆盖边 $x \lessdot y$ 上均非零（特别是 Zeta 函数 $\zeta_P$），且可写成 $k$ 个对合之积，则每个对合对角上的 $\pm 1$ 符号向量必然把所有覆盖边切开，从而给出无向 Hasse 图 $H(P)$ 的一个 $2^{k-1}$-正常着色，强迫色数 $\chi(H(P)) \le 2^{k-1}$；（2）**递归折半高度上界**：对高度为 $h \ge 2$ 的偏序集，任何对角为 $\pm 1$ 的元素至多是 $2\lceil \log_2 h \rceil$ 个对合之积（在高度 2 上精确等于 2，与下界严丝合缝）；（3）**显式无界性**：构造区间移位偏序集 $P_n$（其 Hasse 图即 Erdős–Hajnal 移位图 $Sh_2(n)$，色数 $\ge \lceil \log_2 n \rceil$），证明对任意 $m$，$\zeta_{P_{2^{2^m}+1}}$ 不能写成 $m+1$ 个对合之积（例如 $n=17$ 需 $\ge 4$ 个，$n=257$ 需 $\ge 5$ 个），否定了 Słowik 在全序上三角阵中的常数界 4；（4）**双向尖锐分离**：在复关联代数 $I(P, \mathbb{C})$ 中，共对合宽度恒 $\le 3$，因此在 $P_{2^{2^m}+1}$ 上有 $\mathrm{coninvWidth} \le 3 < m+2 \le \mathrm{invWidth}$；反之在 4-冠 $K_{2,2}$ 上严格反转：存在 $u$ 满足 $\mathrm{invWidth}(u) = 2 < 3 = \mathrm{coninvWidth}(u)$。
- **Informal Statement (English)**：In the incidence algebra $I(P, K)$ ($\mathrm{char}\,K \ne 2$) of a finite poset $P$, an element $A$ is an **involution** if $A^2 = 1$, and the **involution width** of an element is the minimum number of involutions multiplying to it. We prove: (1) **Covering-cut chromatic lower bound**: if $U \in I(P, K)$ has diagonal $1$, is nonzero on every covering edge $x \lessdot y$ (in particular $U = \zeta_P$), and factors as a product of $k$ involutions, then the $\pm 1$ diagonal signs of the first $k-1$ factors form a proper $2^{k-1}$-coloring of the undirected Hasse graph $H(P)$, forcing $\chi(H(P)) \le 2^{k-1}$; (2) **Recursive-halving upper bound**: if $P$ has height $h \ge 2$, every element with $\pm 1$ diagonal is a product of at most $2\lceil \log_2 h \rceil$ involutions (sharp with exact width $2$ at height $2$); (3) **Explicit unboundedness**: for the interval shift poset $P_n$ whose Hasse graph is the Erdős–Hajnal shift graph $Sh_2(n)$ (satisfying $n \le 2^{\chi}$), $\zeta_{P_{2^{2^m}+1}}$ cannot be expressed as a product of $m+1$ involutions (refuting Słowik's constant bound $4$ for $T_n(K)$ on general posets); (4) **Bidirectional sharp separation**: over $\mathbb{C}$, coninvolution width is universally $\le 3$, yielding arbitrarily large separation $\mathrm{coninvWidth} \le 3 < m+2 \le \mathrm{invWidth}$ on $P_{2^{2^m}+1}$, whereas on the 4-crown $K_{2,2}$ the inequality strictly reverses: $\mathrm{invWidth}(u_{\mathrm{Crown}}) = 2 < 3 = \mathrm{coninvWidth}(u_{\mathrm{Crown}})$.
- **Lean 代码**：[D005_incidence_algebra_involution_width_chromatic.lean](./D005_incidence_algebra_involution_width_chromatic.lean) — 核心声明：
  - `hasse_colorable_of_isProdInvolutions`
  - `hasse_colorable_of_zeta_isProdInvolutions`
  - `isProdInvolutions_of_rank_bound`
  - `shiftPoset_hasse_coloring_bound`
  - `shiftPoset_zeta_involution_lower_bound`
  - `shiftPoset_zeta_not_isProdInvolutionsLe`
  - `isProdConinvolutoryLe_three_of_unit_circle_diag`
  - `shiftPoset_unbounded_separation`
  - `uCrown_involution_width_eq_two`
  - `uCrown_coninvolutory_width_eq_three`
- **组合来源**：`[DIRECTED_3CHAIN] Order × Combinatorics × LinearAlgebra`（`Order/MobiusInversion/Inversion.lean` × `Combinatorics/Enumerative/IncidenceInvolution.lean` × `LinearAlgebra/Matrix/ConinvolutoryFour.lean`）
- **内核验证**：`Mathlib (v4.37.0-rc2)`，纯 Mathlib 自包含（内联 `IncidenceAlgebra`），0 `sorry`，传递公理仅 `[propext, Classical.choice, Quot.sound]`，含 4 个顶层非退化 `example`（$P_{17}$ 需 $\ge 4$ 对合、$P_{257}$ 需 $\ge 5$ 对合、$K_{2,2}$ 双向分离、高度 2 精确 2-对合分解）。
- **文献查重**：
  - 查询词：`(incidence algebra) AND (product of involutions OR involution width OR products of involutions) AND (Hasse diagram OR chromatic number OR shift graph OR coninvolutory)`
  - OpenAlex 命中数：`0`
  - 最相关先例：
    1. R. Słowik (2013, *Linear Algebra Appl.* 438, *Expressing infinite matrices as products of involutions*) & (2017, *Linear Algebra Appl.*)：证明全序上三角阵群 $T_n(K)$（$\mathrm{char}\,K \ne 2$）中对角为 $\pm 1$ 的每个矩阵至多可写成 **4** 个对合之积（无界维数下仍为常数界 4）。本定理将问题推广至任意有限偏序关联代数 $I(P, K)$，证明全序之所以有常数界是因为其 Hasse 图为路径（色数 $\chi = 2$），而对一般偏序集，$k$ 个对合之积强迫 $\chi(H(P)) \le 2^{k-1}$，从而在移位偏序集 $P_{2^{2^m}+1}$ 上 Zeta 函数需要至少 $m+2$ 个对合，彻底否定常数界向一般偏序集的推广。
