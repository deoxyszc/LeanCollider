# D-005.1 — 关联代数对合宽度的含幺环改进高度上界、瓶颈外积秩障碍与二分哈斯图无界二分律

- **内部盲审**：v6 · D-005 + D-005.1 · Tier A · 7.7/10 · 可扩展性 8.3/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.0 | 7.6 | 7.7 | 7.9 | 7.805 | 8.3 | 7.5 |
| 质疑 | 7.6 | 7.4 | 7.5 | 7.5 | 7.505 | 8.6 | 7.5 |
| 技术 | 7.8 | 7.6 | 7.4 | 7.7 | 7.645 | 8.3 | 7.5 |

<details><summary>学术评语</summary>

- **核心贡献**：在有限偏序集关联代数中系统建立对合宽度理论：（1）char≠2域上建立Hasse色数下界1+⌈log₂χ(H(P))⌉，否定Hou–Li–Zheng(2017)全序常数界4；（2）任意含幺环上以反号折半得高度上界1+⌈log₂h⌉（特征2为⌈log₂h⌉），在ShiftPoset(5)精确匹配3，且配Bollobás/Nešetřil–Rödl（h=χ=r）一般定理对全高度均紧；（3）借瓶颈外积秩引理与SplitBlowSub证二分Hasse图宽度无界；（4）补欧拉宽度2与ℂ共对合分离。
- **主要局限**：主要局限：（1）全部下界强依赖char≠2域（特征2及一般环完全未解，如布尔格在F₂上宽度为1），且仅针对ζ元而非全单位群最大宽度；（2）SplitBlowSub仍需底集高色数抽取单色覆盖边以防瓶颈膨胀，整线内部仅实例化区间序ShiftPoset，故显式紧性止于h≤4、二分反例高度双指数且规模三重指数；（3）尚未给出决定单个偏序集宽度的统一不变量（链与布尔格上高度界任意松）；（4）欧拉宽度2与复共对合界3属经典推论/移植；文献核查仅及摘要，保留不确定性。
- **后续方向**：目标：对任意有限偏序集P在特征2与一般含幺环上判定对合宽度是否有界，并对单个偏序集建立ζ_P与全单位群最大对合宽度的双侧紧结构不变量；联系：在现有反号折半上界与局部瓶颈外积秩引理基础上，摆脱char≠2符号分裂与底集色数抽取，刻画多层区间秩与欧拉抵消的统一障碍；贡献：若实现，将补齐特征2与一般环空白，把现有按高度极值的紧界提升为一般有限偏序集关联代数对合分解的完整结构分类。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：在有限偏序集关联代数中建立对合宽度系统结果：1)任意含幺环上证明高度上界1+⌈log₂h(P)⌉（特征2对角1为⌈log₂h(P)⌉），在char K≠2域上配合Hasse色数下界1+⌈log₂χ(H(P))⌉，由Bollobás与Nešetřil-Rödl存在性定理即定全高度极值紧性；2)提出瓶颈外积秩下界与任意底集超立方分裂构造SplitBlowSub，证明二分Hasse图(χ=2)对合宽度无界且一般定理在高度阶上至多差1；3)补充欧拉偏序集宽度2与复共对合界3的双向分离。
- **主要局限**：1)整线内部仅以区间序ShiftPoset实例化，显式紧性止于h≤4，显式二分反例高度双指数、总规模三重指数，且SplitBlowSub结构上仍依赖底集高色数抽取同色覆盖边；2)尚未给出决定单个偏序集对合宽度的组合不变量（高度上界在链≤4与布尔格2上任意松）；3)全部下界强依赖char K≠2域，特征2与一般含幺环下界完全未解；4)欧拉宽度2与复共对合界3属经典结果直接改写/移植；5)文献查重仅及公开摘要，未覆盖全文，不据此宣称首创。
- **后续方向**：目标：建立决定单个有限偏序集关联代数对合宽度的组合不变量刻画与全群最大对合宽度界，并判定特征2下对合宽度是否无界；联系：现有一般定理已定char K≠2下按高度的极值阶，瓶颈外积秩障碍与超立方分裂构造直接指向脱离底集色数的区间秩刻画路径；贡献：将有限上三角阵对合分解经典理论推进为一般有限偏序集关联代数的完整结构理论，并补齐特征2与一般含幺环上的分类空白。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：整线在有限偏序集关联代数建立对合宽度理论：（1）任意含幺环将高度上界锐化至⌈log₂h⌉+1（特征2为⌈log₂h⌉）；（2）char≠2域建Hasse色数下界1+⌈log₂χ⌉，配Bollobás/Nešetřil–Rödl存在性（h=χ=r）蕴含全高度精确紧性；（3）以瓶颈外积秩界与SplitBlowSub双层构造证二分Hasse图（χ=2）宽度无界（配h=χ=r底集差≤1）；（4）补欧拉/布尔格宽度2及ℂ共对合界3与4-冠分离。检索仅及摘要，未命中不证首创。
- **主要局限**：范围与实例化局限：（1）全部下界与二分反例强依赖char≠2域（±1异号与域秩次可加），特征2及一般含幺环下界全缺（F₂上布尔格宽度1）；（2）整线未构造或引用h=χ=r偏序集，仅以ShiftPoset实例化，内部紧性止于h≤4，二分反例规模三重指数、高度双指数且仅Ω(log log h)；（3）SplitBlowSub仍借底集色数抽同色覆盖边，缺单偏序集结构刻画与全群最大宽度；（4）欧拉宽度2与ℂ共对合界3属直接推论，原述误将Hou–Li–Zheng(2017)归Słowik。
- **后续方向**：目标：判定特征2域及一般含幺环上有限偏序集ζ_P对合宽度是否有界，并建立决定单偏序集宽度与可逆群最大对合宽度的双侧紧结构刻画；联系：承接整线任意环高度上界（特征2为⌈log₂h⌉）与瓶颈外积秩障碍，突破对合对角±1异号及底集色数抽覆盖边的依赖；贡献：补齐特征2与非域环空白，将按高度极值的紧界升级为关联代数对合宽度的完整结构分类理论。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：在有限偏序集 $P$ 的关联代数 $I(P, R)$（可看作沿偏序关系 $x \le y$ 支撑的上三角矩阵代数）中，满足 $A^2 = 1$ 的元素称为**对合**，而把给定元素写成最少多少个对合之积称为它的**对合宽度**。在 D-005 证明“Hasse 图（只连相邻覆盖关系的骨架图）色数 $\chi(H(P))$ 给出下界 $1+\lceil\log_2\chi(H(P))\rceil$”的基础上，我们彻底回答了上界紧性与色数界限两大核心问题：
  1. **任意含幺环上的改进高度上界与特征 2 加强**：对任意含幺环 $R$（无需交换性、域或特征 $\ne 2$），只要偏序集高度（最长链长度）$h(P) \le 2^m$，任何对角平方为 $1$ 的元素都可写成 $m+1$ 个对合之积（将 D-005 的 $2\lceil\log_2 h\rceil$ **主项减半**）；在特征 $2$ 环中对角全 $1$ 元素更只需 $m = \lceil\log_2 h(P)\rceil$ 个对合。当 $2^{m-1} < \chi(H(P))$ 且 $h(P) \le 2^m$ 时，Zeta 函数 $\zeta_P$（在所有 $x \le y$ 处取 $1$ 的元素）的对合宽度精确等于 $m+1$（例如在移位偏序集 `ShiftPoset 5` 上精确等于 $3$）。
  2. **一般瓶颈外积秩障碍**：在特征 $\ne 2$ 的域 $K$ 上，若 $S, T, M \subseteq P$ 两两不交且所有介于 $S$ 与 $T$ 之间的严格中间元都落在瓶颈 $M$ 内，则 $k$ 个在 $S \cup T$ 上对角符号一致的对合之积限制在 $S \times T$ 上必可拆成至多 $k|M|$ 个秩 1 外积之和（取 $M=\emptyset$ 即还原覆盖割引理）；结合 $J-I$ 矩阵（非对角全 $1$、对角全 $0$）的秩下界，可强力阻断低宽分解。
  3. **否证色数上界猜想（二分哈斯图上仍无界）**：通过把高色数移位偏序集的每个顶点复制 $2^d$ 份并对每条覆盖边插入 $2d$ 个细分中点，构造出显式偏序集 `SplitBlowSub Q d`：它的 Hasse 图是二分图（色数 $\chi(H(P))=2$），但对任意特征 $\ne 2$ 的域 $K$ 和任意整数 $k$，当 $d$ 足够大时 $\zeta_P$ 都不能写成 $\le k$ 个对合之积——彻底否定“对合宽度受 Hasse 图色数控制”的猜想（注：原始未细分 Shift 族上是否为 $\Theta(\log\log n)$ 仍保持开放）。
  4. **$\chi(H(P))=2$ 内部的极端二分**：在任意含幺环 $R$ 上，带奇偶符号对角阵 $D_\rho$ 满足 $(D_\rho\zeta_P)^2=1$ 当且仅当每个非平凡区间的奇偶秩交错和**在环 $R$ 中为零**（在特征 0 时即经典的整数意义欧拉偏序集；正特征下该条件严格弱于整数个数相等），从而所有满足该 $R$-欧拉条件的偏序集（特别地所有经典欧拉偏序集）上 $\zeta_P$ 对合宽度都不超过 $2$；特别地，当 $(2 : R) \ne 0$ 且 $n \ge 1$ 时，布尔格 $B_n$ 高度 $n+1$ 无界且 $\chi(H(B_n))=2$，其对合宽度却恒为 $2$，与定理 3 在同一类二分哈斯图偏序集中形成鲜明的两极分化。
- **Informal Statement (English)**：In the incidence algebra $I(P, R)$ of a finite poset $P$ over a unital ring $R$ (the algebra of upper-triangular matrices supported on pairs $x \le y$), an element $A$ with $A^2 = 1$ is an **involution**, and the **involution width** of an element is the minimum number of involutions whose product equals it. Building on D-005's covering-cut lower bound $1 + \lceil\log_2 \chi(H(P))\rceil$ via the chromatic number of the Hasse graph $H(P)$ (the undirected covering graph of $P$), we prove four main results:
  1. **Halved-leading-term height upper bound over arbitrary rings**: For *any* unital ring $R$ (no commutativity, field, or $\mathrm{char}\ne 2$ assumption), if $P$ has height $h(P) \le 2^m$, then every $U \in I(P, R)$ with $U(x,x)^2 = 1$ factors into $m + 1 = 1 + \lceil\log_2 h(P)\rceil$ involutions (halving the leading term of D-005's $2m$ bound); in characteristic $2$ with diagonal $1$ and $m \ge 1$, $m = \lceil\log_2 h(P)\rceil$ involutions suffice. Whenever $2^{m-1} < \chi(H(P))$ and $h(P) \le 2^m$, the zeta function $\zeta_P$ over any field of characteristic $\ne 2$ has exact involution width $m + 1$ (in particular, exact width $3$ on `ShiftPoset 5`).
  2. **General bottleneck outer-product rank bound**: Over any field $K$ ($\mathrm{char}\,K \ne 2$), if $S, T, M \subseteq P$ are pairwise disjoint and every strict intermediate between $S$ and $T$ lies in $M$, then any product of $k$ involutions with constant diagonal signs on $S \cup T$ restricts on $S \times T$ to a sum of at most $k|M|$ rank-1 outer products (recovering the covering-cut lemma at $M = \emptyset$). Paired with the elementary $J - I$ rank lemma ($|T_0| \le 1 + |\iota|$), this yields a general algebraic-combinatorial width obstruction.
  3. **Refutation of the chromatic upper bound conjecture**: Via an explicit split-blowup subdivision poset `SplitBlowSub Q d`, for every field $K$ ($\mathrm{char}\,K \ne 2$) and every $k \in \mathbb{N}$, there exists a finite poset $P$ with **bipartite** Hasse graph ($\chi(H(P)) = 2$) such that $\zeta_P \in I(P, K)$ cannot be expressed as a product of $k$ or fewer involutions.
  4. **Extreme dichotomy inside $\chi(H(P)) = 2$**: Over any unital ring $R$, $(D_\rho\zeta_P)^2 = 1$ holds if and only if the alternating rank sum over every nontrivial interval vanishes **in $R$** (equivalent to classical integer Eulerianness in characteristic $0$, and strictly weaker in positive characteristic), giving involution width $\le 2$ on every such poset (in particular every classical Eulerian poset). When $(2 : R) \ne 0$ and $n \ge 1$, the Boolean lattices $B_n$ have unbounded height $n + 1$ and $\chi(H(B_n)) = 2$ yet exact constant involution width $2$, contrasting sharply with the unbounded width of `SplitBlowSub Q d` within the same class $\chi(H(P)) = 2$.
- **Lean 代码**：[D005_1_incidence_algebra_involution_width_bipartite_dichotomy.lean](./D005_1_incidence_algebra_involution_width_bipartite_dichotomy.lean) — 核心声明：
  - `IncidenceAlgebra.isProdInvolutions_of_fin_pow_two_rank`
  - `IncidenceAlgebra.isProdInvolutions_of_fin_pow_two_rank_char_two`
  - `IncidenceAlgebra.exact_involution_width_of_chromatic_height_match`
  - `IncidenceAlgebra.shiftPoset_five_exact_involution_width`
  - `IncidenceAlgebra.bottleneck_outer_product_decomposition`
  - `IncidenceAlgebra.card_le_one_add_of_offDiag_outer_product`
  - `IncidenceAlgebra.hasse_colorable_of_zeta_isProdInvolutions`
  - `IncidenceAlgebra.SplitBlowSub.hasse_colorable_two`
  - `IncidenceAlgebra.SplitBlowSub.hasse_not_colorable_one`
  - `IncidenceAlgebra.splitBlowSub_zeta_not_isProdInvolutions`
  - `IncidenceAlgebra.bipartite_hasse_involution_width_unbounded`
  - `IncidenceAlgebra.eulerian_involution_iff_zeta_inv`
  - `IncidenceAlgebra.eulerian_involution_iff_interval_sum`
  - `IncidenceAlgebra.isProdInvolutions_two_of_eulerian`
  - `IncidenceAlgebra.booleanLattice_eulerian_exact_width_two`
- **组合来源**：`[D-005 定向强化升级版] Order × Combinatorics × LinearAlgebra`（在 [D-005](./D005_incidence_algebra_involution_width_chromatic.md) 基础上融合任意含幺环折半消元、一般瓶颈外积秩障碍、拆分-扩张细分偏序集 `SplitBlowSub Q d` 与欧拉偏序集刻画）
- **内核验证**：`Mathlib (v4.37.0-rc2)`，纯 Mathlib 自包含（2106 行），0 `sorry`，传递公理仅 `[propext, Classical.choice, Quot.sound]`，含 3 个顶层非退化 `example`（`ShiftPoset 5` over `ℚ` 精确宽度 3、$k=4$ over `ℚ` 二分哈斯图反例、布尔格 `B_5` over `ℤ` 高度 6 且精确宽度 2）。
- **文献查重**：
  - 查询词：`(incidence algebra OR poset incidence algebra) AND (product of involutions OR involution width OR involution factorization) AND (Hasse graph OR Eulerian poset OR chromatic number)`
  - OpenAlex 命中数：`0`
  - 最相关先例：
    1. R. Słowik (2013, *Linear Algebra Appl.* 438; 2017, *Linear Algebra Appl.* 532)：全序上三角阵对合分解常数界 4/5 与含幺环首超对角界 2。
    2. R. Ehrenborg & M. Readdy (2014, arXiv:1201.3377)：欧拉偏序集莫比乌斯反演经典刻画 $\mu(x,y)=(-1)^{\rho(y)-\rho(x)}$。
