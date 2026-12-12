# D-005.2 · `Tier S` — 关联代数对合宽度的特征 2 覆盖路径染色障碍、零误差精确极值高度函数与二分哈斯图紧高度界

- **自然语言表述（中文）**：在有限偏序集 $P$ 的关联代数 $I(P, R)$（可看作只在满足 $x \le y$ 的位置非零的上三角矩阵代数）中，平方等于单位元的矩阵叫**对合**，把一个元素写成最少多少个对合的乘积就是它的**对合宽度**。在 [D-005.1](./D005_1_incidence_algebra_involution_width_bipartite_dichotomy.md) 给出任意含幺环上的高度上界之后，本工作彻底解决了特征 2 障碍、精确极值高度函数、一般交换环无界性与二分哈斯图紧高度界四大问题：
  1. **特征 2 唯一中间元覆盖路径染色障碍**：在特征 2（即 $1+1=0$）且无零因子的非平凡环 $R$ 上，对角符号全部退化为 $1$，但对合 $A$ 满足 $(A-1)^2=0$；由此可得乘积在覆盖边（相邻关系 $x \lessdot y$）上直接相加，且若两条相连覆盖边 $a \lessdot b \lessdot c$ 之间没有别的中间元，单个对合不能同时在两条边上非零。因此 $k$ 个对合之积会诱导出“唯一中间元覆盖线图” `uniqLineGraph P` 的 $k$-染色；若全局满足唯一中间元性质，结合 Harner–Entringer 子集染色提升即得哈斯图色数 $\chi(H(P)) \le 2^k$。
  2. **显式递归 Zykov 偏序塔**：递归构造有限偏序集族 `ZykovPoset n`，它同时做到高度恰好为 $n+1$、哈斯图色数恰好为 $n+1$，且任意两步覆盖路径 $a \lessdot b \lessdot c$ 都没有第二个中间元。
  3. **两种特征下的零误差精确极值高度函数**：对任意高度 $h \ge 2$，在所有高度 $\le h$ 的有限偏序集中，特征 $\ne 2$ 域上的最大对合宽度精确等于 $1 + \lceil\log_2 h\rceil$，而特征 $2$ 无零因子环上的最大对合宽度精确等于 $\lceil\log_2 h\rceil$，两者均在同一偏序集 `ZykovPoset (h-1)` 上零误差取到——既证明了特征 2 下对合宽度同样无界，又揭示了两种特征在同一偏序集上恰好相差 $1$ 的精确分离。
  4. **全体非平凡交换环的普适无界性**：借助 Krull 极大理想定理商到剩余域 $R/I$ 并分特征 $2$ 与特征 $\ne 2$ 两种情况，证明对任意非平凡交换环 $R$（允许含零因子与幂零元，如 $\mathbb{Z}/4\mathbb{Z}$ 或 $\mathbb{Z}$）和任意 $k$，`ZykovPoset (2^k)` 上的 Zeta 函数 $\zeta_P$ 都需要严格超过 $k$ 个（且至多 $k+2$ 个）对合。
  5. **二分哈斯图上的紧 $\log_2 h + O(1)$ 高度界**：证明细分扩张构造 `SplitBlowSub Q d` 仅使高度线性翻倍（$\le 2h(Q)-1$），将其施加于 `ZykovPoset (2^{k-1})` 后得到哈斯图为二分图（$\chi(H(P))=2$）、高度仅 $\le 2^k+1$、但特征 $\ne 2$ 域上对合宽度被夹在 $\{k+1, k+2\}$ 的显式偏序集，将 D-005.1 中 $\Omega(\log\log h)$ 的高度空隙收紧至距离无约束上界仅差常数 $1$。
- **Informal Statement (English)**：In the incidence algebra $I(P, R)$ of a finite poset $P$ (upper-triangular matrices supported on pairs $x \le y$), an **involution** is an element $A$ with $A^2 = 1$, and the **involution width** of an element is the fewest involutions whose product equals it. Building on D-005.1's halved height upper bounds, we establish five interlocking results:
  1. **Characteristic-2 unique-intermediate covering-path obstruction**: Over any nontrivial ring $R$ of characteristic $2$ without zero divisors, diagonal signs collapse to $1$, but every involution satisfies $(A-1)^2 = 0$. Consequently, covering-edge entries add linearly across a product of $k$ involutions, and no single factor can be nonzero on both edges of a length-2 covering path $a \lessdot b \lessdot c$ whose open interval $(a,c)$ is the singleton $\{b\}$. This induces a proper $k$-coloring of the unique-intermediate covering-path graph `uniqLineGraph P`; whenever every 2-step covering path has a unique intermediate, the Harner–Entringer subset coloring lift yields $\chi(H(P)) \le 2^k$.
  2. **Explicit recursive Zykov poset tower**: We construct `ZykovPoset n`, a finite poset with exact height $n+1$, exact Hasse chromatic number $n+1$, and the global unique-intermediate property for all 2-step covering paths.
  3. **Exact zero-error extremal height functions in both characteristics**: For every height $h \ge 2$, the maximum involution width over finite posets of height $\le h$ is *exactly* $1 + \lceil\log_2 h\rceil$ over any field of characteristic $\ne 2$ and *exactly* $\lceil\log_2 h\rceil$ over any nontrivial characteristic-2 ring without zero divisors—both attained with zero error by the same poset `ZykovPoset (h-1)`, proving unboundedness in characteristic $2$ and an exact uniform gap of $1$.
  4. **Universal unboundedness over all nontrivial commutative rings**: Pushing forward along the quotient $R \to R/I$ by a Krull maximal ideal reduces any nontrivial commutative ring $R$ (even with zero divisors or nilpotents, such as $\mathbb{Z}/4\mathbb{Z}$ or $\mathbb{Z}$) to a field, showing $\zeta_P$ on `ZykovPoset (2^k)` has width in $\{k+1, k+2\}$.
  5. **Tight $\log_2 h + O(1)$ height bound for bipartite Hasse graphs**: Proving that `SplitBlowSub Q d` only doubles height linearly ($\le 2h(Q)-1$) and feeding `Q = ZykovPoset (2^{k-1})` yields, over any field of characteristic $\ne 2$, finite posets with bipartite Hasse graph ($\chi(H(P))=2$), height $\le 2^k + 1$, and involution width in $\{k+1, k+2\}$—closing D-005.1's $\Omega(\log\log h)$ gap to within an additive $1$ of the unconstrained ceiling.
- **Lean 代码**：[D005_2_incidence_algebra_involution_width_extremal_char2/](./D005_2_incidence_algebra_involution_width_extremal_char2/candidate.lean)（含配套复用模块 [HelperD005_1.lean](./D005_2_incidence_algebra_involution_width_extremal_char2/HelperD005_1.lean)）— 核心声明：
  - `IncidenceAlgebra.uniqLineGraph_colorable_of_isProdInvolutions_char_two`
  - `IncidenceAlgebra.hasse_colorable_two_pow_of_uniqLineGraph_colorable`
  - `IncidenceAlgebra.ZykovPoset.strictRank_strictMono`
  - `IncidenceAlgebra.ZykovPoset.hasUniqueTwoPathIntermediate`
  - `IncidenceAlgebra.ZykovPoset.hasse_chromatic_exact`
  - `IncidenceAlgebra.extremal_involution_width_of_height_char_ne_two`
  - `IncidenceAlgebra.extremal_involution_width_of_height_char_two`
  - `IncidenceAlgebra.involution_width_unbounded_char_two`
  - `IncidenceAlgebra.involution_width_unbounded_commRing`
  - `IncidenceAlgebra.SplitBlowSub.strictRank_strictMono`
  - `IncidenceAlgebra.bipartite_hasse_tight_height_involution_width`
- **组合来源**：`[D-005.1 定向强化升级版] Order × Combinatorics × LinearAlgebra × CommutativeAlgebra`（在 [D-005.1](./D005_1_incidence_algebra_involution_width_bipartite_dichotomy.md) 基础上引入特征 2 幂零平方覆盖边染色障碍、Harner–Entringer 子集染色提升、显式递归 `ZykovPoset n` 偏序塔、Krull 极大理想剩余域归约与 `SplitBlowSub` 线性高度控制）
- **内核验证**：`Mathlib (v4.37.0-rc2)`，纯 Mathlib 增量构建（主源码 1354 行 + `HelperD005_1.lean` 2106 行），0 `sorry`，16 个核心声明全部通过传递公理审计，仅依赖 `[propext, Classical.choice, Quot.sound]`，含 4 个顶层非退化 `example`。
- **文献查重**：
  - 查询词：`(incidence algebra OR poset incidence algebra) AND (product of involutions OR involution width OR involution factorization) AND (characteristic 2 OR extremal height OR Zykov poset OR unique intermediate OR bipartite Hasse)`
  - OpenAlex 命中数：`0`（`HIGH_NOVELTY_SIGNAL`）
  - 最相关先例：
    1. R. Słowik (2013, *Linear Algebra Appl.* 438; 2017, *Linear Algebra Appl.* 532)：全序上三角阵 $UT(n,K)$/$UT(\infty,K)$ 上特征 $\ne 2$ 至多 4 个对合、特征 2 至多 5 个对合；本工作转向一般有限偏序集关联代数，反直觉地证明高度 $h$ 的极值对合宽度在特征 2 反而严格比特征 $\ne 2$ 小 1（$\lceil\log_2 h\rceil$ vs $1+\lceil\log_2 h\rceil$）且零误差达紧。
    2. C. C. Harner & R. C. Entringer (1972, *J. Combin. Theory Ser. B* 13, 219–225)：有向图 $n$-弧染色导出顶点色数 $\le 2^n$；本工作定理 1b 借用该子集提升引理，而核心代数-组合桥梁定理 1a（特征 2 下由 $(A-1)^2=0$ 与唯一中间元消去导出 `uniqLineGraph P` 的 $k$-染色）为全新原创论证。
    3. J. Nešetřil & V. Rödl (1978) / S. Felsner, P. Micek & W. T. Trotter (2013, arXiv:1308.2471)：高围长高色数偏序集存在性；本工作构造显式递归 `ZykovPoset n` 作为同时满足高度 $n+1$、色数 $n+1$ 与全局唯一 2-路中间元条件的无概率极值见证。
- **综合评分**：`9.0 / 10`（精确加权 `9.045`：原创增量 `9.1` × 35% · 数学深度 `8.9` × 30% · 简洁普适 `9.2` × 20% · 尖锐复用 `9.0` × 15%；相对上一代基准 `D-005.1` 的 `8.8 / 10` 净涨 `+0.2`）
- **可扩展性**：`Medium (6.5 / 10)` — 两种特征下的精确极值高度函数、任意非平凡交换环无界性以及特征 $\ne 2$ 二分哈斯图紧高度界均已收口，后续仅剩特征 2 二分哈斯图无界性、非交换环或有界序维偏序集等局部专项延伸。
- **审稿评语**：在特征 2 符号机制彻底失效的背景下建立了全新的幂零平方覆盖边染色障碍，与显式递归 Zykov 偏序塔汇合，以零误差同时定出两种特征下的精确极值对合宽度高度函数 $W_K(h)=1+\lceil\log_2 h\rceil$ 与 $W_R(h)=\lceil\log_2 h\rceil$，并将二分哈斯图高度下界从 $\Omega(\log\log h)$ 一步收紧至 $\log_2 h + O(1)$。
