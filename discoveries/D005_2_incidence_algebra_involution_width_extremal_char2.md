# D-005.2 — 关联代数对合宽度的特征 2 覆盖路径染色障碍、零误差精确极值高度函数与二分哈斯图紧高度界

- **内部盲审**：v6 · D-005 + D-005.1 + D-005.2 · Tier A · 7.8/10 · 可扩展性 8.5/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.3 | 8.0 | 8.0 | 8.1 | 8.120 | 8.6 | 7.5 |
| 质疑 | 7.6 | 7.4 | 7.3 | 7.5 | 7.465 | 8.0 | 7.5 |
| 技术 | 8.0 | 7.8 | 7.5 | 8.0 | 7.840 | 8.5 | 7.5 |

<details><summary>学术评语</summary>

- **核心贡献**：整线将上三角阵对合分解推广至有限偏序集关联代数I(P,R)，推翻全序常数界4：对任意含幺环与特征2环证得折半高度上界⌈log₂h⌉+1与⌈log₂h⌉；非特征2用覆盖割色数、特征2用(A-1)²=0唯一中间元线图染色加Harner-Entringer引理，配合Zykov见证得出两种特征零误差极值高度公式（特征2反小1，与全序方向相反），经极大理想商推至任意非平凡交换环；以SplitBlowSub与瓶颈外积秩证二分Hasse图宽度无界；另含欧拉宽度2与复共对合双向分离。
- **主要局限**：主要局限：（1）仅确定固定高度极值，尚未刻画单个给定偏序集P的精确宽度；（2）特征2线图障碍依赖唯一中间元与无零因子（二步菱形可相消，𝔽₂[ε]/(ε²)存非1对角对合），二分Hasse图无界性亦仅限char≠2域且留+1高度间隙，非交换环仍开放；（3）对ℤ/2^nℤ(n≥2)由mod 4符号切分本可零间隙得k+2，原文极大理想约化留1步间隙；（4）欧拉宽度2、共对合界3、Trotter-Wang存在性及Harner-Entringer提升属经典工具整合，文献仅核公开摘要。
- **后续方向**：目标：刻画任意有限偏序集P（及无环结构矩阵代数）上I(P,K)对合宽度的紧双向组合-代数不变量，并攻克特征2下二分Hasse图无界性、2=0非整环与非交换环情形；联系：直接衔接已证的覆盖割/平方零线图下界、瓶颈外积秩障碍、秩折半上界与欧拉抵消机制，弥合色数与高度在个体偏序集上的任意大间隙；贡献：将现有按高度极值结果升格为覆盖一般偏序集与结构矩阵代数的完整分类理论，统一全序常数界、欧拉宽度2与二分高宽度现象。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线将全序上三角阵对合分解推广至一般有限偏序集关联代数I(P,R)，核心贡献为：（1）借SplitBlowSub吹胀与瓶颈外积秩（J-I满秩对抗2kd秩界）在特征≠2域证明二分Hasse图偏序集对合宽度仍无界；（2）由特征2下(A-1)^2=0唯一中间元线图染色与折半紧上界，配合Zykov见证零误差刻画极值高度宽度并揭示与全序方向相反的特征反转（⌈log_2 h⌉对1+⌈log_2 h⌉）；（3）覆盖边色数下界、交换环无界性、欧拉宽度2与复共对合双向分离。
- **主要局限**：最强局限：（1）欧拉宽度2、复共对合界3、Trotter-Wang存在性、Harner-Entringer提升与极大理想约化属经典工具整合；（2）特征2线图障碍在含二步菱形偏序集及2=0非整环（如𝔽₂[ε]/(ε²)）下均失效，且商极大理想法在ℤ/2^nℤ(n≥2)上丢失mod 4符号切分而留下多余1步间隙；（3）二分Hasse无界反例仅限特征≠2域且高度界差1，特征2二分情形与个体偏序集统一不变量仍未决；（4）文献仅核摘要，付费全文未读。
- **后续方向**：目标：判定特征2下二分Hasse图有限偏序集的对合宽度是否无界，并刻画控制一般有限偏序集I(P,K)对合宽度（至多差常数）的偏序结构不变量（兼及2=0非整环与非交换环）；联系：基于已证的瓶颈外积秩框架与特征2平方零线图障碍，突破对2^{-1}、无菱形及整环的依赖；贡献：若完成，将补齐特征2二分与非整环盲区，把按高度极值结果升华为关联代数对合宽度的完整结构分类。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：将对合宽度从全序上三角阵(Słowik 2013、Hou等2017)推进至有限偏序集关联代数I(P,R)：(1)折半取负在任意含幺环给高界⌈log2 h⌉+1，特征2且对角为1时降为⌈log2 h⌉；(2)特征≠2证χ(H(P))≤2^(k-1)，特征2整环借(A-1)^2=0与唯一中间元线图染色及Harner-Entringer提升在Zykov见证上达零误差极值高度⌈log2 h⌉，揭示与全序相反的特征反转；(3)以SplitBlowSub配瓶颈外积秩证明特征≠2二分哈斯图宽度无界。
- **主要局限**：核心边界缺口有四：(1)特征2线图障碍仅锁定固定高度极值函数，对含二步菱形的个体偏序集及非整环(如F2[ε]/(ε^2)存在非1对角对合与平方零相消)均失效；(2)SplitBlowSub配瓶颈外积秩实质依赖1/2与±1符号切分，细分翻倍高度致特征≠2留有+1高度间隙，且特征2二分哈斯图无界性未决；(3)交换环经极大理想约化在Z/2^nZ(n≥2)上人为留出1步间隙(直接用mod 4符号切分实可零间隙)，非交换环未覆盖；(4)现有参数未刻画个体偏序集宽度。付费全文未核查。
- **后续方向**：目标：刻画单个有限偏序集P在任意特征域K上I(P,K)的对合宽度(至少到常数误差)，并判定特征2下二分哈斯图偏序集的对合宽度是否无界且去掉唯一中间元限制；联系：直接衔接已证的折半高界、特征2线图约化与SplitBlowSub瓶颈外积秩框架，补齐高界与色数界之间缺失的个体不变量；贡献：完成后将把按高度取极值的结论推进为单个偏序集与结构矩阵代数的统一宽度刻画，彻底厘清特征2与非特征2的机制分界。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：在有限偏序集 $P$ 的关联代数 $I(P, R)$（可看作只在满足 $x \le y$ 的位置非零的上三角矩阵代数）中，平方等于单位元的矩阵叫**对合**，把一个元素写成最少多少个对合的乘积就是它的**对合宽度**。在 [D-005.1](./D005_1_incidence_algebra_involution_width_bipartite_dichotomy.md) 给出任意含幺环上的高度上界之后，本工作彻底解决了特征 2 障碍、精确极值高度函数、一般交换环无界性与二分哈斯图紧高度界四大问题：
  1. **特征 2 唯一中间元覆盖路径染色障碍**：在特征 2（即 $1+1=0$）且无零因子的非平凡环 $R$ 上，对角符号全部退化为 $1$，但对合 $A = I + N$ 满足 $N^2 = 0$；由此可得乘积在覆盖边（相邻关系 $x \lessdot y$）上直接相加，且若两条相连覆盖边 $a \lessdot b \lessdot c$ 之间没有别的中间元，单个对合不能同时在两条边上非零。因此**只要目标矩阵 $U$ 在每条覆盖边上均非零（对 $\zeta_P$ 自动成立）**，其 $k$ 个对合的分解即诱导出“唯一中间元覆盖线图” `uniqLineGraph P` 的 $k$-染色；若全局满足唯一中间元性质，结合 Harner–Entringer (1972) 子集染色提升即得哈斯图色数 $\chi(H(P)) \le 2^k$。
  2. **显式递归 Zykov 偏序塔**：递归构造自包含显式有限偏序集族 `ZykovPoset n`，同时满足高度恰好为 $n+1$、哈斯图色数恰好为 $n+1$，且任意两步覆盖路径 $a \lessdot b \lessdot c$ 都没有第二个中间元（注：此类偏序的存在性可由 Trotter–Wang 2013 定理 2.7 推出，此处 `ZykovPoset` 作为零概率自包含显式 Lean 见证）。
  3. **两种特征下的零误差精确极值高度函数**：对任意高度 $h \ge 2$，在所有高度 $\le h$ 的有限偏序集中：特征 $\ne 2$ 域上**对角元平方均为 $1$ 的元素**最大对合宽度精确等于 $1 + \lceil\log_2 h\rceil$，而特征 $2$ 非平凡无零因子环上**对角元全为 $1$ 的元素**最大对合宽度精确等于 $\lceil\log_2 h\rceil$，两者均在同一偏序集 `ZykovPoset (h-1)` 的 $\zeta_P$ 上零误差取到——既证明了特征 2 下对合宽度同样无界，又揭示了两种特征在同一偏序集上恰好相差 $1$ 的精确分离。
  4. **全体非平凡交换环的普适无界性**：借助 Krull 极大理想定理商到剩余域 $R/I$ 并分特征 $2$ 与特征 $\ne 2$ 两种情况，证明对任意非平凡交换环 $R$（允许含零因子与幂零元，如 $\mathbb{Z}/4\mathbb{Z}$ 或 $\mathbb{Z}$）和任意 $k$，`ZykovPoset (2^k)` 上的 Zeta 函数 $\zeta_P$ 都需要严格超过 $k$ 个（且至多 $k+2$ 个）对合。
  5. **二分哈斯图上的紧 $\log_2 h + O(1)$ 高度界**：证明细分扩张构造 `SplitBlowSub Q d` 仅使高度线性翻倍（$\le 2h(Q)-1$），将其施加于 `ZykovPoset (2^{k-1})` 后得到哈斯图为二分图（$\chi(H(P))=2$）、高度仅 $\le 2^k+1$、但特征 $\ne 2$ 域上对合宽度被夹在 $\{k+1, k+2\}$ 的显式偏序集，将 D-005.1 中 $\Omega(\log\log h)$ 的高度空隙收紧至距离无约束上界仅差常数 $1$。
- **Informal Statement (English)**：In the incidence algebra $I(P, R)$ of a finite poset $P$ (upper-triangular matrices supported on pairs $x \le y$), an **involution** is an element $A$ with $A^2 = 1$, and the **involution width** of an element is the fewest involutions whose product equals it. Building on D-005.1's halved height upper bounds, we establish five interlocking results:
  1. **Characteristic-2 unique-intermediate covering-path obstruction**: Over any nontrivial ring $R$ of characteristic $2$ without zero divisors, diagonal signs collapse to $1$, but every involution $A = I + N$ satisfies $N^2 = 0$. Consequently, covering-edge entries add linearly across a product of $k$ involutions, and no single factor can be nonzero on both edges of a length-2 covering path $a \lessdot b \lessdot c$ whose open interval $(a,c)$ is the singleton $\{b\}$. Whenever the target matrix $U$ is **nonzero on every covering edge** (automatic for $\zeta_P$), any $k$-involution factorization induces a proper $k$-coloring of `uniqLineGraph P`; if every 2-step covering path has a unique intermediate, the Harner–Entringer subset coloring lift yields $\chi(H(P)) \le 2^k$.
  2. **Explicit recursive Zykov poset tower**: We construct `ZykovPoset n`, an explicit self-contained finite poset with exact height $n+1$, exact Hasse chromatic number $n+1$, and the global unique-intermediate property (existence of such posets follows from Trotter–Wang 2013, Theorem 2.7; `ZykovPoset` supplies a self-contained constructive Lean witness).
  3. **Exact zero-error extremal height functions in both characteristics**: For every height $h \ge 2$, over finite posets of height $\le h$, the worst-case involution width is *exactly* $1 + \lceil\log_2 h\rceil$ for elements with $U(x,x)^2 = 1$ over any field of characteristic $\ne 2$, and *exactly* $\lceil\log_2 h\rceil$ for elements with diagonal $1$ over any nontrivial characteristic-2 ring without zero divisors—both attained with zero error by $\zeta_P$ on the same poset `ZykovPoset (h-1)`, giving an exact uniform gap of $1$.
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
  - OpenAlex 命中数：`0`
  - 最相关先例：
    1. R. Słowik (2013, *Linear Algebra Appl.* 438) & X. Hou, Y. Li, M. Zheng (2017, *Linear Algebra Appl.* 532, [doi:10.1016/j.laa.2017.07.001](https://doi.org/10.1016/j.laa.2017.07.001); 勘误 [doi:10.1016/j.laa.2019.11.013](https://doi.org/10.1016/j.laa.2019.11.013))：全序上三角阵对合分解常数界 4/5；本工作转向一般有限偏序集关联代数，证明高度 $h$ 的极值对合宽度在特征 2 反而严格比特征 $\ne 2$ 小 1（$\lceil\log_2 h\rceil$ vs $1+\lceil\log_2 h\rceil$）且零误差达紧。
    2. C. C. Harner & R. C. Entringer (1972, *J. Combin. Theory Ser. B* 13, 219–225)：有向图 $n$-弧染色导出顶点色数 $\le 2^n$；本工作定理 1b 借用该子集提升引理，另有代数-组合桥梁定理 1a（特征 2 下由 $(A-1)^2=0$ 与唯一中间元消去导出 `uniqLineGraph P` 的 $k$-染色）。
    3. W. T. Trotter & R. Wang (2013, [arXiv:1308.2471](https://arxiv.org/abs/1308.2471))：Theorem 2.7 已证明对任意 $g, r$ 存在高度恰为 $r$、覆盖图色数恰为 $r$ 且围长 $\ge g$ 的偏序集（取 $r=h, g>h+1$ 即可推出全部三项见证性质的存在性）；本工作中的 `ZykovPoset n` 仅作为自包含显式递归 Lean 见证。本文还讨论特征 2 平方零覆盖路径染色障碍、两种特征下的零误差精确极值高度公式及二分哈斯图紧高度界。
