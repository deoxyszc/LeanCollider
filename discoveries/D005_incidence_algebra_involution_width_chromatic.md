# D-005 · `Tier A` — 有限偏序关联代数对合宽度的 Hasse 色数下界、无界性与共对合宽度双向分离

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
  - OpenAlex 命中数：`0`（`HIGH_NOVELTY_SIGNAL`）
  - 最相关先例：
    1. R. Słowik (2013, *Linear Algebra Appl.* 438, *Expressing infinite matrices as products of involutions*) & (2017, *Linear Algebra Appl.*)：证明全序上三角阵群 $T_n(K)$（$\mathrm{char}\,K \ne 2$）中对角为 $\pm 1$ 的每个矩阵至多可写成 **4** 个对合之积（无界维数下仍为常数界 4）。本定理将问题推广至任意有限偏序关联代数 $I(P, K)$，证明全序之所以有常数界是因为其 Hasse 图为路径（色数 $\chi = 2$），而对一般偏序集，$k$ 个对合之积强迫 $\chi(H(P)) \le 2^{k-1}$，从而在移位偏序集 $P_{2^{2^m}+1}$ 上 Zeta 函数需要至少 $m+2$ 个对合，彻底否定常数界向一般偏序集的推广。
- **综合评分**：`8.4 / 10`（精确加权 `8.37`：原创增量 `8.6` · 数学深度 `7.8` · 简洁普适 `8.8` · 尖锐复用 `8.4`）
- **可扩展性**：`High (7.8 / 10)` — 下界 $1 + \lceil \log_2 \chi(H(P))\rceil$ 与上界 $2\lceil \log_2 h(P)\rceil$ 之间留有极具吸引力的研究空隙（例如探索色数有界偏序集上对合宽度是否有界、或能否将上界改进为 $O(\log \chi(H(P)))$）。
- **审稿评语**：在关联代数对合乘积宽度与 Hasse 图色数之间建立了简洁原创的桥梁，借 Erdős–Hajnal 移位图显式否定 Słowik 常数界 4 向一般偏序集的推广，并给出对合宽度与共对合宽度的双向尖锐分离。
