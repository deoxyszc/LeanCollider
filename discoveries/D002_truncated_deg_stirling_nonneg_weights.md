# D-002 — 截断退化斯特林级数何时能给出概率权重

- **内部盲审**：v6 · D-002 · Tier B · 5.5/10 · 可扩展性 6.5/10（Medium）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 5.6 | 5.2 | 5.8 | 5.9 | 5.565 | 6.5 | 5.5 |
| 质疑 | 5.0 | 4.5 | 5.5 | 5.2 | 4.980 | 6.5 | 5.5 |
| 技术 | 5.7 | 5.2 | 5.5 | 5.3 | 5.450 | 6.5 | 5.5 |

<details><summary>学术评语</summary>

- **核心贡献**：完整刻画截断退化指数 k 次幂（r-截断退化第二类 Stirling 数生成函数）系数为非退化概率权重的充要条件：λ≤0 或 λ=1/m（m≥r+2），并给出精确正支集及 λ=1/m 均值像集 (k(r+1),km)。λ&gt;0、λ⁻¹∉ℕ、k≥2 时以 Q_r(-1)=(-1)^r C(β-1,r)≠0 阻断奇点抵消，配 k 次方根光滑性与 Pringsheim 定理证必有负系数。检索 Kim 等(2022)与 Charalambides(1974/1977)未见此分类（付费全文未逐核）。
- **主要局限**：论证整体属经典解析组合工具的标准组合：Q_r(-1)≠0 为支点常数项零阶常规检查，且标准 Darboux/转移定理即可推出大 n 严格交错变号的更强渐近，而当前 Pringsheim 论证仅得非构造存在性，未给首负项上界；合法参数域对应已知截断负二项、Poisson、二项卷积，均值域仅证有限多项式介值情形而遗漏仅需标准极限即可补全的 λ≤0 均值域 (k(r+1),∞)；部分付费文献仅核查摘要，尚留不确定性。
- **后续方向**：目标：刻画 λ&lt;-1 时 r-截断退化卷积在 (k,-1/λ,r) 上的对数凹性/单峰性相变阈值与行多项式 ∑_k S_{2,λ}^{[r]}(n,k)y^k 的实根性边界，并建立首个负系数下标 n_0(λ,r,k) 的有效定量上界及补全 λ≤0 均值域；联系：直接建立在已证合法参数分类、支集端点与 u=-1 处非零常数项 Q_r(-1) 奇点结构之上；贡献：将零阶非负存在性分类推进为定量奇点分析与完整的分布形状及实根理论。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：对任意r≥0与k≥1，完整刻画截断退化指数k次幂系数构成非退化概率权重的实参数λ充要条件（λ≤0或λ=1/m且m≥r+2），给出精确正支集、退化边界及λ=1/m均值像集(k(r+1),km)。关键利用Q_r(-1)=(-1)^r C(β-1,r)≠0阻断kβ∈ℕ时u=-1处奇点抵消（区别于未截断情形），确定收敛半径为1并由Pringsheim定理排除所有非整数正β；已检公开摘要未见任意k的双向分类（付费全文未逐核）。
- **主要局限**：合法参数域对应Charalambides(1974,1977)已知截断负二项、Poisson与二项卷积，充分性、支集及λ=1/m均值域均为初等论证，且均值域遗漏λ≤0情形(k(r+1),∞)。核心防抵消引理属支点常数项非零的零阶裂项检查，经典Darboux/Flajolet-Sedgewick奇点分析可直接推出大n严格交错变号的更强结论；当前反证非构造，未给首负项上界，也未提炼跨生成函数族的通用判据。
- **后续方向**：目标：在全部合法域（λ≤0与λ=1/m,m≥r+2）刻画r-截断退化Stirling行多项式∑_k S_{2,λ}^{[r]}(n,k)y^k的实根性边界与λ&lt;-1时(k,-1/λ,r)对数凹相变阈值，并给出β∉ℕ的首负项有效上界；联系：延续当前合法域支集分类与u=-1奇点主导展开，将存在性判定推进至行多项式实根性（有限验算至r≤3,n≤17无复根）与定量相变；贡献：形成截断退化Stirling分布形状与定量符号障碍的完整刻画。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：完整刻画了退化指数级数删去不高于r次项后取k≥1次幂的系数构成非退化概率权重的实参数λ充要条件（λ≤0或λ=1/m且m≥r+2），并精确给出正系数支集（λ≤0为[k(r+1),∞)，倒数情形为[k(r+1),km]）、退化边界（m=r+1为单项式，1≤m≤r恒零）及倒数情形归一化均值域(k(r+1),km)。利用Q_r(-1)=(-1)^r C(β-1,r)≠0阻断kβ∈N时的奇点抵消并结合Pringsheim定理完成任意k≥1的必要性闭环，量词与边界无误。
- **主要局限**：其一，核心论证属经典解析组合工具的标准组合：Q_r(-1)≠0为支点零阶常规检验，且标准Darboux/奇点转移即可直接推出大n严格交错变号（无穷多负项），强于当前非构造存在性证明。其二，均值域仅证λ=1/m有限支集情形（正多项式介值推论），遗漏了同样可由常规极限得到的λ≤0均值域(k(r+1),∞)。其三，已检公开摘要未见任意k的同题双向分类，但闭源文献全文未逐条核查，先例覆盖仍存不确定性。
- **后续方向**：目标：在全部合法参数域（λ≤0及λ=1/m且m≥r+2）内，完整刻画r-截断退化Stirling行多项式∑_k S_{2,λ}^{(r)}(n,k)y^k的实根性边界（已通过n≤17精确Sturm验算）及λ&lt;-1（0&lt;α&lt;1）时k重卷积在(k,α,r)上的n方向对数凹相变阈值；联系：已证双向分类与支集端点确定了系数非负域及次数界，且n方向在λ=-1处发生对数凹/凸翻转；贡献：将零阶非负合法性推进至高阶分布正则性与相变分类。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：从退化指数级数（带实参数 $\lambda$ 的指数级数变体）删去次数不超过 $r$ 的项，再取 $k \ge 1$ 次幂。所得系数能当作非退化的概率权重（全部非负，且至少两个严格为正），**当且仅当** $\lambda \le 0$，或 $\lambda = 1/m$ 且整数 $m \ge r+2$。$\lambda \le 0$ 时正系数出现在所有 $n \ge k(r+1)$；合法倒数情形的正系数恰在 $k(r+1) \le n \le km$，归一化后的均值正好可取 $(k(r+1), km)$ 内任意实数。$m = r+1$ 只剩一个正系数，$1 \le m \le r$ 时级数全为零。
- **Informal Statement (English)**：Drop all terms of degree at most $r$ from the degenerate exponential series (an exponential series with a real parameter $\lambda$), and raise the remainder to a positive integer power $k$. Its coefficients can serve as nondegenerate probability weights—all nonnegative and at least two positive—**exactly when** $\lambda \le 0$ or $\lambda = 1/m$ for an integer $m \ge r+2$. For $\lambda \le 0$, the positive coefficients occur at all $n \ge k(r+1)$; for the admissible reciprocals they occur exactly at $k(r+1) \le n \le km$, and the possible means after weighting by positive powers of a variable and normalizing fill the open interval $(k(r+1), km)$. For $m = r+1$ only one coefficient is positive, and for $1 \le m \le r$ all coefficients vanish.
- **Lean 代码**：[D002_truncated_deg_stirling_nonneg_weights.lean](./D002_truncated_deg_stirling_nonneg_weights.lean) — 主声明 `Discovery.truncatedDegStirlingSecondSeries_nondeg_nonneg_iff`；核心阻碍 `Discovery.exists_truncatedDegStirlingSecond_neg_of_pos_not_inv_nat`；有限支撑均值范围 `Discovery.truncatedDegStirlingSecond_meanDomain_eq_Ioo`
- **组合来源**：`PaperLib.Combinatorics.Enumerative.TruncatedDegenerateStirling`（系数与解析展开）× `PaperLib.Combinatorics.Analytic.Pringsheim`（正侧解析延拓与非负系数的矛盾）× `PaperLib.Probability.Distributions.PowerSeriesDistribution.MeanParameterization`（均值）× Mathlib 广义二项级数与实幂导数
- **内核验证**：PaperLib / Lean `v4.36.0`，0 `sorry`，传递公理 `[propext, Classical.choice, Quot.sound]`，含非退化顶层 `example`（$r=1, k=2, \lambda=1/3$ 正系数恰在 4、5、6 且均值范围为 $(4,6)$；$\lambda=2$ 时第 5 个斯特林数为 $-30$；$\lambda=1/2$ 与 $\lambda=1$ 分别验证单项和零级数边界）
- **文献查重**：OpenAlex 查重结果：① `(truncated degenerate Stirling) AND (nonnegative OR sign change OR positive coefficients OR probability distribution)` 仅 **5 命中**，最近相关为 *Study on $r$-truncated degenerate Stirling numbers of the second kind* (2022, `doi:10.1515/math-2022-0535`) 及 *Some results on $r$-truncated degenerate Poisson random variables* (2022, `doi:10.1142/s0218348x22401922`)，均未见任意 $k$ 的负系数障碍与上述双向分类；② `(degenerate Stirling) AND (Pringsheim OR power series distribution)` 仅 **1 篇无关日文文献（有效命中 0）**。
