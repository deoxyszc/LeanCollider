# Symbolic Cross-Domain Discoveries

记录通过跨领域 Lean 4 依赖组合与中间项消元自动发现、经 Lean 4 内核严格验证（0 `sorry`、仅依赖标准公理 + 非退化 `example`）并通过 `referee` 严格审稿的正式定理。

> **归档与分级说明**：
> - **`Tier S`（研究论文 / 突破级）**：足以支撑独立发表同行评审数学研究论文，或对重要开放猜想取得实质性突破的原创主定理。
> - **`Tier A`（硕士论文主结果级）**：达到数学硕士毕业论文主定理 / 完整刻画级别（非单步小推广、文献未直接涵盖、有实质深度或完整分类/紧界）。
> - **`Tier B`（积木/命题级）**：非退化、有新意、已过 Lean 内核验证的高质量小命题（Proposition / 库引理），留作后续组合的垫脚石或深挖种子。
> - 退化或浅层常识直接由 `referee` 拒绝，不入库。下方 `DEMO-001` 仅作格式示例；后续正式过审定理请从 **`D-001`** 起顺序追加（在总览表加 1 行 + 在详情区加 1 张卡片）。

## 总览

| 编号 | 评级 | 标题 | Lean 源码 |
| :--- | :---: | :--- | :--- |
| [DEMO-001](#demo-001) | `DEMO` | 奇素数次实方根的纯代数存在性（格式示例） | [001_kummer_real_root.lean](./discoveries/001_kummer_real_root.lean) |
| [D-001](#d-001) | `Tier B` | 伪森林 Davis 复形顶点删除塌缩的独立集奇偶充要判据 | [D001_davis_complex_deletion_collapse.lean](./discoveries/D001_davis_complex_deletion_collapse.lean) |
| [D-002](#d-002) | `Tier B` | 截断退化斯特林级数何时能给出概率权重 | [D002_truncated_deg_stirling_nonneg_weights.lean](./discoveries/D002_truncated_deg_stirling_nonneg_weights.lean) |
| [D-003](#d-003) | `Tier B` | 麦考利结式的多项式消元与分次块变换 | [D003_macaulay_resultant_graded_parabolic_action.lean](./discoveries/D003_macaulay_resultant_graded_parabolic_action.lean) |

---

## 详情

### <a id="demo-001"></a>DEMO-001 · `DEMO`（格式示例）
- **自然语言表述（中文）**：对任意奇素数 $p \ge 3$ 和任意实数 $a \in \mathbb{R}$，总存在实数 $b$ 满足 $b^p = a$（完全不依赖微积分介值定理，仅靠多项式不可约性与次数界推出）。
- **Informal Statement (English)**：For every odd prime $p \ge 3$ and every real number $a \in \mathbb{R}$, there exists $b \in \mathbb{R}$ such that $b^p = a$ (proved algebraically without the Intermediate Value Theorem).
- **Lean 代码**：[001_kummer_real_root.lean](./discoveries/001_kummer_real_root.lean) — `exists_odd_prime_root_real`
- **组合来源**：`Mathlib.FieldTheory.KummerPolynomial` (`irreducible_X_pow_sub_C_of_prime`) × `Mathlib.Analysis.Complex.Polynomial.Basic` (`Irreducible.natDegree_le_two`)；消去中间项 `Irreducible`
- **内核验证**：Lean `v4.37.0-rc2`，0 `sorry`，公理 `[propext, Classical.choice, Quot.sound]`
- **文献查重**：不适用（已知经典常识，仅作 1.0 格式示例）
- **审稿评语**：仅作 1.0 范式验证与排版格式示例；结论本身为已知常识，趣味仅在于纯代数绕开介值定理。

---

### <a id="d-001"></a>D-001 · `Tier B` — 伪森林 Davis 复形顶点删除塌缩的独立集奇偶充要判据
- **自然语言表述（中文）**：给定一张有限图，每个连通块最多有一个环（伪森林）。用它的补图构造右角 Coxeter 群的 Davis 复形。删去任意一个对应群元素的顶点及所有含它的单形后，原复形能一步步塌缩到剩下的部分，**当且仅当原图里偶数大小和奇数大小的独立集一样多**（空集也算）。
- **Informal Statement (English)**：Take a finite graph in which each connected component has at most one cycle (a pseudoforest). In the Davis complex built from its complement, pick any vertex corresponding to a group element. The complex collapses onto what remains after deleting that vertex and all simplices containing it **if and only if** the original graph has equally many even- and odd-sized independent sets (counting the empty set).
- **Lean 代码**：[D001_davis_complex_deletion_collapse.lean](./discoveries/D001_davis_complex_deletion_collapse.lean) — `Discovery.davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero`
- **组合来源**：伪森林的独立多项式与叶子归约（组合学）× 锥的相对塌缩与重心细分（单形拓扑）× 右角 Coxeter 群 Davis 复形的顶点链环（几何群论）
- **内核验证**：PaperLib / Lean `v4.36.0`，0 `sorry`，公理 `[propext, Classical.choice, Quot.sound]`；核验 `verify-result-118e641bb9`（含带环肯定例、三角形否定例、5 顶点 6 边蝴蝶结图尖锐性反例）
- **文献查重**：OpenAlex 共现查重 **0 命中**（`HIGH_NOVELTY_SIGNAL`；查询组：`pseudoforest / independence polynomial -1` × `simplicial collapse / barycentric subdivision` × `Davis complex / right-angled Coxeter group`）
- **审稿评语**：具备原库之外的实质新数学增量——将已知森林独立复形可折叠性推广到带环伪森林（新证 2-正则图上 $I(G;-1)\neq 0$），跨 3 域消元得到极简充要刻画，并用 5 顶点 6 边蝴蝶结图给出差 1 条边即失效的尖锐边界；作为高质量命题/积木定为 `Tier B`（尚未推广至更一般多环图的完整分类，距 `Tier A` 仍差一步）。

---

### <a id="d-002"></a>D-002 · `Tier B` — 截断退化斯特林级数何时能给出概率权重
- **自然语言表述（中文）**：从退化指数级数（带实参数 $\lambda$ 的指数级数变体）删去次数不超过 $r$ 的项，再取 $k \ge 1$ 次幂。所得系数能当作非退化的概率权重（全部非负，且至少两个严格为正），**当且仅当** $\lambda \le 0$，或 $\lambda = 1/m$ 且整数 $m \ge r+2$。$\lambda \le 0$ 时正系数出现在所有 $n \ge k(r+1)$；合法倒数情形的正系数恰在 $k(r+1) \le n \le km$，归一化后的均值正好可取 $(k(r+1), km)$ 内任意实数。$m = r+1$ 只剩一个正系数，$1 \le m \le r$ 时级数全为零。
- **Informal Statement (English)**：Drop all terms of degree at most $r$ from the degenerate exponential series (an exponential series with a real parameter $\lambda$), and raise the remainder to a positive integer power $k$. Its coefficients can serve as nondegenerate probability weights—all nonnegative and at least two positive—**exactly when** $\lambda \le 0$ or $\lambda = 1/m$ for an integer $m \ge r+2$. For $\lambda \le 0$, the positive coefficients occur at all $n \ge k(r+1)$; for the admissible reciprocals they occur exactly at $k(r+1) \le n \le km$, and the possible means after weighting by positive powers of a variable and normalizing fill the open interval $(k(r+1), km)$. For $m = r+1$ only one coefficient is positive, and for $1 \le m \le r$ all coefficients vanish.
- **Lean 代码**：[D002_truncated_deg_stirling_nonneg_weights.lean](./discoveries/D002_truncated_deg_stirling_nonneg_weights.lean) — 主声明 `Discovery.truncatedDegStirlingSecondSeries_nondeg_nonneg_iff`；核心阻碍 `Discovery.exists_truncatedDegStirlingSecond_neg_of_pos_not_inv_nat`；有限支撑均值范围 `Discovery.truncatedDegStirlingSecond_meanDomain_eq_Ioo`
- **组合来源**：`PaperLib.Combinatorics.Enumerative.TruncatedDegenerateStirling`（系数与解析展开）× `PaperLib.Combinatorics.Analytic.Pringsheim`（正侧解析延拓与非负系数的矛盾）× `PaperLib.Probability.Distributions.PowerSeriesDistribution.MeanParameterization`（均值）× Mathlib 广义二项级数与实幂导数
- **内核验证**：PaperLib / Lean `v4.36.0`，0 `sorry`，含非退化顶层 `example`（$r=1, k=2, \lambda=1/3$ 正系数恰在 4、5、6 且均值范围为 $(4,6)$；$\lambda=2$ 时第 5 个斯特林数为 $-30$；$\lambda=1/2$ 与 $\lambda=1$ 分别验证单项和零级数边界）
- **文献查重**：精准 OpenAlex 查重结果极稀疏（`SPARSE_INTERSECTION`）：① `(truncated degenerate Stirling) AND (nonnegative OR sign change OR positive coefficients OR probability distribution)` 仅 **5 命中**，最近相关为 *Study on $r$-truncated degenerate Stirling numbers of the second kind* (2022, `doi:10.1515/math-2022-0535`) 及 *Some results on $r$-truncated degenerate Poisson random variables* (2022, `doi:10.1142/s0218348x22401922`)，均未见任意 $k$ 的负系数障碍与上述双向分类；② `(degenerate Stirling) AND (Pringsheim OR power series distribution)` 仅 **1 篇无关日文文献（有效命中 0）**。
- **审稿评语**：`Tier B`；任意截断、任意正整数次幂下的非整数倒数情形，都需要证明取幂不消除负侧奇点，才能用 Vivanti–Pringsheim 定理推出负系数；这补上原库的展开与低阶系数为零结论所没有的必要性，给出有真实边界的分类，实质增量不依赖附带均值公式。

---

### <a id="d-003"></a>D-003 · `Tier B` — 麦考利结式的多项式消元与分次块变换
- **自然语言表述（中文）**：把一个低次齐次方程乘上次数恰好补齐的齐次多项式，再加到一个高次方程上，不会改变麦考利结式；这允许添加非常数乘子。更一般地，把两组次数各自相同的齐次方程按一个分次上三角块矩阵做变换，结式会乘上由两个对角块行列式及方程次数决定的明确因子，因此即使系数环上对角块奇异，公式仍成立。
- **Informal Statement (English)**：Adding a homogeneous polynomial multiple of the appropriate degree of a lower-degree form to a higher-degree form leaves the Macaulay resultant unchanged, including when the multiplier is nonconstant. More generally, applying a graded block upper-triangular transformation to two groups of forms, each group having a common degree, scales the resultant by an explicit factor determined by the determinants of the diagonal blocks and the degrees; the formula remains valid even when either diagonal block is singular.
- **Lean 代码**：[D003_macaulay_resultant_graded_parabolic_action.lean](./discoveries/D003_macaulay_resultant_graded_parabolic_action.lean) — `Discovery.multivariateResultant_rowAdd_poly`、`Discovery.multivariateResultant_parabolicBlockAction`
- **组合来源**：`PaperLib.RingTheory.MvPolynomial.MacaulayResultant.LinearInvariance`（同次方程常数倍行加法及同次块变换）× `PaperLib.RepresentationTheory.PSHAlgebra.GLParabolic`（上三角分块矩阵的对角块可逆性）；GL 单位因子与 `Fin.succ` 特例为派生结论，`PermanentIP` 不作为证明依赖
- **内核验证**：PaperLib `v4.36.0`，Lean 编译与传递公理审计通过，0 `sorry`，含次数 1、2 及非常数齐次乘子 `X 0 + 2 * X 1` 的顶层整数例子（结果为 18）；公理仅 `[propext, Classical.choice, Quot.sound]`；核验 `branch-verify-b3-6b627473cc`
- **文献查重**：OpenAlex 联查 **2 命中**，arXiv 0 命中（`SPARSE_INTERSECTION`；查询词：`(Macaulay resultant OR multivariate resultant) AND (parabolic subgroup OR block upper triangular) AND (polynomial elimination OR homogeneous polynomial)`）；命中 *Solving Polynomial Systems via Truncated Normal Forms* 与 *The space of morphisms on projective space*，核验报告未发现同一陈述，不据此声称文献首创
- **审稿评语**：PaperLib 的 `multivariateResultant_rowAdd` 只涵盖同次方程的常数倍行加法；本结果处理不同次数之间的非常数齐次乘子，并以通用系数特化证明精确分块行列式公式，推广到任意交换环且允许对角块奇异。这是原库之外的实质数学增量，而非索引转换或 `GLParabolic` 类型对齐，评为 `Tier B`。
