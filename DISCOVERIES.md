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
| [D-002](#d-002) | `Tier B` | 折叠连分数的最佳逼近分母保留/消失与计数规律 | [D002_folded_convergent_best_approx_den.lean](./discoveries/D002_folded_convergent_best_approx_den.lean) |

---

## 详情

### <a id="demo-001"></a>DEMO-001 · `DEMO`（格式示例）
- **人话定理（中文）**：对任意奇素数 $p \ge 3$ 和任意实数 $a \in \mathbb{R}$，总存在实数 $b$ 满足 $b^p = a$（完全不依赖微积分介值定理，仅靠多项式不可约性与次数界推出）。
- **Informal Theorem (English)**：For every odd prime $p \ge 3$ and every real number $a \in \mathbb{R}$, there exists $b \in \mathbb{R}$ such that $b^p = a$ (proved algebraically without the Intermediate Value Theorem).
- **Lean 代码**：[001_kummer_real_root.lean](./discoveries/001_kummer_real_root.lean) — `exists_odd_prime_root_real`
- **组合来源**：`Mathlib.FieldTheory.KummerPolynomial` (`irreducible_X_pow_sub_C_of_prime`) × `Mathlib.Analysis.Complex.Polynomial.Basic` (`Irreducible.natDegree_le_two`)；消去中间项 `Irreducible`
- **内核验证**：Lean `v4.37.0-rc2`，0 `sorry`，公理 `[propext, Classical.choice, Quot.sound]`

---

### <a id="d-001"></a>D-001 · `Tier B` — 伪森林 Davis 复形顶点删除塌缩的独立集奇偶充要判据
- **人话定理（中文）**：给定一张有限图，每个连通块最多有一个环（伪森林）。用它的补图构造右角 Coxeter 群的 Davis 复形。删去任意一个对应群元素的顶点及所有含它的单形后，原复形能一步步塌缩到剩下的部分，**当且仅当原图里偶数大小和奇数大小的独立集一样多**（空集也算）。
- **Informal Theorem (English)**：Take a finite graph in which each connected component has at most one cycle (a pseudoforest). In the Davis complex built from its complement, pick any vertex corresponding to a group element. The complex collapses onto what remains after deleting that vertex and all simplices containing it **if and only if** the original graph has equally many even- and odd-sized independent sets (counting the empty set).
- **Lean 代码**：[D001_davis_complex_deletion_collapse.lean](./discoveries/D001_davis_complex_deletion_collapse.lean) — `Discovery.davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero`
- **组合来源**：伪森林的独立多项式与叶子归约（组合学）× 锥的相对塌缩与重心细分（单形拓扑）× 右角 Coxeter 群 Davis 复形的顶点链环（几何群论）
- **内核验证**：PaperLib / Lean `v4.36.0`，0 `sorry`，公理 `[propext, Classical.choice, Quot.sound]`；核验 `verify-result-118e641bb9`（含带环肯定例、三角形否定例、5 顶点 6 边蝴蝶结图尖锐性反例）

---

### <a id="d-002"></a>D-002 · `Tier B` — 折叠连分数的最佳逼近分母保留/消失与计数规律
- **人话定理（中文）**：把一个无理数的连分数按参数“折叠”成有理数。在定理条件下，折叠参数至少为 2 时，原来的分母 $q_m$ 仍是最佳逼近分母；参数恰好为 1 时，$q_m$ 被跳过，而且最佳逼近分母的总数**恰好少两个**。例如从 $\sqrt{2}-1$ 出发，参数取 2 时分母 5 保留（共 7 个），取 1 时分母 5 消失（共 5 个）。
- **Informal Theorem (English)**：Folding the continued fraction of an irrational number produces a rational number. Under the theorem's assumptions, the original denominator $q_m$ remains a best-approximation denominator when the folding parameter is at least 2. At parameter 1, $q_m$ drops out and the total count is **exact two smaller**. For $\sqrt{2}-1$ at the second convergent, this is the difference between keeping and skipping denominator 5 (counts 7 vs. 5).
- **Lean 代码**：[D002_folded_convergent_best_approx_den.lean](./discoveries/D002_folded_convergent_best_approx_den.lean) — `Discovery.foldedConvergent_bestApproxDen_of_two_le`, `Discovery.foldedConvergent_bestApproxDen_one`
- **组合来源**：`Dynamics.Circle.Ostrowski`（Gauss 迭代分母与 Ostrowski 阈值）× `Algebra.ContinuedFractions.Folding`（van der Poorten–Shallit 折叠）× `NumberTheory.DiophantineApproximation.BestApproximation.Lagrange`（第二类最佳逼近）
- **内核验证**：PaperLib / Lean `v4.36.0`，0 `sorry`，核验 `branch-verify-b1-454d9a554c`（含 $\sqrt{2}-1$ 保留/消失及计数 7/5 见证；OpenAlex/arXiv 组合查询零命中）
