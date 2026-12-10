# Symbolic Cross-Domain Discoveries

记录通过跨领域 Lean 4 依赖组合与中间项消元自动发现、经 Lean 4 内核严格验证（0 `sorry`、仅依赖标准公理 + 非退化 `example`）并通过 `referee` 严格审稿的正式定理。

> **归档与分级说明**：
> - **`Tier S`（研究论文 / 突破级）**：足以支撑独立发表同行评审数学研究论文，或对重要开放猜想取得实质性突破的原创主定理。
> - **`Tier A`（硕士论文主结果级）**：达到数学硕士毕业论文主定理 / 完整刻画级别（非单步小推广、文献未直接涵盖、有实质深度或完整分类/紧界）。
> - **`Tier B`（积木/命题级）**：非退化、有新意、已过 Lean 内核验证的高质量小命题（Proposition / 库引理），留作后续组合的垫脚石或深挖种子。
> - 退化或浅层常识直接由 `referee` 拒绝，不入库。下方 `DEMO-001` 仅作表格格式示例；后续正式过审定理请从 **`D-001`** 起按统一表头顺序追加，并由 `referee` 给出评级。

| 编号 | 评级 | 对应的 Lean 代码 | 人话定理（中文） | Informal Theorem (English) | 组合来源 | 内核验证 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **DEMO-001**<br>*(格式示例)* | `DEMO` | [001_kummer_real_root.lean](./discoveries/001_kummer_real_root.lean)<br>`exists_odd_prime_root_real` | 对任意奇素数 $p \ge 3$ 和任意实数 $a \in \mathbb{R}$，总存在实数 $b$ 满足 $b^p = a$（完全不依赖微积分介值定理，仅靠多项式不可约性与次数界推出）。 | For every odd prime $p \ge 3$ and every real number $a \in \mathbb{R}$, there exists $b \in \mathbb{R}$ such that $b^p = a$ (proved algebraically without the Intermediate Value Theorem). | `Mathlib.FieldTheory.KummerPolynomial` (`irreducible_X_pow_sub_C_of_prime`) × `Mathlib.Analysis.Complex.Polynomial.Basic` (`Irreducible.natDegree_le_two`)<br>消去中间项：`Irreducible` | Lean `v4.37.0-rc2`<br>公理：`[propext, Classical.choice, Quot.sound]` |
| **D-001** | `Tier B` | [D001_davis_complex_deletion_collapse.lean](./discoveries/D001_davis_complex_deletion_collapse.lean)<br>`Discovery.davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero` | 给定一张有限图，每个连通块最多有一个环。用它的补图构造右角 Coxeter 群的 Davis 复形。删去任意一个对应群元素的顶点及所有含它的单形后，原复形能一步步塌缩到剩下的部分，当且仅当原图里偶数大小和奇数大小的独立集一样多（空集也算）。 | Take a finite graph in which each connected component has at most one cycle. In the Davis complex built from its complement, pick any vertex corresponding to a group element. The complex collapses onto what remains after deleting that vertex and all simplices containing it exactly when the original graph has equally many even- and odd-sized independent sets, counting the empty set. | 伪森林的独立多项式与叶子归约（组合学）+ 锥的相对塌缩与重心细分（单形拓扑）+ 右角 Coxeter 群 Davis 复形的顶点链环（几何群论） | PaperLib / Lean `v4.36.0`，0 `sorry`<br>公理：`[propext, Classical.choice, Quot.sound]`<br>核验：`verify-result-118e641bb9`（含含环肯定例、三角形否定例、领结图反例） |
