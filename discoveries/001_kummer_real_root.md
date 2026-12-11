# DEMO-001 · `DEMO`（格式示例）— 奇素数次实方根的纯代数存在性

- **自然语言表述（中文）**：对任意奇素数 $p \ge 3$ 和任意实数 $a \in \mathbb{R}$，总存在实数 $b$ 满足 $b^p = a$（完全不依赖微积分介值定理，仅靠多项式不可约性与次数界推出）。
- **Informal Statement (English)**：For every odd prime $p \ge 3$ and every real number $a \in \mathbb{R}$, there exists $b \in \mathbb{R}$ such that $b^p = a$ (proved algebraically without the Intermediate Value Theorem).
- **Lean 代码**：[001_kummer_real_root.lean](./001_kummer_real_root.lean) — `exists_odd_prime_root_real`
- **组合来源**：`Mathlib.FieldTheory.KummerPolynomial` (`irreducible_X_pow_sub_C_of_prime`) × `Mathlib.Analysis.Complex.Polynomial.Basic` (`Irreducible.natDegree_le_two`)；消去中间项 `Irreducible`
- **内核验证**：Lean `v4.37.0-rc2`，0 `sorry`，公理 `[propext, Classical.choice, Quot.sound]`
- **文献查重**：不适用（已知经典常识，仅作 1.0 格式示例）
- **综合评分**：`—`（格式示例，不计分）
- **审稿评语**：仅作 1.0 范式验证与排版格式示例；结论本身为已知常识，趣味仅在于纯代数绕开介值定理。
