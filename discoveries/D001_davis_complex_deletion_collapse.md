# D-001 · `Tier B` — 伪森林 Davis 复形顶点删除塌缩的独立集奇偶充要判据

- **自然语言表述（中文）**：给定一张有限图，每个连通块最多有一个环（伪森林）。用它的补图构造右角 Coxeter 群的 Davis 复形。删去任意一个对应群元素的顶点及所有含它的单形后，原复形能一步步塌缩到剩下的部分，**当且仅当原图里偶数大小和奇数大小的独立集一样多**（空集也算）。
- **Informal Statement (English)**：Take a finite graph in which each connected component has at most one cycle (a pseudoforest). In the Davis complex built from its complement, pick any vertex corresponding to a group element. The complex collapses onto what remains after deleting that vertex and all simplices containing it **if and only if** the original graph has equally many even- and odd-sized independent sets (counting the empty set).
- **Lean 代码**：[D001_davis_complex_deletion_collapse.lean](./D001_davis_complex_deletion_collapse.lean) — `Discovery.davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero`
- **组合来源**：伪森林的独立多项式与叶子归约（组合学）× 锥的相对塌缩与重心细分（单形拓扑）× 右角 Coxeter 群 Davis 复形的顶点链环（几何群论）
- **内核验证**：PaperLib / Lean `v4.36.0`，0 `sorry`，传递公理 `[propext, Classical.choice, Quot.sound]`；核验 `verify-result-118e641bb9`（含带环肯定例、三角形否定例、5 顶点 6 边蝴蝶结图尖锐性反例）
- **文献查重**：OpenAlex 共现查重 **0 命中**（`HIGH_NOVELTY_SIGNAL`；查询组：`pseudoforest / independence polynomial -1` × `simplicial collapse / barycentric subdivision` × `Davis complex / right-angled Coxeter group`）
- **综合评分**：`6.1 / 10`（原创增量 `6.0` · 数学深度 `5.8` · 简洁普适 `6.2` · 尖锐复用 `6.8`）
- **审稿评语**：具备原库之外的实质新数学增量——将已知森林独立复形可折叠性推广到带环伪森林（新证 2-正则图上 $I(G;-1)\neq 0$），跨 3 域消元得到极简充要刻画，并用 5 顶点 6 边蝴蝶结图给出差 1 条边即失效的尖锐边界；作为高质量命题/积木定为 `Tier B`（尚未推广至更一般多环图的完整分类，距 `Tier A` 仍差一步）。
