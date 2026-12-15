# D-001 — 伪森林 Davis 复形顶点删除塌缩的独立集奇偶充要判据

- **内部盲审**：v6 · D-001 · Tier B · 5.1/10 · 可扩展性 7.0/10（Medium）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 5.2 | 4.8 | 5.5 | 5.0 | 5.110 | 7.0 | 7.0 |
| 质疑 | 5.0 | 4.8 | 5.5 | 5.0 | 5.040 | 6.8 | 6.5 |
| 技术 | 5.3 | 4.8 | 6.2 | 6.0 | 5.435 | 7.2 | 7.5 |

<details><summary>学术评语</summary>

- **核心贡献**：将森林独立复形I(G;-1)=0等价可塌缩（Marietti-Testa 2008；Ehrenborg-Hetyei 2006）推广到含3k-圈的伪森林，并经补图右角Coxeter群单纯Davis复形单点链环同构于sd(Ind(G))及锥塌缩等价性，给出删点塌缩充要刻画与领结图超界反例。论证通过叶邻域支配删除与2-正则图I(C_n;-1)≠0闭合，实际给出强可塌缩性。文献核查基于公开摘要与片段，未逐一核验付费全文，未见直接先例但保留不确定性。
- **主要局限**：除“无叶伪森林为2-正则图且I(C_n;-1)≠0”外，未引入新组合或拓扑机制；叶支配与S^0-连接直接给出强可塌缩性，未在强可塌缩、普通可塌缩与重心细分可塌缩间产生分离，且结合Kozlov(1999)后伪森林非零情形的2^t-同维球面楔分类已近即时却未陈述。Davis复形表述仅依赖重心细分单纯模型的单点局部链环，未触及Coxeter群全局几何；领结图（G=v*2K_2）仅表明边点超额参数已紧，而非图类全局最优。
- **后续方向**：目标：判定无3k-导出圈三元图中I(G;-1)=0是否等价于Ind(G)或其重心细分（即对应单纯Davis复形删点）单纯可塌缩，或构造可缩但不可塌缩的三元图反例；联系：伪森林（至多单圈）与三元图（禁C_{3k}，特别禁C_3）从两条正交路径阻断v*H跨维欧拉抵消，三元图仍保持I(G;-1)=0等价可缩（Kim 2022），但δ≥2时叶支配失效；贡献：若成立将把Kim(2022)同伦型结果提升至单纯可塌缩，若否则分离三元图的可缩与可塌缩性。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：对任意有限伪森林G，严格证明了补图右角Coxeter群单纯Davis复形删去群元素顶点后可单纯塌缩当且仅当I(G;-1)=0，实质等价于伪森林在I(G;-1)=0时独立复形强可塌缩。结果允许3k长单圈（覆盖非三元图），并通过蝴蝶结图证实超伪森林界限处失效，论证完整无误。
- **主要局限**：核心证明沿用森林独立复形的经典叶支配强塌缩与悬挂归纳，仅补充“无叶伪森林为2-正则圈并且I(C_n;-1)≠0”的初等步骤，未在强可塌缩、普通可塌缩与重心细分可塌缩间产生分离；Davis复形表述仅依赖单点链环同构于sd(Ind(G))及锥塌缩引理，未动用Coxeter群几何。图类限于伪森林，且未查阅各先例全文，不排除孤立结论已有隐含记录。
- **后续方向**：目标：判定无3k导出圈三元图在I(G;-1)=0时，其独立复形或其重心细分（即单纯Davis复形删点）是否必单纯可塌缩，或构造可缩不可塌缩反例；联系：伪森林与三元图正交阻断v*H型跨维欧拉抵消，需在无叶支配时延续本线欧拉判据与重心细分塌缩桥接；贡献：将Kim(2022)的同伦可缩刻画提升至单纯可塌缩/简单同伦层面，或首次在三元图上分离两者。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：在有限伪森林（每连通块至多一圈，含3k圈）上证明了偶奇独立集等数（I(G,-1)=0）当且仅当补图右角Coxeter群单纯Davis复形删去任一群元素顶点及含其单形后可单纯塌缩至余部。核心论证将森林叶支配约化与S^0连接（实际给出强可塌缩性）延拓至伪森林：无孤立点与叶时由边数不超过点数迫出2-正则，而诸圈满足I(Cn,-1)∈{±1,±2}≠0，再经点链环同构于sd(Ind(G))及锥塌缩等价性闭合；5点单圈例与领结图反例分别证实其严格超越森林并在超额参数上紧致。
- **主要局限**：讨论确认核心机制仅为森林叶支配约化加无叶伪森林为2-正则且I(Cn,-1)≠0，未在强可塌缩、普通可塌缩与重心细分可塌缩间产生分离，且同一约化配合Kozlov(1999)已闭合I≠0情形。Davis复形表述针对重心细分单纯模型，仅用单点链环与锥塌缩局部性质，未涉Coxeter群全局几何。领结图（v*H特例，H含≥2边且I(H,-1)=1）仅证边点超额紧致而非图类全局最优，三元图通过禁C_3正交阻断此障碍。未逐篇核查专著全文，仍存文献不确定性。
- **后续方向**：目标：判定无3k导出圈三元图（ternary graphs）中I(G,-1)=0是否等价于独立复形或其重心细分单纯可塌缩，从而等价于对应右角Coxeter群单纯Davis复形删点塌缩；联系：伪森林与三元图从正交方向阻断v*H跨维欧拉抵消障碍，本成果已在伪森林上借叶支配建立该等价链，但在最小度≥2的三元图上叶支配失效；贡献：若成立将把Kim(2022)同伦可缩刻画提升至简单同伦与单纯塌缩层面，若否将给出三元图上可缩不可塌缩的新独立复形反例。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：给定一张有限图，每个连通块最多有一个环（伪森林）。用它的补图构造右角 Coxeter 群的 Davis 复形。删去任意一个对应群元素的顶点及所有含它的单形后，原复形能一步步塌缩到剩下的部分，**当且仅当原图里偶数大小和奇数大小的独立集一样多**（空集也算）。
- **Informal Statement (English)**：Take a finite graph in which each connected component has at most one cycle (a pseudoforest). In the Davis complex built from its complement, pick any vertex corresponding to a group element. The complex collapses onto what remains after deleting that vertex and all simplices containing it **if and only if** the original graph has equally many even- and odd-sized independent sets (counting the empty set).
- **Lean 代码**：[D001_davis_complex_deletion_collapse.lean](./D001_davis_complex_deletion_collapse.lean) — `Discovery.davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero`
- **组合来源**：伪森林的独立多项式与叶子归约（组合学）× 锥的相对塌缩与重心细分（单形拓扑）× 右角 Coxeter 群 Davis 复形的顶点链环（几何群论）
- **内核验证**：PaperLib / Lean `v4.36.0`，0 `sorry`，传递公理 `[propext, Classical.choice, Quot.sound]`；核验 `verify-result-118e641bb9`（含带环肯定例、三角形否定例、5 顶点 6 边蝴蝶结图尖锐性反例）
- **文献查重**：OpenAlex 共现查重 **0 命中**（查询组：`pseudoforest / independence polynomial -1` × `simplicial collapse / barycentric subdivision` × `Davis complex / right-angled Coxeter group`）
