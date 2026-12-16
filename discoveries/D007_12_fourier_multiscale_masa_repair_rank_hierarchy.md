# D-007.12 — 显式多尺度 MASA 修复的 Fourier 秩层级

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 + D-007.3 + D-007.4 + D-007.5 + D-007.6 + D-007.7 + D-007.8 + D-007.9 + D-007.10 + D-007.11 + D-007.12 · Tier A · 8.3/10 · 可扩展性 9.0/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.7 | 8.8 | 8.0 | 8.8 | 8.605 | 9.0 | 8.6 |
| 质疑 | 8.0 | 7.8 | 7.2 | 7.7 | 7.735 | 8.5 | 8.2 |
| 技术 | 8.7 | 8.6 | 7.9 | 8.9 | 8.540 | 9.0 | 8.6 |

<details><summary>学术评语</summary>

- **核心贡献**：已核对arXiv:1911.07326的近似准正交与相对隐私联系，它不提供到精确对易对的距离。这里单边跨维最坏距离上确界为1；双边在混合与列稀疏下得到不限块秩的扭转中点刚性。对每个固定m≥2，多尺度张量族的最优平方误差趋于3/4，Fourier耦合以最大块秩m达界，而最大块秩≤m−1有固定正间隙。这说明渐近达界所需的最大块秩可任意高。
- **主要局限**：据材料，DOI 10.5281/zenodo.24699547已有因子条件期望的同时修复障碍，采用cb范数与近包含，未独立核实。这里3/4不是已证全局上界。m→∞且m=o(q^{1/10})时取t=c/m可保证相邻秩分离，但下界趋零；m=⌊√q⌋时仅排除固定比例削减。最大块门槛不要求每块同样大，平均平方刚性也非算子范数充分条件。
- **后续方向**：目标：确定交换子HS诱导范数上限趋零时，跨维最坏双边MASA修复平方距离的极限，特别判定是否严格超过3/4；联系：已有族给出3/4下界，近反厄米必要条件可检验混合稀疏类的更坏候选，但必须允许任意平坦块；贡献：区分块秩资源不足与不可消除的误差，给出不依赖特定构造的最优稳定性界。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线研究HS算子范数下MASA秩一压缩的几乎对易修复：确立仿射平面族的单边精确上确界1与全秩极小极大常数√3/2，及厄米酉阵的自适应插值小于1上界；证明混合稀疏酉阵的全秩扭转中点与反厄米刚性（本身不假设U=WH），通过有向多尺度染色导出局部块秩尾界；在m q^(6m-3)维仿射-Fourier张量族上证明秩m达界√3/2、全秩下界，并在固定m与m=o(q^(1/10))下给出r≤m-1的严格有限参数分离（m=⌊√q⌋及一致正间隙下排除r≤αm），确立一般类内存在任意高的必要块秩门槛。He(2026)全文未独立核实，外部先例存不确定性。
- **主要局限**：主要局限有四：第一，无秩限制的全局双边最坏修复常数C*是否突破√3/2仍未判定，所有超越√3/2的下界均限于低秩块约束，所有上界均复用U=WH厄米中点；第二，现有全秩刚性与秩尾定理依赖‖M-J/n‖≤t^5、列ℓ1≤√n t^5与均衡染色，Walsh-Hadamard配二维旋转块已印证其不覆盖稠密酉阵，且未迁移至cb或算子范数近包含；第三，张量族维数按m q^(6m-3)超指数增长，m=o(q^(1/10))的相邻秩间隙Θ(1/m)随m趋零，m=⌊√q⌋及一致正间隙下仅排除r≤αm，且纤维外混入正比例小块尚未完全排除；第四，t^5、q^(-1/8)等定量指数偏松。
- **后续方向**：目标：判定HS算子范数下全体几乎对易MASA压缩对的无秩限制双边修复上确界C*是否严格大于√3/2（乃至等于1），或证明对一般非厄米几乎对易酉阵恒有C*=√3/2；联系：现有全秩扭转刚性已将稀疏类内近√3/2修复归结为U≈PVKQ*的反厄米结构，但多尺度截断桥在R≥m时失效且显式族均具U=WH因子分解，须突破无秩限制且脱离稀疏假设的新障碍或非厄米构造；贡献：彻底封口几乎对易MASA双边稳定性的全局尖锐常数，将该线从受限块秩分层提升为完整的结构刻画。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：在 HS 诱导算子范数下，任意正交换子预算的单边修复距离上确界为 1。多尺度显式族中，不限块秩的双边最优平方误差趋于 3/4，秩 m 的 Fourier 耦合达到渐近上界；反厄米刚性和均衡染色约束低秩块占比。
- **主要局限**：3/4 是指定族的渐近值，不是全类双边上界。固定 m 有相邻低秩的正间隙；慢增长可有随 m 衰减的相邻秩间隙，而 m=⌊√q⌋ 时已证的是固定比例削减的正间隙。全秩刚性的稀疏假设不可直接省略，近最优的完整块秩分布仍未判定。
- **后续方向**：目标：确定交换子 HS 诱导范数预算 ε↓0 时，跨维度且不限修复块秩的最坏双边平方误差极限；联系：显式族给出 3/4 下界，扭转刚性提供检验更强反例的必要条件；贡献：求出全类的尖锐常数，区分块秩预算不足与允许任意块秩后仍不可消除的误差。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.11
- **自然语言表述（中文）**：存在绝对常数 A,C₀>0。对任意素数 q 和整数 m≥2，在维数 n=m q^(6m−3) 上，设 W=⊕_{0≤a<m} A₀^⊗(2m−1−2a)⊗F^⊗a，其中 A₀ 为 D-007.8 的仿射矩阵、F 为辛 Fourier 矩阵；令 H 为归一化 m 阶 Fourier 矩阵张量恒等，U=WH，B=(I+iW)/√2，C=BH。U、B、C 均为酉矩阵。U 每列在每个行块的平方质量为 1/m；对分属由小到大两个行块的行 i,k 及任意 j，有 (∑ₗ|Uᵢₗ|)|Uₖⱼ|≤1/q；逐元模方减去常数矩阵 1/n 的二范数算子界与最大列 ℓ¹ 范数除以 √n 均至多 q^(−1/2)。BᴴC=H 的每行支撑恰为 m，B、C 的秩一 MASA 压缩精确对易，且平方双边修复距离至多 1−(1−q^(−1/2))²/4。对任意压缩对易的酉矩阵 D、G，记 d²=repairDist(U,D,G)²（以 Hilbert–Schmidt 诱导算子范数衡量两端误差并取最大值后平方），r 为 DᴴG 的最大行支撑数。无秩限制时 d²≥3/4−C₀q^(−1/8)；若 0<t≤1/1000、q^(−1/2)≤t⁵ 且 r/m+2r/q+At<1，则 d²>3/4+t。固定任意 m≥2，对充分大素数 q，r≤m−1 的修复离 3/4 有正的统一间隙 t₀(m)；固定任意 0<α<1，在 m=⌊√q⌋ 时，r≤αm 的修复对充分大素数 q 也有正的统一间隙 t₀(α)。
- **Informal Statement (English)**：There are absolute constants A,C₀>0. For every prime q and integer m≥2, in dimension n=m q^(6m−3), set W=⊕_{0≤a<m} A₀^⊗(2m−1−2a)⊗F^⊗a, where A₀ is the affine matrix from D-007.8 and F is the symplectic Fourier matrix. Let H be the normalized m-point Fourier matrix tensored with the identity, and put U=WH, B=(I+iW)/√2, C=BH. All three are unitary. Each column of U has squared mass 1/m in each row block; if the block of row i precedes that of row k, then (∑ₗ|Uᵢₗ|)|Uₖⱼ|≤1/q for every j. The centered entrywise squared-modulus matrix has ℓ² operator norm at most q^(−1/2), as does the maximum column ℓ¹ norm after division by √n. The overlap BᴴC=H has exactly m nonzero entries per row, the rank-one MASA pinchings for B and C commute, and their squared bilateral repair distance is at most 1−(1−q^(−1/2))²/4. For arbitrary unitaries D,G with commuting pinchings, let d²=repairDist(U,D,G)² (the square of the maximum of the two Hilbert–Schmidt operator-norm errors) and let r be the maximum row support of DᴴG. Without a rank restriction, d²≥3/4−C₀q^(−1/8). If 0<t≤1/1000, q^(−1/2)≤t⁵, and r/m+2r/q+At<1, then d²>3/4+t. For each fixed m≥2, all repairs with r≤m−1 have d²>3/4+t₀(m) for some t₀(m)>0 and all sufficiently large primes q. For each fixed 0<α<1 the corresponding conclusion holds with r≤αm, m=⌊√q⌋ and some t₀(α)>0.
- **Lean 代码**：[D007_12_fourier_multiscale_masa_repair_rank_hierarchy](./D007_12_fourier_multiscale_masa_repair_rank_hierarchy/candidate.lean) — 0 sorry · fourier_multiscale_repair_upper, multiscale_masa_repair_rank_hierarchy, fixed_rank_repair_gap, growing_rank_repair_gap
- **组合来源**：D-007.8 的仿射种子与辛 Fourier 因子构成多尺度张量块；由色差 Fourier 分解和 Schur 界控制两端重叠；结合本系列的中点刚性及尺度分离得到秩门槛，另用中心化混合和列稀疏得到全秩下界。
- **内核验证**：Mathlib (v4.36.0) · `verify-result-51ea59612a`
- **文献查重**：verify-result-51ea59612a：OpenAlex 检索 (commuting MASA bilateral repair OR maximal abelian subalgebra conditional expectation) AND (Fourier coupled multiscale tensor unitary OR exact rank phase transition) AND (centered expander mixing OR all-rank skew rigidity hierarchy)，0 命中；arXiv 未检索（UNKNOWN），外部最近先例未确认。最近已核对内部先例为 D-007.11 的条件式秩尾界与 D-007.8 的显式双色秩二达界。 · ["commuting MASA bilateral repair,maximal abelian subalgebra conditional expectation", "Fourier coupled multiscale tensor unitary,exact rank phase transition", "centered expander mixing,all-rank skew rigidity hierarchy"]

D-007.11 约束给定近最优修复中小支撑块的维数占比；全体行都低秩（s=1）时已给出同类必要条件。本轮并非加强一般占比不等式，而是为任意 m 构造同一显式族上的秩 m 可达上界，并证明匹配的全秩渐近下界；固定 m 时排除相邻低秩，增长 m 时仅主张任意固定低秩比例的间隙。
