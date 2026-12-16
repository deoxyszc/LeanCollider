# D-007.9 — 任意块秩近最优对易 MASA 修复的定量中点刚性

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 + D-007.3 + D-007.4 + D-007.5 + D-007.6 + D-007.7 + D-007.8 + D-007.9 · Tier A · 8.3/10 · 可扩展性 9.0/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.7 | 8.8 | 8.0 | 8.8 | 8.605 | 9.0 | 8.7 |
| 质疑 | 8.0 | 7.8 | 7.3 | 7.9 | 7.785 | 8.6 | 7.5 |
| 技术 | 8.6 | 8.7 | 8.1 | 8.6 | 8.530 | 9.0 | 8.5 |

<details><summary>学术评语</summary>

- **核心贡献**：在HS诱导算子范数下，任意正交换子预算的单边MASA修复距离跨维上确界为1。仿射族与2q⁹维双稀疏族的不限块秩双边最优距离均趋于√3/2；后者由原维秩二块达界，共同基误差平方却超过3/4+10⁻⁴。对强混合且列稀疏的酉阵，以小块扩张混合和大块平坦性控制交叉项，由行列碰撞量恢复单项匹配，推出近达界对的扭转中点及反厄米刚性。
- **主要局限**：刚性要求模平方混合误差和归一化最大列ℓ¹范数均≤t⁵，结论只控制平均平方缺陷，不能反推算子范数修复。实际相对酉阵可混合两种行型，故同基模长障碍不排除异基达界。仅凭交换子的一致上界限于厄米情形，标量最优不等于全局最优。arXiv:1002.3082用归一化HS矩阵距离，不能直接套用；He所引DOI及结果未独立核实。
- **后续方向**：目标：确定交换子趋零时全体有限维酉阵在原维数内允许异基对易MASA修复的最坏极限，判明是否超过√3/2及是否小于1；联系：利用扭转刚性寻找能排除任意平坦块的障碍，并从秩二中点构造探索扭转前后两个模平方阵的最小特征值控制；贡献：区分共同基限制与真正的异基障碍，给出无对称假设的尖锐双边修复界。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线在HS→HS算子范数下建立了有限维MASA秩一压缩几乎对易修复的系统定量理论：在q³维仿射平面酉族上证得单边上确界精确为1、全秩双边渐近最优常数为√3/2；对厄米酉阵经非对称插值给出仅依赖交换子的一致&lt;1上界；在2q⁹维双稀疏族上无条件分离同基(&gt;3/4+10⁻⁴)与秩二对易修复(≤3/4+o(1))并匹配全秩下界；对一般混合稀疏酉阵建立不限块秩的扭转中点与反厄米刚性，并可导出对近最优小块修复的跨行型坐标覆盖下界。
- **主要局限**：局限有四：其一，全体U(n)的全局双边最优常数仍未确定，所有全秩下界均封顶于√3/2，且现有扭转刚性尚未排除大块Hadamard扭转以给出全秩突破√3/2的反例；其二，除厄米子类与特定精确反厄米秩二扭转外，缺乏一般非厄米酉阵的原维一致&lt;1上界与第二谱下界，且纯交换子界在ε→0⁺趋于2√2/3偏松；其三，全秩刚性要求强混合与列ℓ¹≤√n·t⁵且常数A=200000偏粗；其四，部分文献仅核对摘要，He(2026)未核实全文。
- **后续方向**：目标：确定全体有限维酉阵U(n)在‖[E_I,E_U]‖→0下允许任意块秩对易MASA修复的全局最坏常数C_MASA∈[√3/2,1]，判定全秩修复能否突破√3/2直至1或存在一般非厄米原维&lt;1修复；联系：结合已证的全秩扭转反厄米刚性与跨行型覆盖论证，寻找抗任意（含大块）分块复Hadamard扭转的不变量以构造反例，或建立一般非厄米情形下M_V与M_{K*VK}的双端最小特征值控制；贡献：彻底解决有限维MASA条件期望在HS算子范数下的全局双边稳定性问题。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：在 HS 诱导算子范数下，任意正交换子预算的单边修复距离跨维上确界为1。显式双稀疏扭转族的异基最优距离趋于√3/2，原维秩二渐近达界，同基误差平方仍有固定间隙。小块混合、大块平坦稀疏对偶统一控制截断交叉项；近等号再经行列匹配，将任意块秩的近达界修复约束为单项对齐后的扭转中点与近反厄米结构。
- **主要局限**：同基突破√3/2不推出异基突破；异基匹配界限于所证族。刚性要求中心化模平方谱范数及归一化列ℓ¹均至多t⁵，结论仅是归一化 Frobenius 平均误差控制，不能推出两端诱导算子范数修复，也不排除大块。一般原维双边极值未定；厄米插值的最优性只在指定谱集的标量族内。
- **后续方向**：目标：确定全体有限维近对易 MASA 对在原维的双边修复渐近最坏常数；联系：用扭转刚性检验是否存在双稀疏扩张族，使所有单项对齐和分块 Hadamard 扭转后的归一化反厄米缺陷一致远离零；贡献：区分√3/2是全局最坏值还是仅为构造特例，并判定一般输入的修复距离能否一致小于1。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.8
- **自然语言表述（中文）**：存在绝对常数 A>0，使下列结论对任意正整数 n、任意 n 阶复酉阵 U、D、G 及 0<t≤1/1000 成立。记 M=(|Uᵢⱼ|²)，J 为全一矩阵，E_X 为 X 的列基定义的秩一 MASA 压缩。若 ‖M−J/n‖₂→₂≤t⁵，每列 ∑ᵢ|Uᵢⱼ|≤√n·t⁵，E_D 与 E_G 对易，且 max(‖E_I−E_D‖,‖E_U−E_G‖)²≤3/4+t（压缩之差的范数为 Hilbert–Schmidt 诱导算子范数），则存在单项酉阵 P、Q。令 K=DᴴG、V=PᴴUQKᴴ，有 ‖D−(P+UQKᴴ)/√2‖_F²+‖V+Vᴴ‖_F²≤Ant，其中 ᴴ 表示共轭转置，Frobenius 范数不归一化。
- **Informal Statement (English)**：There is an absolute constant A>0 with the following property for every positive integer n, all n-by-n complex unitaries U, D, G, and every 0<t≤1/1000. Set M=(|Uᵢⱼ|²), let J be the all-ones matrix, and write E_X for rank-one MASA pinching in the column basis of X. Suppose ‖M−J/n‖₂→₂≤t⁵, every column of U has ℓ¹ norm at most √n·t⁵, E_D and E_G commute, and max(‖E_I−E_D‖,‖E_U−E_G‖)²≤3/4+t, using Hilbert–Schmidt induced operator norms for the differences of pinchings. Then there are monomial unitaries P and Q such that, for K=DᴴG and V=PᴴUQKᴴ, one has ‖D−(P+UQKᴴ)/√2‖_F²+‖V+Vᴴ‖_F²≤Ant. Here ᴴ denotes conjugate transpose and the Frobenius norm is unnormalized.
- **Lean 代码**：[D007_9_all_rank_midpoint_skew_rigidity](./D007_9_all_rank_midpoint_skew_rigidity/candidate.lean) — 0 sorry · all_rank_midpoint_skew_rigidity
- **组合来源**：由 D-007.8 的平坦块双区间估计与秩二扭转中点出发，把两端的重项截断提升为全空间残差控制，再以行列重质量补全单项匹配；最后由酉性控制扭转后的反厄米缺陷。
- **内核验证**：Mathlib (v4.36.0) · `verify-result-7e7db152b0`
- **文献查重**：验真报告检索词组：commuting,MASA,pinching,midpoint,rigidity；complex Hadamard,skew-Hermitian,factorization,almost commuting；sparse,unistochastic,expander,Hilbert-Schmidt,conditional expectation。OpenAlex 宽泛检索命中 56,064 条；arXiv 未检（UNKNOWN）。最近已核对的直接先例为父代 D-007.8 的双稀疏族尖锐常数与显式秩二修复。报告中最相关的外部命中《Almost commuting matrices with respect to normalized Hilbert-Schmidt norm》（arXiv:1002.3082）处理归一化 HS 范数下矩阵的近对易修复，不是此处 HS 诱导算子范数下固定对易 MASA 修复对的必要结构。外部是否有同定理仍为 UNKNOWN。 · ["commuting,MASA,pinching,midpoint,rigidity", "complex Hadamard,skew-Hermitian,factorization,almost commuting", "sparse,unistochastic,expander,Hilbert-Schmidt,conditional expectation"]

{'baseline': 'D-007.8 确定显式双稀疏族的全秩渐近最优值并构造秩二达界对，但不约束任一近达界对的形状。', 'delta': '对所有满足定量混合和稀疏条件的输入，任意块秩的近最优对易对均须在单项对齐后满足扭转中点与反厄米刚性，平方缺陷总和为 O(nt)。这是必要结构定理，不是无条件修复构造，也不判定一般酉阵的全局最坏修复常数。'}
