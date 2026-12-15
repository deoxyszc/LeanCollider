# D-007.2 — 仿射平面族共同基 MASA 压缩修复的渐近最优常数 √3/2

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 · Tier A · 7.4/10 · 可扩展性 7.8/10（High）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 7.6 | 7.1 | 7.4 | 7.4 | 7.380 | 8.0 | 6.5 |
| 质疑 | 7.4 | 7.0 | 6.8 | 7.2 | 7.130 | 7.3 | 6.5 |
| 技术 | 7.6 | 7.5 | 7.2 | 7.4 | 7.460 | 7.8 | 6.8 |

<details><summary>学术评语</summary>

- **核心贡献**：整线建立有限维MASA秩一压缩在HS算子范数下的对易稳定性框架：(1)以F_q^3仿射平面字符相位酉族U_q同时获谱隙q^{-1/2}与l1稀疏性（Haar随机阵与普通关联阵均不能替代），配合对易二分律、双随机匹配与平坦桥证双边修复下界→1/√2、单边上确界为1；(2)对任意Hermitian酉阵借B=(I+iW)/√2得精确双随机中点上界，经列对合将U_q双边距离压至≤√3/2+o(1)，实现单双边严格分离；(3)由l4截断证√3/2为共基修复渐近紧常数。
- **主要局限**：主要局限：(1)第三步l4截断仅用μ→0，对已对易Walsh–Hadamard阵同样给出√3/2，实为共基(B=C)中点ansatz的紧性刻画，并非几乎对易障碍；(2)一般B≠C双边常数仍悬于[1/√2,√3/2]，尤其所有公共块秩落在r_k∈[Ω(q),O(q^2)]的中尺度分块平坦情形尚未解决；(3)中点上界依赖W Hermitian，且全线限于MASA秩一压缩与非归一化HS算子范数，未覆盖cb范数或一般条件期望；(4)He预印本未能独立核实。
- **后续方向**：目标：确定任意近似对易MASA秩一压缩对(E_I,E_A)在允许B≠C（尤其攻克r_k∈[Ω(q),O(q^2)]中尺度分块平坦对易对）与非Hermitian酉阵下的精确双边极值常数，并判定该障碍在cb范数或一般有限维条件期望下是否保持；联系：直接承接U_q的[1/√2,√3/2]区间、对易二分律、平坦桥与Hermitian中点框架；贡献：消除共基与Hermitian限制，形成有限维MASA近似对易稳定性的完整紧刻画并沟通量子通道扰动理论。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线在Hilbert-Schmidt算子范数下建立有限维MASA秩一压缩的对易扰动定量结果：1)在q^3维构造仿射平面字符相位酉族U_q，兼顾谱隙1−q^{-1/2}与ℓ_1稀疏（非Haar随机阵或无纤维扩张图可替代），证单边修复上确界为1、双边下界趋于1/√2；2)对Hermitian酉阵用中点B=(I+iW)/√2得M_B=M_{W*B}=(I+M_W)/2，经列对合将U_q双边距离压至√3/2实现单双边分离；3)用ℓ_4截断证共基及含o(q)小块对易对下界均为√3/2。
- **主要局限**：最强局限有四点：1)已证√3/2渐近最优仅覆盖共基(B=C)（及可推广的含o(q)小块情形），且仅用元素上界μ→0（对已对易的Walsh-Hadamard阵同样强制√3/2），未解决块秩r_k∈[Ω(q),O(q^2)]的一般对易对(E_B,E_C)在[1/√2,√3/2]内的最优常数；2)中点上界依赖列对合Hermitian化对称，不适用于一般几乎对易酉阵；3)反例限于素数立方维q^3与HS范数，未及cb或迹范数；4)Zenodo预印本未能独立核实，其余先例仅核查摘要。
- **后续方向**：目标：确定所有公共块秩处于r_k∈[Ω(q),O(q^2)]的一般对易MASA对(E_B,E_C)在U_q族上的渐近双边修复常数以弥合[1/√2,√3/2]缺口，并判定无Hermitian对称的几乎对易酉阵是否恒有严格小于1的双边修复；联系：承接已证的对易二分律、平坦桥ℓ_1估计、Hermitian中点与可推广至o(q)小块的ℓ_4截断框架，直指与U_q的q维纤维和q^2维平面尺度相匹配的中尺度分块平坦窗口；贡献：完成有限维MASA条件期望在HS范数下一般双边对易扰动常数的完整刻画。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：整线在HS算子范数下建立MASA秩一压缩几乎对易修复的定量结果：1)以q^3维仿射平面字符相位酉族U_q（q倍纤维提升）同时实现精确范数q^{-1/2}、√(q-1)/q与l1稀疏性，借对易二分律证双边下界→1/√2、单边上确界恒为1；2)对Hermitian酉阵W用B=(I+iW)/√2得精确双随机中点及上界√(1-((1-ρ)/2)^2)&lt;1，对合化U_q得上界→√3/2；3)由l4截断锁定共基最优常数√3/2，且该框架可自然延拓至含o(q)小块的对易对。
- **主要局限**：1)已证√3/2最优性仅限共基(B=C)，一般对易对(E_B,E_C)在U_q上仍悬于[1/√2,√3/2]，尤其所有公共块秩处于r_k∈[Ω(q),O(q^2)]的中尺度分块平坦窗口尚未解决；2)l4截断仅用μ→0，对已精确对易的Walsh-Hadamard阵同样强制共基距离→√3/2，并非几乎对易障碍本身；3)中点上界限于Hermitian酉阵，未解决非Hermitian全局双边上确界；4)限于素数立方维与HS范数，He预印本未能公开核实。
- **后续方向**：目标：解决U_q在所有公共块秩r_k∈[Ω(q),O(q^2)]的中尺度分块平坦对易对(E_B,E_C)下能否严格低于√3/2，并确定去掉Hermitian假设后的全局双边修复上确界；联系：直接承接对易二分律、U_q的q维纤维与q^2维仿射平面分解、Hermitian中点及可延拓至r=o(q)的l4截断框架；贡献：彻底闭合[1/√2,√3/2]间隙并消除Hermitian限制，完成有限维MASA条件期望HS扰动稳定性的完整刻画。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.1
- **自然语言表述（中文）**：对任意素数 q，考虑维数为 q^3 的仿射平面特征相位酉矩阵 U_q，以及两个秩一矩阵压缩通道 E_I 与 E_{U_q}（即分别在标准基与 U_q 的列基下仅保留对角元的保迹条件期望，对应两个极大交换子代数 MASA）。若试图寻找同一个正交酉基 B，使对应的压缩通道 E_B 同时逼近 E_I 与 E_{U_q}，并在 Hilbert-Schmidt 算子范数（矩阵平方和范数诱导的算子范数）下衡量最坏双边误差 D_q(B) = max(‖E_I - E_B‖, ‖E_{U_q} - E_B‖)，则对任意精度 ε > 0，当素数 q 充分大时：一方面，任意酉矩阵 B 都必然满足 D_q(B) ≥ √3/2 - ε（核心由一般酉矩阵的 l4 碰撞截断不确定性不等式 min(∑|v_i|^4, ∑|(U*v)_j|^4) ≤ ((1+μ/τ)/2)^2 + τ 与秩一原子残差恒等式推出）；另一方面，D-007.1 构造的显式 Hermitian 中点酉矩阵 M_q 满足 D_q(M_q) ≤ √3/2 + ε。因此 √3/2 是该仿射平面族共同基 MASA 修复的精确渐近最优常数。
- **Informal Statement (English)**：For any prime q, consider the q^3-dimensional prime affine-plane character-phase unitary U_q and the two rank-one matrix pinching channels E_I and E_{U_q} (trace-preserving conditional expectations retaining only diagonal entries in the standard basis and in the columns of U_q, respectively, corresponding to two maximal abelian *-subalgebras, MASAs). Measuring the worst-case two-sided approximation error of a single common unitary basis B in the Hilbert-Schmidt operator norm by D_q(B) = max(‖E_I - E_B‖, ‖E_{U_q} - E_B‖), for every ε > 0 and all sufficiently large primes q, every unitary matrix B satisfies the universal lower bound D_q(B) ≥ √3/2 - ε (established via a general finite-dimensional l4 truncation uncertainty inequality min(∑|v_i|^4, ∑|(U*v)_j|^4) ≤ ((1+μ/τ)/2)^2 + τ combined with the rank-one atom residual identity), while the explicit Hermitian midpoint unitary M_q from D-007.1 achieves D_q(M_q) ≤ √3/2 + ε. Hence √3/2 is the exact asymptotic minimax constant for common-basis MASA pinching repair on this affine-plane family.
- **Lean 代码**：[D007_2_affine_common_basis_sqrt3_half_optimal](./D007_2_affine_common_basis_sqrt3_half_optimal/candidate.lean) — 0 sorry · affine_common_basis_eventually_ge, affine_common_basis_asymptotically_optimal, HelperCommonBasis.affine_common_basis_eventually_ge
- **组合来源**：D-007.1 (Hermitian midpoint MASA repair on prime affine-plane family) + finite-dimensional l4 truncation uncertainty principle
- **内核验证**：Mathlib (v4.36.0) · `verify-result-b6cdc71f10`
- **文献查重**：查询词：(single MASA repair OR common basis pinching OR affine_common_basis OR pinchOp rank one) AND (Donoho Stark OR Landau Pollak OR collision uncertainty OR l4 truncation bound)；OpenAlex 命中 0 篇（arXiv 跳过）。最接近先例：Bosyk–Portesi–Plastino (arXiv:1112.5903，碰撞熵不确定性关系) 与 Landau–Pollak / Donoho–Stark (1989) 支撑截断不确定性原理。 · ["single MASA repair,common basis pinching,affine_common_basis,pinchOp rank one", "Donoho Stark,Landau Pollak,collision uncertainty,l4 truncation bound"]
