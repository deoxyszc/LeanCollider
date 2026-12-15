# D-007.3 — 仿射平面族异基对易 MASA 压缩对的渐近最优常数 √3/2

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 + D-007.3 · Tier A · 7.6/10 · 可扩展性 8.3/10（High）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.2 | 8.0 | 7.3 | 8.1 | 7.945 | 8.6 | 8.0 |
| 质疑 | 7.5 | 7.5 | 6.9 | 7.6 | 7.395 | 8.0 | 7.8 |
| 技术 | 7.8 | 7.5 | 7.0 | 7.8 | 7.550 | 8.3 | 8.0 |

<details><summary>学术评语</summary>

- **核心贡献**：整线以仿射平面特征相位酉族U_q（n=q³）证明有限维MASA秩一压缩在HS→HS算子范数（Halmos两投影O(ε)稳定性基准空间）下维数无关对易稳定性破裂：单边修复上确界精确为1；对满足全局强混合ρ&lt;1的Hermitian酉阵，中点B=(I+iW)/√2给出双边上界√(1-((1-ρ)/2)²)，借列对合Hermitian化将U_q压至√3/2；核心由(MMᵀ)M=M提取孤立平坦复Hadamard块，并在r=q^{5/2}处衔接Frobenius投影扩张混合界与列ℓ¹-ℓ∞对偶界，证明允许任意异基对易对(E_B,E_C)亦无法突破√3/2，同时闭合该族精确渐近极小极大常数。
- **主要局限**：已证双边紧界严格限定在HS→HS算子范数（与cb/钻石范数维数无关地互不控制）及单一仿射族U_q内，尚未确定全体‖[E_I,E_A]‖≤ε的全局双边最坏常数C_*∈[√3/2,1]；中点上界同时依赖可Hermitian化与严格强于小交换子的全局强混合ρ&lt;1（弱混合子块可令ρ→1致上界退化为1）；下界机制虽在代数上适用于ρ→0且L₁(U)=o(√n)的一般稀疏扩张酉阵，但已证陈述仅给U_q存在性阈值，且a+b≤1+o(1)截断天然封顶于√3/2。此外，对标文献仅核验摘要与片段，另有一篇非交换因子Zenodo预印本未公开核实。
- **后续方向**：目标：判定全体有限维近似对易MASA压缩对(E_I,E_A)（‖[E_I,E_A]‖≤ε）的全局双边修复极小极大常数C_*∈[√3/2,1]，即证明存在非Hermitian或弱混合族使C_*&gt;√3/2乃至=1，或构造不依赖Hermitian化与强混合ρ&lt;1的普适对易逼近使C_*&lt;1；联系：直接衔接已有Hermitian强混合中点上界与平坦块双区间下界框架，针对a+b≤1截断法的√3/2代数天花板与强混合退化边界推进；贡献：解除单族、Hermitian化与强混合限制，完整刻画有限维MASA条件期望在HS→HS范数下的全局双边稳定相图。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线在直接对标Halmos两投影稳定性的HS→HS算子范数下，以n=q³仿射平面特征相位酉族U_q同时实现稀疏度L₁=q≪n^{1/2}、精确谱隙ρ=q^{-1/2}与保压缩列对合Hermitian化：给出单边跨维上确界1、中点双边上界√3/2+o(1)，并以孤立平坦Hadamard块分解配合r=q^{5/2}处扩张混合与列ℓ¹对偶双区间合拢（显式速率O(q^{-1/8})）证明任意异基对易对下界亦为√3/2-o(1)。
- **主要局限**：四点实质边界：(1)√3/2仅是U_q族内渐近紧常数，非全体‖[E_I,E_A]‖≤ε的全局最坏常数；(2)中点上界同时依赖可Hermitian化与全局强混合ρ&lt;1（含弱混合子块时退化为1）；(3)双区间下界仅需ρ→0且L₁=o(√n)即可成立，但文本未作一般化陈述，且a+b≤1机制在√3/2处代数封顶；(4)结论限于HS→HS范数（与cb/钻石范数互不控制），所引2026年Zenodo预印本未能公开核实。
- **后续方向**：目标：确定全体有限维近对易MASA压缩对(E_I,E_A)（‖[E_I,E_A]‖≤ε）在HS→HS范数下的全局双边极小极大常数C_*∈[√3/2,1]；联系：在现有(ρ,L₁)双区间下界与Hermitian中点上界基础上，需同步解除可Hermitian化、全局强混合ρ&lt;1及a+b≤1在√3/2处的代数天花板；贡献：将单族紧界升级为与单边全局上确界1并列的全体有限维MASA对易稳定性全局极值刻画。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：整线在直接对标Halmos两投影O(ε)稳定性的HS→HS算子范数下，完整刻画了素数立方维仿射平面酉矩阵族U_q(n=q³)的MASA秩一压缩修复：精确计算‖E_I E_{U_q}-D‖=q^{-1/2}与‖[E_I,E_{U_q}]‖=√(q-1)/q，证单边跨维上确界为1；构造Hermitian中点给出上界√(1-((1-ρ)/2)²)，并借孤立平坦块分解与r=q^{5/2}双区间衔接证得U_q双边异基渐近紧常数精确为√3/2。
- **主要局限**：双边紧常数√3/2目前仅在可Hermitian化的仿射平面族U_q上成立：下界机制实仅依赖ρ→0与L₁=o(√n)却未作一般定理陈述，且a+b≤1+o(1)在代数上天然封顶于√3/2；上界则同时依赖可Hermitian化与严格强于小交换子的全局强混合ρ&lt;1。全局双边常数C_*∈[√3/2,1]仍开放，结论限于HS→HS范数（与cb/钻石范数维数无关地互不控制），且Zenodo相关预印本未能公开核实。
- **后续方向**：目标：确定全体有限维酉矩阵A在‖[E_I,E_A]‖≤ε下任意异基对易MASA压缩对(E_B,E_C)的全局双边极小极大常数C_*∈[√3/2,1]；联系：从现有U_q族双区间下界与Hermitian强混合中点上界出发，解除族、Hermitian化及ρ&lt;1限制并突破√3/2截断天花板；贡献：将单族紧界升级为与全局单边上确界1并列的完整全局双边极小极大定理。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.2
- **自然语言表述（中文）**：对任意素数 q，考虑维数为 q³ 的仿射平面特征相位酉矩阵 U_q，以及标准基与 U_q 列基下的两个秩一矩阵压缩通道 E_I 与 E_{U_q}（即各自仅保留对角元的保迹条件期望，对应两个极大交换子代数 MASA）。若允许选取两个彼此可以完全不同的正交酉基 B 与 C，只要求它们的压缩通道相互对易（E_B E_C = E_C E_B），并在 Hilbert-Schmidt 算子范数下衡量双边逼近误差 d(B, C) = max(‖E_I − E_B‖, ‖E_{U_q} − E_C‖)，则对任意精度 ε > 0，当素数 q 充分大时：所有对易酉压缩对 (B, C)（无论其公共块秩 1 ≤ r ≤ q³ 为何，不加任何平坦性或支集假设）都满足 d(B, C) ≥ √3/2 − ε；同时 D-007.1 的显式共同中点酉基 M_q 满足 d(M_q, M_q) ≤ √3/2 + ε。这表明在该仿射平面族上，放宽为异基对易 MASA 压缩对不能带来任何渐近误差改进，精确极小极大常数仍为 √3/2。
- **Informal Statement (English)**：For any prime q, consider the q³-dimensional prime affine-plane character-phase unitary U_q and the two rank-one matrix pinching channels E_I and E_{U_q} (trace-preserving conditional expectations retaining diagonal entries in the standard basis and in the columns of U_q, respectively, corresponding to two maximal abelian *-subalgebras, MASAs). Allowing two arbitrary (possibly distinct) unitary bases B and C whose pinching channels commute (E_B E_C = E_C E_B), and measuring the two-sided Hilbert-Schmidt operator-norm error by d(B, C) = max(‖E_I − E_B‖, ‖E_{U_q} − E_C‖), for every ε > 0 and all sufficiently large primes q, every commuting pair (B, C) (across all common block ranks 1 ≤ r ≤ q³, with no flatness or support hypotheses) satisfies d(B, C) ≥ √3/2 − ε, while the explicit common Hermitian midpoint unitary M_q from D-007.1 achieves d(M_q, M_q) ≤ √3/2 + ε. Thus allowing distinct commuting MASA pinching operators provides zero asymptotic advantage over a single common MASA on the affine-plane family, with exact minimax constant √3/2.
- **Lean 代码**：[D007_3_affine_commuting_pair_sqrt3_half_optimal](./D007_3_affine_commuting_pair_sqrt3_half_optimal/candidate.lean) — 0 sorry · affine_commuting_pair_eventually_ge, affine_commuting_pair_asymptotically_optimal, HelperCommutingPair.affine_commuting_pair_eventually_ge
- **组合来源**：D-007.2 (affine-plane common-basis √3/2 optimality) + commuting rank-one pinching flat complex-Hadamard block extraction + dual Frobenius expander-mixing / ℓ^∞–ℓ^1 trace duality
- **内核验证**：Mathlib (v4.36.0) · `verify-result-9b2737a506`
- **文献查重**：查询词：(commuting square MASA pinching repair OR commuting conditional expectations OR mutually unbiased bases perturbation) AND (block complex Hadamard OR complex Hadamard matrix) AND (affine plane incidence expander mixing OR affine plane incidence matrix)；OpenAlex 命中 0 篇（arXiv 跳过）。最接近先例：Popa (1983, J. Operator Theory 9, 253–268) 对有限冯诺依曼代数中正交 MASA 及其条件期望结构的研究，以及 Donoho–Stark (1989, SIAM J. Appl. Math. 49, 906–931, Theorems 1–3) 基于 Hilbert-Schmidt 范数 ‖P_W P_T‖ 的离散支撑截断不确定性原理。 · ["commuting square MASA pinching repair,commuting conditional expectations,mutually unbiased bases perturbation", "block complex Hadamard,complex Hadamard matrix", "affine plane incidence expander mixing,affine plane incidence matrix"]

| 维度 | 先例 1：Popa (1983, JOT 9, §3) | 先例 2：Donoho–Stark (1989, SIAP 49, Thm 1–3) | 本文候选（D-007.3） |
|---|---|---|---|
| 核心对象 | $M_n(\mathbb{C})$ 中正交 MASA 对 $A_0, A_1$ 及其保迹条件期望 $E_{A_i}$ | 单个单位向量 $x$ 在 Fourier 变换对下的支撑集中投影 $P_T, P_W$ | 仿射平面酉矩阵族 $(I, U_q)$ 与任意对易秩一压缩对 $(E_B, E_C)$ |
| 已知结论 | 证明 $M_n$ 中存在正交 MASA 对（素数维存在 $n+1$ 个），并给出条件期望正交性 $E_{B_1}(B_2) \subset \mathbb{C}\cdot 1$ 与渐近对易障碍 | 证明对单个信号，若 $2|T||W|<N$ 则 $\|P_W P_T\|_{HS} < 1$，从而限制单向量在双基下的同时集中 | 证明对所有对易对 $(B, C)$ 与全部块秩 $1\le r\le q^3$，双边误差精确满足 $\sqrt{3}/2-\varepsilon \le \max(\|E_I-E_B\|, \|E_{U_q}-E_C\|)$ 且中点 $M_q$ 达 $\sqrt{3}/2+\varepsilon$ |
| 实质新增量 | 先例只刻画精确正交/对易方阵的存在性与结构，未涉及非对易 MASA 对的最优对易逼近极小极大常数 | 先例仅处理单向量（对应 $r=1$ 共同基，即 D-007.2 的机制），无法处理异基 $B\neq C$ 及仿射关联矩阵在 $r\sim q, q^2$ 处子块算子范数为 $1$ 的障碍 | 新增：(1) 由 $E_B E_C=E_C E_B$ 导出孤立平坦复 Hadamard 公共块；(2) $r\le q^{5/2}$ 用 Frobenius 投影 + 仿射扩张混合界，(3) $r>q^{5/2}$ 用平坦块 $\ell^\infty$ 界与 $U_q$ 精确列 $\ell^1$ 范数 $q$ 的对偶界，双区间在 $r=q^{5/2}$ 衔接收口 |
