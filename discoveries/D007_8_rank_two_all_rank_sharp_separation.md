# D-007.8 — 双稀疏扭转族上的秩二修复达到全秩渐近最优

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 + D-007.3 + D-007.4 + D-007.5 + D-007.6 + D-007.7 + D-007.8 · Tier A · 8.4/10 · 可扩展性 9.0/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.8 | 8.8 | 8.1 | 8.9 | 8.675 | 9.0 | 8.6 |
| 质疑 | 8.3 | 8.1 | 7.5 | 8.0 | 8.035 | 8.7 | 8.0 |
| 技术 | 8.6 | 8.7 | 7.8 | 8.8 | 8.500 | 9.0 | 8.6 |

<details><summary>学术评语</summary>

- **核心贡献**：HS→HS范数下，单边修复上确界为1，仿射族双边最优距离趋于√3/2。2q⁹维双稀疏族中，支撑尺度差使任意行列配对的模长缺陷至少为N(1−1/q)²/4，又使扭转交叉项每行绝对和至多1/q。前者结合近中点刚性迫使同基平方误差超过3/4+10⁻⁴，后者保护二阶Hadamard块修复，与混合和稀疏估计给出的不限块秩下界渐近匹配。
- **主要局限**：张量增稀复用了两区间估计，未解决2q⁶维原族的宏观块最优性。右乘Hadamard不保证中点保距，取W=diag(1,−1)、H=H₂即使第二端误差为1。反射插值仅在标量谱模型最优，不能推出一般原维上界。He（10.5281/zenodo.24699547）仅据所附摘要，全文边界未独立核实；不据检索空白断言首创。
- **后续方向**：目标：确定交换子范数至多ε时跨所有有限维酉阵、原维任意对易MASA对最优最大误差的上确界在ε↓0时的极限；联系：双稀疏族给出√3/2下界，二阶扭转表明同基刚性不足，需控制任意平坦块的相容性；贡献：判定全局常数是否超过√3/2、是否严格小于1，给出一般原维双边修复的尖锐界。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线在HS算子范数下系统刻画有限维MASA秩一压缩的几乎对易修复：确立单边修复上确界精确为1；在q^3仿射族上以平坦复Hadamard块提取衔接扩张混合与ℓ^∞/ℓ^1对偶，定出全秩极小极大常数√3/2；对赫米特酉阵给纯交换子非对称插值一致&lt;1上界；对平坦酉阵证同基近√3/2强制反赫米特刚性与模长非对称障碍；并在2q^9双稀疏扭转族U=WH上以支撑尺度比同步控制交叉项Re(S∘T̄)负谱与同基缺陷，实现秩二渐近达全秩最优√3/2而同基保有固定间隙&gt;3/4+10^-4。He(2026)仅核摘要。
- **主要局限**：局限有四：一、一般非赫米特酉阵在原维U(n)内既无一致&lt;1上界，现有全秩下界受a+b≤1封顶于√3/2，且高秩近等号落于含平坦块K的块Gram约束，尚未给出突破√3/2的跨块障碍；二、W=diag(1,-1)配H_2说明右Hadamard扭转中点本身并非一般上界机制，赫米特2√2/3界亦在ε→0不归零；三、分离依赖2q^9与q≥10^8特例，10^-4间隙松弛，原2q^6族宏观块未定，未涉秩二与更高秩分离；四、He(2026)与Christensen(1979)未核全文。
- **后续方向**：目标：确定全体有限维一般（含非赫米特）酉阵在原维U(n)且‖[E_I,E_U]‖≤ε→0下的全局双边对易MASA修复最坏常数C_MASA∈[√3/2,1]，判定其严小于1或可突破√3/2直至1；联系：发展能跨平坦块K控制块Gram约束X*UYK*+KY*U*X的新全秩下界以突破a+b≤1封顶，或超越赫米特中点与右Hadamard扭转建立一般酉阵原维修复；贡献：完整刻画有限维MASA条件期望在HS算子范数下的全局定量对易稳定性与高秩修复层级。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：在HS诱导算子范数下，任意正交换子预算的单边修复距离上确界为1。仿射族和双稀疏扭转族的异基双边最优距离均趋于√3/2；后者由二阶块修复达到极限，同一输入的共同基平方误差却始终大于3/4+10⁻⁴（充分大素数）。同一支撑尺度差既造成模长不对称，也控制Hadamard共轭后的负谱。
- **主要局限**：两族的渐近匹配不等于有限维精确最优，也不排除其他块大小同样渐近最优。原2q⁶维扭转族的宏观块行为未定；同基固定间隙不能抬高异基全局下界。扭转中点并非一般上界，赫米特插值也只在标量谱模型最优；一般原维双边常数仍未判定。
- **后续方向**：目标：确定全体有限维酉阵在交换子范数趋零时、允许任意原维异基对易修复的最坏距离极限；联系：用双稀疏族校准√3/2下界，检验能否用一般的块谱控制替代特定扭转构造；贡献：判定√3/2是否为全局常数，以及是否存在统一严格小于1的原维修复界。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.7
- **自然语言表述（中文）**：设 q 为素数，A₀ 为 q³ 阶仿射平面特征酉阵，F 为 q⁶ 阶归一化辛 Fourier 阵。令 N=2q⁹，W=diag(A₀⊗A₀⊗A₀,A₀⊗F)，H=H₂⊗I_{q⁹}，其中 H₂ 是归一化二阶 Hadamard 矩阵；置 U=WH、B=(I+iW)/√2、C=BH。记 E_X 为 X 的列基所定义的秩一 MASA 压缩，d(D,G)=max(‖E_I−E_D‖,‖E_U−E_G‖)，范数为 HS→HS 算子范数。任给 ε>0，对所有充分大的素数 q，U、B、C 为 N 阶酉阵，0<‖[E_I,E_U]‖≤ε，BᴴC=H、[E_B,E_C]=0，且 d(B,C)²≤3/4+ε。同阶任意酉阵 D、G 若满足 [E_D,E_G]=0，则 d(D,G)²≥3/4−ε，无块秩限制；任意同阶酉阵 D 还满足 d(D,D)²>3/4+10⁻⁴。因此该族不限块秩的对易修复最优距离趋于 √3/2，秩二方案渐近达到该值，而共同基修复保有固定间隙。
- **Informal Statement (English)**：For a prime q, let A₀ be the affine-plane character unitary of order q³ and F the normalized symplectic Fourier matrix of order q⁶. Set N=2q⁹, W=diag(A₀⊗A₀⊗A₀,A₀⊗F), H=H₂⊗I_{q⁹} with H₂ the normalized two-by-two Hadamard matrix, U=WH, B=(I+iW)/√2, and C=BH. Write E_X for rank-one MASA pinching in the column basis of X and d(D,G)=max(‖E_I−E_D‖,‖E_U−E_G‖), using the Hilbert–Schmidt induced operator norm. For every ε>0 and every sufficiently large prime q, U, B, and C are unitaries of order N, 0<‖[E_I,E_U]‖≤ε, BᴴC=H, [E_B,E_C]=0, and d(B,C)²≤3/4+ε. Every pair of unitaries D,G of order N with [E_D,E_G]=0 satisfies d(D,G)²≥3/4−ε, without a block-rank restriction, while every unitary D of order N satisfies d(D,D)²>3/4+10⁻⁴. Thus the unrestricted commuting repair infimum on this family tends to √3/2, attained asymptotically by the rank-two construction, with a fixed gap for common-basis repairs.
- **Lean 代码**：[D007_8_rank_two_all_rank_sharp_separation](./D007_8_rank_two_all_rank_sharp_separation/candidate.lean) — 0 sorry · rank_two_all_rank_sharp_separation
- **组合来源**：D-007.7 的秩二 Hadamard 扭转与共同基模长障碍，结合 D-007.3 的平坦块双区间下界；新张量族兼具共同基间隙、中心混合和 o(√N) 列 ℓ¹ 范数，在 r=q^(17/2) 拼接两个块秩区间。
- **内核验证**：Mathlib (v4.36.0) · `verify-result-90f673fa7c`
- **文献查重**：验真 Artifact 查询：(maximal abelian subalgebra OR conditional expectation OR diagonal pinching) AND (almost commuting OR commuting repair OR Hilbert-Schmidt operator norm) AND (affine plane unitary OR complex Hadamard OR all-rank lower bound OR rank-two repair)。OpenAlex 命中 0；arXiv 未检（UNKNOWN）。最近已核对的家族先例为 D-007.7 的秩二分离和 D-007.3 的仿射族尖锐常数。外部结构先例为 Popa (1983) 的正交 MASA 研究；He (2026) 全文未核（UNKNOWN）。零命中不证明无先例。 · ["maximal abelian subalgebra,conditional expectation,diagonal pinching", "almost commuting,commuting repair,Hilbert-Schmidt operator norm", "affine plane unitary,complex Hadamard,all-rank lower bound,rank-two repair"]

{'baseline': 'D-007.7 在 2q⁶ 维族上证明秩二修复严格优于共同基修复，但没有排除更高秩对易修复进一步降低误差。', 'delta': '在新 2q⁹ 维双稀疏扭转族上，任意对易对的统一下界与秩二上界匹配，且共同基平方误差仍有 10⁻⁴ 的固定间隙。本结果不判定父代原族的高秩值，也不判定一般酉阵的全局最坏常数。'}
