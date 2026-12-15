# D-007.6 — 显式混合仿射-Fourier 几乎对易酉族的无条件同基严格间隙

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 + D-007.3 + D-007.4 + D-007.5 + D-007.6 · Tier A · 8.3/10 · 可扩展性 9.0/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.7 | 8.6 | 8.1 | 8.7 | 8.550 | 9.0 | 8.6 |
| 质疑 | 8.3 | 8.1 | 7.3 | 7.4 | 7.905 | 8.6 | 7.8 |
| 技术 | 8.7 | 8.6 | 8.2 | 8.5 | 8.540 | 9.0 | 8.5 |

<details><summary>学术评语</summary>

- **核心贡献**：HS诱导算子范数下，任意正交换子预算的单边修复上确界为1。仿射族以小块扩张混合、大块稀疏对偶匹配赫米特中点，异基最优值趋于√3/2。低相干酉阵的同基近等号迫使两端基经置换调相后有近反赫米特过渡阵。仿射与Fourier混合使平坦行对任意匹配列都有固定模长缺陷，交换子趋零而同基误差平方超过3/4+10⁻⁴。核对arXiv:1210.2579，其赫米特酉阵模平方对称性不给该逆推；He全文未核实。
- **主要局限**：混合族W=diag(A,F)H₀中，H₀由二阶Hadamard块组成。取置换R使AR赫米特，则H=diag(R,I)*H₀使WH*=diag(AR,F)模长对称。故同基的模长障碍不能直接排除异基近极值，但此消去也不保证相位相容或给出修复。混合族同基间隙无匹配上界，赫米特插值仅对受限标量族及谱集最优。
- **后续方向**：目标：确定交换子预算趋零时原维数全体有限维MASA对允许异基对易修复的最坏常数，判定是否严格超过√3/2、是否小于1；联系：从仿射族分秩估计和同基近等号刚性出发，控制公共块换基后的相位自由，并寻求一般酉阵的匹配上界；贡献：判明异基自由能否普遍绕过中点障碍，给出维数无关的尖锐修复极限。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线在HS算子范数下建立有限维MASA秩一压缩几乎对易稳定性的定量框架：在q^3维仿射平面酉族上定出单边上确界精确为1，并经平坦复Hadamard块分解与r=q^(5/2)双区间衔接将异基对易双边常数收紧至√3/2；对交换子&lt;1/2的赫米特酉阵经非对称插值给一致&lt;1上界；进一步对一般平坦酉阵建立同基3/4+t处的反赫米特中点刚性与模长非对称障碍，并以2q^3维混合仿射-Fourier酉族W_q在几乎对易类内无条件突破同基√3/2壁垒。He(2026)未核实。
- **主要局限**：核心局限有四：第一，讨论已证实对W_q=diag(A,F)H₀右乘秩2平坦块Hadamard阵H=diag(R,I)*H₀即得逐项模长完全对称（缺陷为0），结合有界块秩下近反赫米特对象变为P*QH*，模长非对称障碍本质仅限同基(r=1)，异基能否突破√3/2仍未解；第二，W_q平坦半部使列ℓ¹范数为Θ(√N)致仿射大块对偶界失效，且同基超额受限于1000Nt常数；第三，一致&lt;1上界仍限于零测度赫米特子类，一般非赫米特酉阵原空间无上界；第四，He(2026)未核实。
- **后续方向**：目标：确定全体有限维一般(含非赫米特)几乎对易MASA压缩对在原空间U(m)内允许异基对易修复(B≠C)时的全局最坏常数，判定其是否突破√3/2或严格小于1；联系：将同基反赫米特刚性升级为覆盖有界与无界秩平坦块的相位/上循环障碍（或构造对块Hadamard右乘不变的新模长非对称族），并探索一般酉阵原空间一致&lt;1修复机制；贡献：完成后将彻底收口有限维MASA条件期望在HS算子范数下的全局双边定量稳定性理论，厘清同基与异基极值是否分离。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：在HS诱导算子范数下，任意正交换子预算的单边跨维上确界为1；仿射族以小块扩张混合、大块稀疏对偶匹配赫米特中点，得允许异基的渐近最优值√3/2。一般平坦酉阵的同基近阈值修复强制近反赫米特中点；混合仿射–Fourier族使交换子趋零，而同基距离平方仍大于3/4+10⁻⁴。
- **主要局限**：混合间隙仅限同基；二阶平坦Hadamard块已能消去原混合族的模长非对称，但这并不构成异基修复。混合间隙没有匹配上界。赫米特谱隙插值仅在标量插值族与允许谱集上最优，不是赫米特子类的实际最坏常数，也不给一般酉阵原维上界。
- **后续方向**：目标：确定交换子预算趋零时，跨全体有限维酉阵、允许异基对易MASA修复的最坏常数，尤其判定是否等于√3/2及是否小于1；联系：仿射族给异基下界，混合族提高同基下界，二阶块消去模长缺陷提示异基近极值需相位敏感的块级分析；贡献：分清同基障碍与真正的双边对易修复障碍，并闭合原维定量问题。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.5
- **自然语言表述（中文）**：对每个素数 q，令 n = q³，N = 2n，取 ℤ_q³ 上的仿射平面酉阵 A 与三维归一化 Fourier 酉阵 F，显式构造 N × N 分块矩阵 W_q = 2^(-1/2) [A A; F -F]。证明：(1) W_q 为复酉矩阵（W_qᴴ W_q = I），且对任意独立行列置换 α, β ∈ S_N，其模长非对称缺陷满足无条件严格下界 ∑_{i,j} (|W_{α(i),β(j)}| − |W_{α(j),β(i)}|)² > N / 10（每一条平坦 Fourier 行与对应列精确贡献 1 − 1/√q > 1/5）；(2) 标准基与 W_q 列基对应的秩一 MASA 压缩算子在 Hilbert–Schmidt 算子范数下的交换子满足精确公式 ‖[E_I, E_{W_q}]‖ = √((1/(2q))(1 − 1/(2q))) ≤ 1/√q（中心化模平方 Gram 矩阵消去平坦半部并满足 MW² = (1/(2q)) MW）；(3) 对每个素数 q ≥ 10⁸ 与任意 N 阶复酉阵 B，均有 max(‖E_I − E_B‖, ‖E_{W_q} − E_B‖)² > 3/4 + 1/10000，从而在几乎对易 MASA 类内无条件严格突破 √3/2 同基修复壁垒。
- **Informal Statement (English)**：For every prime q, set n = q³ and N = 2n, let A be the q³ × q³ affine-plane unitary over (ℤ/qℤ)³ and F the explicit 3-coordinate normalized Fourier unitary over (ℤ/qℤ)³, and define the explicit N × N block matrix W_q = 2^(-1/2) [A A; F -F]. We prove unconditionally that: (1) W_q is unitary (W_qᴴ W_q = I), and for every pair of independent index permutations α, β ∈ S_N its entrywise modulus-asymmetry defect satisfies ∑_{i,j} (|(W_q)_{α(i),β(j)}| − |(W_q)_{α(j),β(i)}|)² > N / 10 (each of the N/2 flat Fourier rows contributes exactly 1 − 1/√q > 1/5); (2) the Hilbert–Schmidt operator-norm commutator of the rank-one MASA pinchings satisfies ‖[E_I, E_{W_q}]‖ = √((1/(2q))(1 − 1/(2q))) ≤ 1/√q, via the centered squared-modulus Gram identity MW² = (1/(2q)) MW whose flat block vanishes identically; and (3) for every prime q ≥ 10⁸ and every N × N complex unitary basis B, max(‖E_I − E_B‖, ‖E_{W_q} − E_B‖)² > 3/4 + 1/10000, unconditionally breaking the √3/2 common-basis repair barrier within the almost-commuting MASA class.
- **Lean 代码**：[D007_6_explicit_mixed_affine_fourier_common_basis_gap](./D007_6_explicit_mixed_affine_fourier_common_basis_gap/candidate.lean) — 0 sorry · mixed_affine_modulus_asymmetry, mixed_affine_common_basis_gap
- **组合来源**：D-007.5 (common-basis midpoint skew-Hermitian rigidity and modulus-asymmetry obstruction) + explicit block Hadamard mixing of the affine-plane unitary A with the 3D normalized Fourier unitary F + centered Gram quadratic identity for projection commutators
- **内核验证**：Mathlib (v4.36.0) · `verify-result-e1fa750f8a`
- **文献查重**：查询词：(MASA common basis pinching repair OR almost commuting conditional expectations OR Hilbert-Schmidt operator norm) AND (modulus asymmetry unistochastic OR affine plane Fourier Hadamard mixing OR common basis skew-Hermitian rigidity)；OpenAlex 命中 0 篇（arXiv 跳过）。最接近先例：本家族 D-007.5 的条件模长非对称障碍判据与 D-007.2 的仿射平面酉族，以及 O'Meara–Pereira (2012) 关于酉阵单项等价于对称/赫米特阵的障碍理论。 · ["MASA common basis pinching repair,almost commuting conditional expectations,Hilbert-Schmidt operator norm", "modulus asymmetry unistochastic,affine plane Fourier Hadamard mixing,common basis skew-Hermitian rigidity"]

{'baseline': 'D-007.5 建立了一般平坦酉阵在同基 3/4+t 附近的定量反赫米特刚性与模长非对称充分判据，但未在几乎对易（‖[E_I, E_U]‖ → 0）类内构造或证明任何满足前提的显式或概率见证族，因此在几乎对易 MASA 语境下仍属条件判据。', 'delta': '本成果显式构造 N=2q³ 维混合仿射-Fourier 酉族 W_q = 2^(-1/2)[A A; F -F]，无条件证明其酉性、‖[E_I, E_{W_q}]‖ ≤ 1/√q → 0 以及跨全体独立置换的模长非对称下界 > N/10，从而对全体素数 q ≥ 10⁸ 无条件确立同基双边修复距离平方严格大于 3/4 + 1/10000，首次在几乎对易类内突破 √3/2 壁垒。'}
