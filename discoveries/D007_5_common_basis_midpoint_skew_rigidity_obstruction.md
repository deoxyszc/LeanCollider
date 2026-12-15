# D-007.5 — 同基 MASA 压缩在 √3/2 附近的定量中点刚性与模长非对称超越障碍

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 + D-007.3 + D-007.4 + D-007.5 · Tier A · 7.8/10 · 可扩展性 8.6/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.2 | 8.1 | 7.5 | 7.6 | 7.940 | 8.7 | 7.8 |
| 质疑 | 7.8 | 7.6 | 7.0 | 7.7 | 7.565 | 8.6 | 8.0 |
| 技术 | 8.2 | 8.0 | 7.5 | 7.5 | 7.895 | 8.6 | 7.5 |

<details><summary>学术评语</summary>

- **核心贡献**：整线在HS算子范数下建立有限维MASA秩一压缩几乎对易稳定性的定量框架：一在q³维仿射平面酉族U_q证单边修复上确界为1；二对U_q确立异基对易对(B,C)渐近最优常数√3/2（平坦Hadamard块与r=q^(5/2)双区间界匹配中点上界）；三对交换子&lt;1/2赫米特酉阵给非对称插值一致&lt;1上界；四对一般平坦酉阵证同基3/4+t处经行碰撞满射与Gram恒等式强制近似反赫米特刚性，导出模长非对称障碍。He(2026)未核实。
- **主要局限**：核心局限有四：其一，同基与异基在交换子为0处即已分离（复Hadamard阵异基修复距离为0而同基仍受相位反赫米特障碍），且B≠C时不仅Gram恒等式消失，连单峰提取与双置换配对都因B、C解耦而失效，本代未推进异基全局常数；其二，虽Haar随机酉阵泛型满足前提，但文内未证任何满足近似对易的显式或概率见证，近似对易类内仅属条件判据；其三，常数偏松（需n≥10¹²、1000nt）且赫米特界极限2√2/3偏松；其四，He(2026)未核实。
- **后续方向**：目标：确定全体有限维一般（非赫米特）酉阵在‖[E_I,E_U]‖≤ε→0下允许异基对易MASA压缩对(E_B,E_C)的全局双边修复常数，判定其等于√3/2、介于(√3/2,1)还是等于1；联系：承接已证仿射族异基平坦Hadamard块双区间分析与一般平坦酉阵同基反赫米特刚性，补足近似对易非对称见证并攻克r&gt;1双线性分块Hadamard约束；贡献：完整刻画有限维MASA条件期望在HS算子范数下的双边定量稳定性并阐明同基与异基修复是否本质分离。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线在有限维MASA秩一压缩的HS算子范数框架下建立四项递进结果：一是在q³维仿射平面酉族上否定维数无关对易稳定性，并定出单边修复上确界精确为1；二是借平坦复Hadamard块分解与r=q^(5/2)双区间衔接，证得该族异基对易修复渐近最优常数精确为√3/2；三是对交换子&lt;1/2的赫米特酉阵以非对称插值给出一致&lt;1上界及谱隙极小极大权重；四是对一般平坦酉阵(|U_ij|≤t²)证得同基逼近3/4+t必强制双置换单项配对中点与近似反赫米特条件‖V+V*‖_F²≤1000nt，既包含复Hadamard阵的相位上循环障碍，也导出模长非对称判据。He(2026)未核实全文。
- **主要局限**：核心局限有四：其一，最新刚性仅覆盖同基修复(B=C)且需|U_ij|≤t²(t≤10⁻³强制n≥10¹²)，文内未证任何同时满足近似对易与模长非对称的显式或概率见证，故在近似对易类内仅属条件判据；其二，复Hadamard阵满足‖[E_I,E_H]‖=0且异基修复距离为0，说明同基刚性与异基对易稳定性在ε=0即已解耦，且在B≠C下连单峰提取、双置换配对与Gram恒等式均不迁移；其三，异基√3/2下界限于仿射平面族，一致&lt;1上界限于零测度赫米特子类且ε→0⁺仅达2√2/3；其四，He(2026)与Christensen(1979)未核全文，先例边界存不确定性。
- **后续方向**：目标：在近似对易平坦酉阵类内给出已证的显式或概率非对称见证族，并将同基刚性推进至异基对易MASA压缩对(E_B,E_C)，判定一般酉阵在原空间U(m)内HS算子范数双边修复全局极小极大常数C_*是否严格大于√3/2（乃至达1）或一致小于1；联系：衔接仿射族异基平坦块√3/2下界、赫米特子类非对称插值与一般平坦酉阵的同基反赫米特刚性；贡献：完成后将彻底解决有限维一般MASA条件期望定量对易稳定性问题，明确块秩r&gt;1的异基对易对能否绕过非赫米特障碍。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：整线在有限维MASA秩一压缩HS算子范数下给出四项已证结果：1)q³维仿射平面酉族单边修复上确界精确为1；2)由(MM^T)M=M提取平坦复Hadamard块并在r=q^(5/2)衔接扩张混合与ℓ^∞/ℓ¹对偶界，定出该族异基对易双边渐近最优常数√3/2；3)交换子&lt;1/2的赫米特酉阵经非对称插值具一致&lt;1上界；4)去赫米特与交换子假设，证一般平坦酉阵(|U_ij|≤t²)同基逼近3/4+t强制行碰撞双置换满射与Gram近似反赫米特刚性，得模长非对称障碍突破√3/2。He(2026)未核实。
- **主要局限**：核心局限有四：1)同基与异基在ε=0即已分离(复Hadamard阵满足‖[E_I,E_H]‖=0且异基距离为0)，且B≠C时单列ℓ⁴下界不再强制单峰提取或双置换配对，Gram恒等式彻底失效，最新刚性仅封口同基r=1分支；2)模长非对称前提虽对Haar随机酉阵泛型成立，但文内未证任何显式或概率近似对易见证族，故在近似对易类内属条件判据而非无条件分离定理；3)常数偏松(t≤10⁻³、1000nt、n≥10¹²)；4)异基下界限仿射族，赫米特插值限零测度子类；He(2026)未核实。
- **后续方向**：目标：为模长非对称平坦条件补证显式或概率近似对易酉阵族，并判定一般非赫米特平坦酉阵在块秩r&gt;1的异基对易MASA压缩对(E_B,E_C)下能否绕过√3/2，确定全体有限维酉阵在HS算子范数下的全局双边对易修复常数；联系：以现有同基ℓ⁴碰撞刚性与仿射族平坦复Hadamard块分解为起点，发展处理双线性约束B^H C=⊕H_{r_m}的新方法；贡献：补齐非赫米特酉阵的显式见证与异基边界，形成有限维MASA几乎对易稳定性的完整定量刻画。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.4
- **自然语言表述（中文）**：设 ι 为任意有限非空指标集（n = |ι|），U, B ∈ U(ι) 为复酉矩阵，0 < t ≤ 1/1000，且 U 满足平坦性条件 ∀i,j, |U_{ij}| ≤ t²（无需任何赫米特或交换子假设）。若标准基与 U 列基对应的秩一 MASA 压缩算子 E_I, E_U 被同一酉基压缩算子 E_B 在 Hilbert–Schmidt 算子范数下同时逼近至 max(‖E_I − E_B‖, ‖E_U − E_B‖)² ≤ 3/4 + t，则必然存在置换 α, β ∈ S_ι 与单位模相位 a, b : ι → ℂ，令单项酉阵 P 的第 k 列为 a_k e_{α(k)}、Q 的第 k 列为 b_k U_{:,β(k)}，使得：(1) B 的每一列均在平方 ℓ² 误差 40t 内逼近中点 (P_{:,k} + Q_{:,k})/√2；(2) 单项共轭矩阵 V = Pᴴ Q 在 Frobenius 范数下近似反赫米特，满足 ‖V + Vᴴ‖_F² ≤ 1000 n t。由此直接推出模长非对称障碍定理：在相同的平坦性条件下，若对一切置换对 (α, β) 均有 entrywise 模长非对称缺陷 ∑_{i,j} (|U_{α(i),β(j)}| − |U_{α(j),β(i)}|)² > 1000 n t，则对任意酉矩阵 B 均有 max(‖E_I − E_B‖, ‖E_U − E_B‖)² > 3/4 + t（从而在同基修复下严格突破 √3/2 阈值）。
- **Informal Statement (English)**：Let ι be any finite nonempty index set of cardinality n = |ι|, let U, B be n × n complex unitary matrices with 0 < t ≤ 1/1000 and entrywise flatness |U_{ij}| ≤ t² for all i, j (with no Hermitian or commutator assumption). If a single unitary basis B simultaneously approximates the canonical and rotated rank-one MASA pinching operators E_I and E_U in Hilbert–Schmidt operator norm within max(‖E_I − E_B‖, ‖E_U − E_B‖)² ≤ 3/4 + t, then there exist permutations α, β ∈ S_ι and unit-modulus phases a, b : ι → ℂ such that, setting P_{ik} = δ_{i,α(k)} a_k and Q_{ik} = b_k U_{i,β(k)}, (1) every column of B lies within squared ℓ² distance 40t of the midpoint (P_{:,k} + Q_{:,k})/√2, and (2) the monomially conjugate unitary V = Pᴴ Q is quantitatively almost skew-Hermitian in Frobenius norm: ‖V + Vᴴ‖_F² ≤ 1000 n t. Consequently, if for every pair of permutations (α, β) the squared entrywise modulus-asymmetry defect ∑_{i,j} (|U_{α(i),β(j)}| − |U_{α(j),β(i)}|)² strictly exceeds 1000 n t, then every unitary basis B satisfies max(‖E_I − E_B‖, ‖E_U − E_B‖)² > 3/4 + t, strictly separating non-Hermitian flat unitaries beyond the √3/2 common-basis threshold.
- **Lean 代码**：[D007_5_common_basis_midpoint_skew_rigidity_obstruction](./D007_5_common_basis_midpoint_skew_rigidity_obstruction/candidate.lean) — 0 sorry · common_basis_skew_rigidity, common_basis_gap_of_modulus_asymmetry
- **组合来源**：D-007.4 (Hermitian commutator pinching repair) + bidirectional 4th-moment collision bounds from HS pinching operator norm + balanced midpoint Gram-defect skew-Hermitian rigidity
- **内核验证**：Mathlib (v4.36.0) · `verify-result-c64aba1993`
- **文献查重**：查询词：(MASA common basis pinching midpoint rigidity OR conditional expectation Hilbert-Schmidt operator norm OR monomial skew Hermitian approximation) AND (collision entropy uncertainty near equality OR symmetric unistochastic obstruction OR O'Meara Pereira) AND (almost commuting MASA bilateral repair OR unitary modulus asymmetry obstruction OR bistochastic permutation symmetry)；OpenAlex 命中 0 篇（arXiv 跳过）。最接近先例：O'Meara–Pereira (2012) 关于酉阵与对称/赫米特阵的单项等价障碍，以及本家族 D-007.2/D-007.4 在仿射平面族与赫米特子类上的 √3/2 同基极小极大常数与非对称插值界。 · ["MASA common basis pinching midpoint rigidity,conditional expectation Hilbert-Schmidt operator norm,monomial skew Hermitian approximation", "collision entropy uncertainty near equality,symmetric unistochastic obstruction,O'Meara Pereira", "almost commuting MASA bilateral repair,unitary modulus asymmetry obstruction,bistochastic permutation symmetry"]

{'baseline': 'D-007.4 仅在赫米特酉阵子类（Wᴴ = W）上利用交换子谱隙给出非对称插值一致 < 1 上界；D-007.2/D-007.3 在仿射平面族上确立 √3/2 渐近下界但内在封顶于 √3/2，无法判定一般非赫米特酉阵能否在同基修复下突破 √3/2。', 'delta': '本成果在完全去掉赫米特与交换子假设的一般平坦酉阵上，证明接近同基 √3/2 阈值必然强制 B 逼近单项配对中点且 V = Pᴴ Q 近似反赫米特，并由此得到首次严格突破 3/4 + t 的一般模长非对称障碍。'}
