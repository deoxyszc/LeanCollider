# D-007.1 — Hermitian 中点酉矩阵对 MASA 压缩的双边对易修复上界与仿射平面族单双边严格分离

- **内部盲审**：v3 · D-007 + D-007.1 · Tier A · 7.1/10 · 可扩展性 6.5/10（Medium）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 7.3 | 7.2 | 7.3 | 7.2 | 7.255 | 6.5 | — |
| 质疑 | 7.2 | 6.8 | 6.5 | 6.5 | 6.835 | 6.2 | — |
| 技术 | 7.4 | 7.0 | 6.8 | 7.0 | 7.100 | 6.5 | — |

<details><summary>学术评语</summary>

- **核心贡献**：整线研究有限维MASA秩一压缩在HS范数下的对易稳定性。先在n=q³对仿射平面附加ℤ_q纤维与加性特征相位构造酉阵U_q，克服q²维单点相交的酉提升障碍，精确得去极化距离q^{-1/2}与交换子范数√(q-1)/q；借对易压缩二分律、碰撞匹配与ℓ₁稀疏，证双边下界→1/√2、单边跨维上确界精确为1。再对任意Hermitian酉阵W以B=(I+iW)/√2得精确双随机中点及双边上界√(1-((1-ρ)/2)²)&lt;1，借列对合在U_q族严格分离双边(≤√3/2)与单边(→1)。
- **主要局限**：主要局限：一、双边修复留[1/√2,√3/2]间隙；在ker(M_{W_q})上整个span{I,W_q}酉族均卡在√3/2，而n=2实旋转表明重合对本身并非受限于√3/2，同时现有下界两支均在2d²&lt;1处饱和；二、上界强依赖W可Hermitian化，对不可Hermitian化的非对称稀疏酉扩张子完全失效，全局双边上确界是否小于1仍开放；三、限于MASA与HS范数，未覆盖一般子代数或cb范数；四、Zenodo预印本(10.5281/zenodo.24699547)未能核实，检索不证首创。
- **后续方向**：可验证的后续方向：1）在U_q族上跳出span{I,W_q}线性族，探索非线性相干重合对或非重合对易MASA对以压低√3/2，或超越2d²&lt;1唯一主元匹配以抬高1/√2下界；2）构造不可经置换/调相Hermitian化的非对称稀疏双随机酉扩张子，判别一般几乎对易MASA对的全局双边修复上确界是否严格小于1；3）将稀疏酉扩张与平坦桥ℓ₁障碍推广至非素数立方维、一般有限维条件期望及cb/Schatten p→p范数。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线刻画有限维MASA秩一压缩在HS→HS范数下的对易修复稳定性：(1)在n=q^3构造仿射平面加ℤ_q纤维与加性特征相位酉阵U_q，克服原始仿射平面单点相交的酉提升障碍，精确得去极化距离q^{-1/2}与交换子范数√(q-1)/q；(2)借平坦与公共无迹向量二分及碰撞匹配-ℓ₁/ℓ∞对偶封死MUB支，证双边下界→1/√2、单边上确界精确为1；(3)对Hermitian酉阵以B=(I+iW)/√2得双边上界&lt;1，在U_q上压至√3/2+ε。未见直接覆盖，Zenodo先例未核实。
- **主要局限**：主要局限与机制边界：(1)精确对易二分律可由交子代数维数直接推出，单边上界≤1由C=I平凡成立，中点上界属(E_B,E_B)配Halmos主夹角的短论证；(2)中点上界严格依赖W*=W与特设列对合，对一般非Hermitian酉阵失效；(3)在U_q族上双边仍留[1/√2,√3/2]间隙：整个线性族span{I,W_q}在M_{W_q}核上固有≥√3/2（尽管n=2实旋转可破），而下界平坦支受限于2d²&lt;1唯一主元匹配；(4)先例10.5281/zenodo.24699547未独立核实。
- **后续方向**：可验证的后续方向：(1)收窄[1/√2,√3/2]间隙：向上需跳出span{I,W_q}探索非线性相干构造或非重合对易对(E_B,E_C)，向下需超越2d²&lt;1的唯一主元匹配机制；(2)构造不可Hermitian化的非对称稀疏双随机酉扩张子，检验一般非Hermitian情形下全局双边修复上确界是否严格小于1（难点在于平方根等构造失去中点恒等式）；(3)将稀疏酉扩张与平坦分支障碍迁移至cb范数或一般条件期望。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：整线刻画有限维HS→HS范数下几乎对易MASA秩一压缩的修复障碍与分离。下界：在q²仿射平面上附加ℤ_q纤维克服单点相交酉提升障碍，构造n=q³加性特征酉阵U_q，精确得‖E_I E_{U_q}-D‖=q^{-1/2}、‖[E_I,E_{U_q}]‖=√(q-1)/q；由交子代数二分律、碰撞匹配、调相内积与ℓ_1稀疏证双边下界→1/√2，单边上确界精确为1。上界：对Hermitian酉阵W由B=(I+iW)/√2得双随机中点及双边界&lt;1，列对合使U_q≤√3/2+ε，与单边分离。
- **主要局限**：主要限制：1）双边留[1/√2,√3/2]结构间隙：对任意酉组合αI+βW_q，因M_{W_q}核非空必卡在≥√3/2；而现有下界两支均在2d²=1处饱和；2）上界强依赖W*=W，对不可Hermitian化的非对称稀疏酉扩展子失效，仅证U_q族分离，非全局双边极值；3）仅限HS→HS范数，无法与cb或钻石范数下非交换因子障碍（如He预印本，其Zenodo记录未核实）直接比较；4）二分律与中点代数步骤较初等，反例限于n=q³。
- **后续方向**：可验证的后续方向：1）在U_q上跳出span{I,W_q}（非线性相干构造或非重合对易对）或超越2d²&lt;1主元匹配阈值，以收窄[1/√2,√3/2]间隙；2）构造非对称不可Hermitian化稀疏酉扩展子，检验一般几乎对易MASA对的全局双边上确界是否小于1（核心阻碍是失去W²=I与对角实数性后中点恒等式失效）；3）将平坦分支ℓ_1障碍推广至cb或Schatten p→p范数。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：对任意有限维非空指标集上的 Hermitian 酉矩阵 W（即满足 W*=W 且 W*W=I 的复矩阵），记 E_A 为在酉矩阵 A 列基下仅保留对角元的秩一矩阵压缩（极大交换子代数 MASA 的保迹条件期望），D 为完全去极化通道（把矩阵映为迹平均乘单位阵）。若去中心乘积的 Hilbert-Schmidt 算子范数满足 ‖(E_I-D)(E_W-D)‖ ≤ ρ < 1，则显式中点酉矩阵 B = (I + iW)/√2 仍为酉矩阵，其与两端生成的逐项模平方双随机矩阵同时满足精确中点恒等式 M_B = M_{W*B} = (I + M_W)/2，从而将 (E_B, E_B) 构成精确对易的秩一压缩修复对，且双边修复距离满足 max(‖E_I - E_B‖, ‖E_W - E_B‖) ≤ √(1 - ((1-ρ)/2)²) < 1。进一步，对 D-007 中的素数维 n=q^3 仿射平面字符相位酉矩阵 U_q，施加保持压缩通道不变的列对合 (m,b,k) ↦ (m,-b,-k) 可将其变为 Hermitian 酉矩阵 W_q（E_{W_q} = E_{U_q}），由此得到显式对易修复 (E_{B_q}, E_{B_q})，其双边距离满足 ≤ √(1 - ((1-q^{-1/2})/2)²) < 1，且对任意 ε > 0 及充分大素数 q 不超过 √3/2 + ε ≈ 0.866，与 D-007 中同一族的单边修复距离趋于 1 形成严格分离。
- **Informal Statement (English)**：For any finite nonempty index set and any Hermitian unitary matrix W (W* = W, W*W = I), let E_A denote the rank-one pinching (trace-preserving conditional expectation onto the maximal abelian *-subalgebra diagonal in the columns of A) and D the complete depolarizing channel (mapping a matrix to its normalized trace times the identity). Whenever the centered product satisfies ‖(E_I - D)(E_W - D)‖_{HS→HS} ≤ ρ < 1, the explicit midpoint unitary B = (I + iW)/√2 is unitary and satisfies the simultaneous entrywise squared-modulus overlap identities M_B = M_{W*B} = (I + M_W)/2 (where (M_X)_{ij} = |X_{ij}|^2), upgrading via two-sided Hilbert-space projection frame bounds to the strictly sub-unit commuting repair estimate max(‖E_I - E_B‖, ‖E_W - E_B‖) ≤ √(1 - ((1-ρ)/2)²) < 1. Specializing to D-007's prime affine-plane character-phase unitary U_q on F_q^3, permuting columns by the involution (m,b,k) ↦ (m,-b,-k) produces a Hermitian unitary W_q with E_{W_q} = E_{U_q}, yielding an explicit commuting repair (E_{B_q}, E_{B_q}) with two-sided distance ≤ √(1 - ((1 - q^{-1/2})/2)²) < 1 and eventually ≤ √3/2 + ε for every ε > 0—strictly separating two-sided commuting MASA repair (∈ [1/√2, √3/2]) from fixed-endpoint one-sided repair (→ 1) on the exact same family.
- **Lean 代码**：[D007_1_hermitian_midpoint_masa_repair](./D007_1_hermitian_midpoint_masa_repair/candidate.lean) — 0 sorry · hermitian_midpoint_repair, affine_two_sided_midpoint_bound, affine_midpoint_eventually_le, HelperMidpoint.hermitian_midpoint_repair, HelperMidpoint.affine_two_sided_midpoint_bound, HelperMidpoint.affine_midpoint_eventually_le
- **组合来源**：D-007 (paperlib:Analysis/Matrix/MatrixPinching/Pinching.lean × openai-math:NumberTheory/DukePrimeDegree/Dynamics/BlockMatrixProjection.lean) + Hermitian midpoint unistochastic bridge & affine-plane column involution
- **内核验证**：Mathlib (v4.36.0) · `verify-result-6433b34d95`
- **文献查重**：OpenAlex 查重查询词：("Hermitian unitary unistochastic midpoint" OR "midpoint unitary overlap matrix") AND ("MASA rank-one pinching commuting repair Hilbert-Schmidt" OR "conditional expectation commuting approximation Hilbert-Schmidt") AND ("quasiorthogonality relative privacy" OR "affine plane unitary pinching")，命中 0 篇（arXiv 跳过）；基线三组命中 14/1/3 篇。已核查最接近先例：Zixuan He (DOI: 10.5281/zenodo.24699547，非交换因子 cb 范数与近包含障碍)、Kribs 等 (arXiv:1911.07326，近似准正交与相对隐私)、arXiv:1210.2579 (H-unistochastic 矩阵凸包) 及 Halmos 两投影理论 (arXiv:1705.08937)，并已明确区别 arXiv:2603.08702 §6.3、2504.18741、2609.38206，不宣称首个一般条件期望反例或全局双边极值。 · ["Hermitian unitary unistochastic midpoint,midpoint unitary overlap matrix", "MASA rank-one pinching commuting repair Hilbert-Schmidt,conditional expectation commuting approximation Hilbert-Schmidt", "quasiorthogonality relative privacy,affine plane unitary pinching"]

| 维度 / 结论 | 最接近先例原文 | 本代 (D-007.1) 新增内容与区别 |
| :--- | :--- | :--- |
| **一般条件期望双边障碍与范数设定** | Zixuan He ([DOI: 10.5281/zenodo.24699547](https://doi.org/10.5281/zenodo.24699547)) 在非交换矩阵因子设定下给出交换子 cb 范数与双向近包含障碍。 | 限定在有限维极大交换子代数（MASA）秩一压缩与 HS→HS 算子范数，且方向互补：证明 Hermitian 酉矩阵必允许显式严格小于 1 的双边对易修复 $f(\rho)=\sqrt{1-((1-\rho)/2)^2}$；不宣称首个一般条件期望反例。 |
| **H-unistochastic 矩阵与双随机中点** | [arXiv:1210.2579](https://ar5iv.labs.arxiv.org/html/1210.2579) 研究由 Hermitian 酉矩阵生成的 $H$-unistochastic 矩阵凸包与对称双随机矩阵的几何包含关系。 | 证明对任意 Hermitian 酉矩阵 $W$，单一显式酉矩阵 $B=(I+iW)/\sqrt{2}$ 同时实现与 $I$ 和 $W$ 的精确双随机中点 $M_B=M_{W^*B}=(I+M_W)/2$，并由此导出 MASA 压缩算子范数下的双边修复上界。 |
| **近似准正交与相对隐私** | Kribs、Levick、Nelson、Pereira、Rahaman ([arXiv:1911.07326](https://arxiv.org/html/1911.07326v1)) 建立算子代数近似准正交与条件期望相对隐私的等价刻画，未构造对易 MASA 压缩修复上界。 | 在 D-007 仿射平面族 $U_q$（满足 $\|E_I E_{U_q}-\mathcal{D}\|=q^{-1/2}$）上通过保持 $E_{U_q}$ 不变的列对合 $(m,b,k)\mapsto(m,-b,-k)$ 实现 Hermitian 化，将双边修复距离压入 $[1/\sqrt{2},\sqrt{3}/2]$，与单边精确上确界 $1$ 严格分离。 |
| **两正交投影差范数界** | Halmos 两投影定理（参见 [arXiv:1705.08937](https://arxiv.org/abs/1705.08937v2) 综述）通过子空间主夹角刻画无约束正交投影差范数。 | 将全值域双边框架下界 $c\|Pv\|\le\|QPv\|,\ c\|Qv\|\le\|PQv\|$ 直接转化为 $\|P-Q\|\le\sqrt{1-c^2}$ 并与 $M_B=(I+M_W)/2$ 桥接，得到保持秩一 MASA 压缩结构的显式对易修复上界。 |
