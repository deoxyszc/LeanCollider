# D-007.7 — 几乎对易 MASA 的原维秩二异基修复严格优于共同基修复

- **内部盲审**：v6 · D-007 + D-007.1 + D-007.2 + D-007.3 + D-007.4 + D-007.5 + D-007.6 + D-007.7 · Tier A · 8.4/10 · 可扩展性 9.0/10（High）

<!-- blind-review:start -->
### 学术评价（平均分，舍入前判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 8.7 | 8.7 | 8.0 | 8.6 | 8.545 | 9.0 | 8.7 |
| 质疑 | 8.3 | 8.3 | 7.6 | 7.9 | 8.100 | 8.7 | 8.2 |
| 技术 | 8.6 | 8.7 | 8.0 | 8.7 | 8.525 | 9.0 | 8.5 |

<details><summary>学术评语</summary>

- **核心贡献**：在HS诱导算子范数下，任意正交换子预算的单边修复跨维上确界为1；仿射族通过扩张混合与稀疏对偶覆盖全部公共块秩，双边渐近最优为√3/2。低相干下，近阈同基修复强制近反赫米特配对。2q⁶维仿射–傅里叶混合破坏该配对，却能将混合留在二维Hadamard块内，以交叉项行列绝对和≤1/q控制第二端，使同一几乎对易输入的同基与显式异基修复平方误差严格分居0.7501两侧。
- **主要局限**：混合族列ℓ¹范数与维数平方根同阶，原大块稀疏估计不再趋零，异基上界未证全秩最优。仅有赫米特阵乘Hadamard块的分解不能保证指定中点有效；赫米特插值也仅在标量谱模型内最优。据所附摘要，He（2026）处理非交换因子的cb交换子与近包含，arXiv:1911.07326处理相对隐私；两者全文均未独立核实。
- **后续方向**：目标：确定交换子预算趋零时，跨全部有限维酉阵、允许原维任意对易MASA对修复的最坏距离极限是否等于√3/2，若否求其精确值；联系：仿射族给出下界，二维块能绕开同基刚性，而一般高秩块缺乏统一控制；贡献：判明异基自由度能否普遍恢复仿射阈值，给出无需扩维的尖锐稳定性界。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线在HS算子范数下系统刻画了有限维MASA秩一压缩几乎对易修复的定量结构：在q³维仿射酉族上确立单边上确界精确为1，并经平坦复Hadamard块分解与r=q^(5/2)双区间衔接定出异基双边精确渐近常数√3/2；对交换子&lt;1/2的Hermitian酉阵给出自适应非对称插值一致&lt;1界；对一般平坦酉阵建立3/4+t定量反Hermitian刚性与模长非对称障碍；在2q⁶维U=WH族上经块差交叉项压制M_{H*WH}负谱，无扩维严格分离同基修复与秩二异基修复。
- **主要局限**：核心局限有四：其一，正向双边修复仍限于Hermitian酉阵及其满足M_{H*WH}负谱条件的Hadamard扭转（及极小算子范数邻域），一般非Hermitian酉阵原空间异基修复仍未解；其二，突破√3/2的模长非对称障碍仅限同基且被秩二异基绕过，而U=WH因Fourier半部列ℓ¹达Θ(√N)导致r=Ω(q²)高秩块异基下界未定；其三，同基分离间隙10⁻⁴非尖锐（需q≥10⁸），Hermitian标量插值在ε→0⁺趋于2√2/3偏松；其四，He(2026)等先例仅核摘要，全文存不确定性。
- **后续方向**：目标：确定全体有限维一般（非Hermitian）几乎对易酉阵（‖[E_I,E_U]‖≤ε→0）在原空间内异基对易MASA修复的全局渐近极小极大常数C_*∈[√3/2,1]，判定C_*&lt;1或存在异基修复严格超越√3/2乃至趋于1的反例族；联系：现有异基下界封顶于√3/2，U=WH虽在秩二下界匹配但高秩块因列ℓ¹=Θ(√N)失效，正向界限于Hermitian及特定Hadamard扭转；贡献：完成后将彻底解决一般有限维MASA条件期望在HS范数下的双边定量稳定性并刻画全局最坏常数。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：在HS诱导算子范数下，任意正交换子预算的单边跨维上确界为1；仿射族的异基双边渐近最优为√3/2，平坦块按秩分区匹配中点。低相干时，同基逼近近饱和强制全基近似单项配对中点和近反赫米特。仿射–Fourier混合族交换子非零且趋零；块差谱受控，使同一输入的原维秩二异基误差平方低于3/4+10⁻⁴，而所有同基误差平方均超过该值。
- **主要局限**：同基障碍不能下界任意异基对，混合族大块情形未封口，异基上界也未证总体最优。仅有赫米特阵乘秩二Hadamard的分解并不够：W=diag(1,−1)时指定中点的第二端误差可达1。一般酉阵原维内仍无统一小于1的界；赫米特插值仅在指定谱集合和标量族中最优。He预印本仅据所附摘要，全文边界未核实。
- **后续方向**：目标：确定交换子预算ε↓0时、跨全部有限维酉阵的原维异基双边修复距离上确界的极限，判定是√3/2、介于其与1之间、还是1；联系：仿射族提供下界，秩二分离表明必须处理非同基块，赫米特谱插值提供受限上界；贡献：补齐全体MASA对的尖锐稳定性结论，判明原维修复是否存在统一非平凡上界。

</details>
<!-- blind-review:end -->

- **父节点**：D-007.6
- **自然语言表述（中文）**：对每个素数 q≥10⁸，设 χ 为标准加性特征，A₀((x,y,r),(u,v,s))=q⁻¹1_{y+v=xu}χ(ru−sx)，A=A₀⊗A₀，F((x,y),(u,v))=q⁻³χ(x·v−y·u)，其中 F 的 x,y,u,v 为三维向量。令 W=diag(A,F)，H=[I I; I −I]/√2，U=WH，B=(I+iW)/√2，C=BH。记 E_X 为 X 列基的秩一 MASA 压缩，d(X,Y)=max(‖E_I−E_X‖,‖E_U−E_Y‖)，范数为 HS→HS 算子范数。U、B、C 均为 2q⁶ 阶酉阵，且 0<‖[E_I,E_U]‖≤1/√q。对每个同阶酉阵 D，d(D,D)²>3/4+10⁻⁴；但 BᴴC=H，[E_B,E_C]=0，且 d(B,C)²≤1−(1−1/√q)²/4<3/4+10⁻⁴。H 在各二维坐标对上为平坦 Hadamard 块，修复不需扩维。
- **Informal Statement (English)**：For each prime q≥10⁸, let χ be the standard additive character, A₀((x,y,r),(u,v,s))=q⁻¹1_{y+v=xu}χ(ru−sx), A=A₀⊗A₀, and F((x,y),(u,v))=q⁻³χ(x·v−y·u), with three-dimensional vectors in F. Set W=diag(A,F), H=[I I; I −I]/√2, U=WH, B=(I+iW)/√2, and C=BH. Write E_X for rank-one MASA pinching in the column basis of X and d(X,Y)=max(‖E_I−E_X‖,‖E_U−E_Y‖), using the operator norm induced by the Hilbert–Schmidt norm. Then U, B, and C are unitary of order 2q⁶ and 0<‖[E_I,E_U]‖≤1/√q. Every unitary D of that order satisfies d(D,D)²>3/4+10⁻⁴, whereas BᴴC=H, [E_B,E_C]=0, and d(B,C)²≤1−(1−1/√q)²/4<3/4+10⁻⁴. The relative basis change H consists of flat 2×2 Hadamard blocks; the repair stays in the original dimension.
- **Lean 代码**：[D007_7_rank_two_strict_repair_separation](./D007_7_rank_two_strict_repair_separation/candidate.lean) — 0 sorry · rank_two_strict_repair_separation, HelperRankTwo.rank_two_strict_repair_separation
- **组合来源**：D-007.6 的平坦行与稀疏列模长障碍，结合仿射酉阵张量平方、辛 Fourier 对合与秩二 Hadamard 和差通道。和通道利用中心化模平方混合，差通道利用 Re(A⊙conj F) 的绝对行列和 ≤1/q。
- **内核验证**：Mathlib (v4.36.0) · `verify-result-8884be4bd0`
- **文献查重**：验真 Artifact 查询：(maximal abelian subalgebra OR conditional expectation OR diagonal pinching) AND (almost commuting OR commuting repair OR Hilbert-Schmidt operator norm) AND (affine plane unitary OR complex Hadamard OR rank-two repair)。OpenAlex 命中 0，arXiv 未检（UNKNOWN），不能据此断言无先例。最近已核对的家族先例为 D-007.6 的显式同基间隙；D-007.3 的异基渐近分析针对未混合仿射酉族。He (2026) 全文未核（UNKNOWN）。 · ["maximal abelian subalgebra,conditional expectation,diagonal pinching", "almost commuting,commuting repair,Hilbert-Schmidt operator norm", "affine plane unitary,complex Hadamard,rank-two repair"]

{'baseline': 'D-007.6 在 2q³ 维显式仿射–Fourier 混合族上证明所有共同基修复超过 3/4+10⁻⁴ 的平方误差门槛，没有构造低于门槛的异基修复。', 'delta': '在新的 2q⁶ 维显式混合族上，对同一输入同时证明共同基下界和严格低于该门槛的原维秩二异基对易修复。此分离不判定一般酉阵的最坏修复常数，也不主张该族异基上界最优。'}
