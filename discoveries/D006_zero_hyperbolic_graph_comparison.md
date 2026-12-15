# D-006 — 零双曲空间的图比较：四点三叉树测试、连通块融合障碍与五类图的完整刻画

- **内部盲审**：v3 · D-006 · Tier A · 7.4/10 · 可扩展性 6.2/10（Medium）

<!-- blind-review:start -->
### 学术评价（中位数，舍入后判级）

| 评审 | 原创性 | 数学深度 | 简洁普适 | 尖锐复用 | 加权分 | 可扩展性 | 突破难度 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 学术 | 7.3 | 6.9 | 7.9 | 7.8 | 7.375 | 6.2 | — |
| 质疑 | 6.9 | 6.6 | 7.6 | 7.4 | 7.025 | 6.2 | — |
| 技术 | 7.3 | 7.2 | 7.9 | 7.8 | 7.465 | 6.2 | — |

<details><summary>学术评语</summary>

- **核心贡献**：对有限非空连通简单图建立五重等价：一切零双曲伪度量空间成立比较、有限ℓ2乘积成立、固定四点单位三叉树成立、不含T_3融合子式、恰属五类（平凡多路图、圈C_n、K_m∨C_4、K_2⊔K_{1,m}补图、八面体O_3）。A/B/E类已有LP(2023,2025)与Toyoda(2023)先例，C类由1D C_4配McShane延拓推出；核心增量在“允许C_4仅排T_3”的融合子式图论穷尽、四点万有检验、D类(m≥3)二维射线构造及统一1D/2D界。检索未见完整覆盖（不证首创）。
- **主要局限**：框架与A/B/E正例均承袭已有文献，C类几何构造不超出经典一维McShane–Whitney延拓，真正不可替代的几何新构造仅为D类(m≥3)；整线虽完成了非平凡的图论穷尽，但最短论证仍属初等有限图结构分析与平面几何，未引入新分析机制。最核心的范围局限在于结果严格限于零双曲伪度量空间及其有限ℓ2乘积，对一般测地CAT(0)空间上的C类、D类与O_3均无直接迁移机制。此外文献核查受公开片段所限，不排除未检出先例。
- **后续方向**：零双曲分类本身已收口（且非连通图可逐分支拉开推广），但因单位三叉树可等距嵌入测地CAT(0)树，五类已锁定一切CAT(0)候选连通图。后续可检验方向包括：判定K_1∨C_4与D(m=2)（居O_3融合子式之下，且对角线交点锁死构型在CAT(0)上恒有解）以及不能由O_3导出且失去1D McShane延拓的K_m∨C_4(m≥2)、D(m≥3)在一般CAT(0)空间上的成立性；对偶刻画无C_4融合子式的CBB(0)比较图。主要阻碍是CAT(0)缺乏树结构工具。

</details>

<details><summary>质疑评语</summary>

- **核心贡献**：整线对有限非空连通简单图建立五重等价：零双曲伪度量空间比较、其有限ℓ₂乘积比较、四点单位三叉树比较、无三叉图融合子式及落入五类图族（平凡多路图、圈图、K_m∨C_4、K_2⊔K_{1,m}补图、八面体O_3），且可逐分支推广至非连通图。实质增量为允许四圈仅排三叉障碍的图论穷尽分类、D类（m≥3）的二维分段线性射线嵌入（满足星形中心m条非边下界）、C类一维McShane延拓及四点树普适检测。公开检索未见相同完整分类，但不作首创保证。
- **主要局限**：五类中A、B、E及融合单调性与ℓ₂乘积封闭性均由先例覆盖（Lebedeva–Petrunin 2023/2025；有限零双曲嵌入实树配Reshetnyak/Toyoda主化即得长圈），C类在四点条件给出C_4一维像后由经典McShane延拓一步推出。真正新增的五类图分类与D类（m≥3）射线构造在最短可信证明上仍属初等有限图分析与平面折线几何，未引入新分析机制。实质范围限制在于结论限于零双曲空间及其有限ℓ₂乘积，未解决一般测地CAT(0)空间上的O_3、C类（m≥2）或D类（m≥3）比较。
- **后续方向**：因四点单位三叉树可等距嵌入测地CAT(0)树，本分类将一切测地CAT(0)空间可能满足的连通图比较锁定在五类内。其中K_1∨C_4与D类（m=2）居于O_3融合子式之下且经典锁死构型不产生反例，而K_m∨C_4（m≥2）与D类（m≥3）既不能由O_3导出又在一般CAT(0)下失去一维McShane延拓，构成具体可检验的中间目标；另可研究对偶的无C_4融合子式图分类（对应CBB(0)空间）。主要阻碍在于现有构造强依赖树结构与四点条件，缺乏向一般CAT(0)的迁移机制。

</details>

<details><summary>技术评语</summary>

- **核心贡献**：对有限非空连通简单图建立五重等价：对所有零双曲伪度量空间成立比较、对其有限l2乘积成立、仅对四点单位三叉树成立、无三叉图融合子式、落入五类(A多路图、B长圈、C族K_m∨C_4、D补图族、E八面体O_3)。全部证明闭合且量词边界严密：图论侧完成允许C_4仅排T_3的穷尽分类，几何侧以1D Lipschitz延拓处理C类、以2D分段线性射线处理任意m≥2的D类；单空间嵌入维数均不超过2。核查LP(2023/2025)与Toyoda(2023)公开文本未见相同完整分类，但检索有限不作首创保证。
- **主要局限**：五类中A(多路图)、B(长圈主化)与E(树及乘积上O_3)已被LP(2023/2025)与Toyoda(2023)覆盖，C类可由零双曲下C_4一维像配McShane延拓直接推出，且m=1的C类与m=2的D类均为O_3融合子式；几何侧不可替代的新构造仅m≥3的D类，O_k(k≥4)与K_1∨O_3负例仅为T_3障碍推论。最短论证总体属初等有限图结构分析与平面几何，未引入新分析工具；空间严格限于零双曲空间及其有限l2乘积，未解决一般测地CAT(0)空间上的O_3及C/D类比较问题。
- **后续方向**：因四点单位三叉树可等距嵌入测地CAT(0)度量树，本分类将一切对测地CAT(0)空间成立比较的连通图锁在五类之内：m=1的K_1∨C_4与m=2的D类居于O_3融合子式之下，其反例将直接否定O_3比较；而m≥2的C类与m≥3的D类既无法由O_3导出，又在一般CAT(0)下失去一维McShane延拓，构成与O_3并列的非平凡检验对象。此外可将融合子式穷尽法迁移至对偶情形，刻画不含C_4融合子式的连通图类以研究非负曲率比较。主要阻碍是CAT(0)缺乏树嵌入与四点条件工具。

</details>
<!-- blind-review:end -->

- **自然语言表述（中文）**：给有限非空连通简单图的每个顶点指定空间中的一点，允许重复。若总能把这些点重新放到欧氏空间，使每条边不变长、每对不相邻顶点的距离不变短，就称该空间满足这张图的比较条件。对所有零双曲伪度量空间（满足树的四点条件）都成立，等价于对它们的所有有限 ℓ₂ 乘积都成立，也等价于只在一个中心、三条单位枝的四点树上成立。恰好是不能通过连通块融合得到三叉图的图通过此测试，且它们恰好落在下列五类中。
- **Informal Statement (English)**：Label the vertices of a finite nonempty connected simple graph by points, allowing repetitions. Graph comparison asks for a Euclidean configuration in which edges do not lengthen and nonedges do not shorten. Validity for every zero-hyperbolic pseudometric space is equivalent to validity for all finite ℓ₂ products of such spaces, to validity on the single four-point unit tripod, to exclusion of a connected-block tripod fusion minor, and to membership in the five families below.
- **Lean 代码**：[D006_zero_hyperbolic_graph_comparison](./D006_zero_hyperbolic_graph_comparison/candidate.lean) — 0 sorry · meetsComparison_of_cycleGraph, meetsComparison_of_isCycleGraph, meetsComparison_of_inFiveClasses, inFiveClasses_of_no_minors, no_tripod_minor_iff_five_classes, unit_tripod_iff_five_classes, five_way_except_long_cycles, complete_five_way_equivalence, zeroHyperbolic_iff_kmJoinC4_1D, octahedron_sharp_threshold
- **组合来源**：UltrametricTree × GeodesicConvex × GraphComparison/Alexandrov × Rectangle/Multi/Radial；历史抽卡 seed 1370520645，第 2 张，分支 b1。原运行中断后独立补全证明与复核。
- **内核验证**：Lean 4.36.0 / Mathlib, clean build (15 helpers + entry) · `local-d006-861a88e57808`
- **文献查重**：OpenAlex 三组同义词交集 3 条，最近者为 Lebedeva–Petrunin《Trees meet octahedron comparison》。另核查下列原文；未找到相同完整分类，不构成优先权保证。 · ["graph comparison,octahedron comparison,cycle comparison", "0-hyperbolic,metric tree,four-point condition", "tripod,Alexandrov,Reshetnyak majorization"]

## 分类范围与先例对照

五类（按图同构，非互斥）：A 平凡比较多路图；B $C_n$（$n\ge4$）；C $K_m\vee C_4$（$m\ge1$）；D $\overline{K_2\sqcup K_{1,m}}$（$m\ge2$）；E 八面体图 $O_3$。

| 主张 | 最接近的原文 | 本文增量与限制 |
|---|---|---|
| 五重等价与 A 类 | [Lebedeva–Petrunin, Graph comparison meets Alexandrov, Theorem、Corollary 及 Claim](https://arxiv.org/html/2212.08016v2)：非平凡比较推出四圈或三叉图比较；分类对所有度量空间平凡的图 | A 类已有。这里允许四圈，需进一步穷尽排除三叉融合障碍的图，并证明固定四点空间足以检测全部失败情形。 |
| B 类 | [Toyoda, Definition 1.1、Theorems 1.5–1.6](https://arxiv.org/abs/1907.09067)：非测地多边形主化及从四圈到一般圈的比较 | 圈图正例属于已有理论，不把长圈证明另算创新。 |
| C 类与一维刻画 | [Lebedeva–Petrunin, Trees meet octahedron comparison, Theorem](https://arxiv.org/html/2212.06445v2) 给出树的乘积上的八面体比较 | C 类的 m=1 是八面体诱导子图；一般情形可由四点条件和实值 Lipschitz 延拓得到。另证所有 m≥0 的一维比较刻画零双曲性，逆向仅需 m=0。 |
| D 类 | 同上，结合融合单调性 | m=2 可从八面体融合得到；一般 m 的二维构造及该族在穷尽性中的地位是增量。 |
| E 类、乘积与交叉多胞体分界 | 同上，Theorem 及 Final step | 树及其乘积上的八面体比较已知，有限零双曲配置可嵌入实树。更高维的负例由三叉融合见证推出，不另作独立突破计分。 |

**融合约定**：[HasFusionMinor](./D006_zero_hyperbolic_graph_comparison/HelperBase.lean) 使用两两不交的非空连通顶点块，允许不用其余顶点。目标图的边与非边均须在相应两块间有同类型见证。这不是通常图 minor，也不假定可随意融合不相邻顶点。源码中的 `k222` 为层大小 (2,2,2) 的多路图，不是完全三部图。本结果不解决任意测地 CAT(0) 空间的八面体比较问题。

**复验**：在仓库 `data/formal-papers` 的 `lake env` 环境中进入本条源码目录，将当前目录加入 `LEAN_PATH`，按本地 `import` 依赖顺序用 `lean -o Module.olean Module.lean` 编译各辅助模块，再编译 `candidate.lean`。独立导入 `candidate` 后可执行 `#print axioms complete_five_way_equivalence`。
