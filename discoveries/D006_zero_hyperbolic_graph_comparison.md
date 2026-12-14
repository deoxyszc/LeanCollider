# D-006 · `Tier A` — 零双曲空间的图比较：四点三叉树测试、连通块融合障碍与五类图的完整刻画

- **自然语言表述（中文）**：给有限非空连通简单图的每个顶点指定空间中的一点，允许重复。若总能把这些点重新放到欧氏空间，使每条边不变长、每对不相邻顶点的距离不变短，就称该空间满足这张图的比较条件。对所有零双曲伪度量空间（满足树的四点条件）都成立，等价于对它们的所有有限 ℓ₂ 乘积都成立，也等价于只在一个中心、三条单位枝的四点树上成立。恰好是不能通过连通块融合得到三叉图的图通过此测试，且它们恰好落在下列五类中。
- **Informal Statement (English)**：Label the vertices of a finite nonempty connected simple graph by points, allowing repetitions. Graph comparison asks for a Euclidean configuration in which edges do not lengthen and nonedges do not shorten. Validity for every zero-hyperbolic pseudometric space is equivalent to validity for all finite ℓ₂ products of such spaces, to validity on the single four-point unit tripod, to exclusion of a connected-block tripod fusion minor, and to membership in the five families below.
- **Lean 代码**：[D006_zero_hyperbolic_graph_comparison](./D006_zero_hyperbolic_graph_comparison/candidate.lean) — 0 sorry · meetsComparison_of_cycleGraph, meetsComparison_of_isCycleGraph, meetsComparison_of_inFiveClasses, inFiveClasses_of_no_minors, no_tripod_minor_iff_five_classes, unit_tripod_iff_five_classes, five_way_except_long_cycles, complete_five_way_equivalence, zeroHyperbolic_iff_kmJoinC4_1D, octahedron_sharp_threshold
- **组合来源**：UltrametricTree × GeodesicConvex × GraphComparison/Alexandrov × Rectangle/Multi/Radial；历史抽卡 seed 1370520645，第 2 张，分支 b1。原运行中断后独立补全证明与复核。
- **内核验证**：Lean 4.36.0 / Mathlib, clean build (15 helpers + entry) · `local-d006-861a88e57808`
- **文献查重**：OpenAlex 三组同义词交集 3 条，最近者为 Lebedeva–Petrunin《Trees meet octahedron comparison》。另核查下列原文；未找到相同完整分类，不构成优先权保证。 · ["graph comparison,octahedron comparison,cycle comparison", "0-hyperbolic,metric tree,four-point condition", "tripod,Alexandrov,Reshetnyak majorization"]
- **综合评分**：`8.3 / 10`（原创增量 `8.0` · 数学深度 `8.3` · 简洁普适 `8.8` · 尖锐复用 `8.4`）
- **可扩展性**：High (7.7) · 研究定量稳定性：把四点条件放宽到 δ-双曲后，比较不等式需要多大的加性误差？先检验长圈是否迫使误差随顶点数增长。
- **审稿评语**：原创增量在于单一测试空间、禁融合障碍与五类穷尽的等价，而非各个已知正例。深度来自含长诱导圈、含四圈和弦图的结构分解及一般 D 类的二维构造。判据覆盖全部有限非空连通简单图，且失败时有统一的四点反例；推广到其他空间类尚无保证。按 35% / 30% / 20% / 15% 加权得 8.31，形式化工程量不计分。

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
