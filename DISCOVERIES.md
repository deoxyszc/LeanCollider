# Symbolic Cross-Domain Discoveries

记录通过跨领域 Lean 4 依赖组合与中间项消元自动发现、经 Lean 4 内核严格验证（0 `sorry`、传递公理仅标准三公理 + 非退化 `example`）并通过 `referee` 严格审稿的正式定理。

> **归档与评分分级说明（10 分制，4 维度加权）**：
> 由 `referee` 按 **原创增量 35% · 数学深度 30% · 简洁普适 20% · 尖锐复用 15%** 逐项打分（0–10）并计算加权总分，与档位严格锚定：
> - **`9.6 – 10.0` · `Tier S++`（历史殿堂级）**：菲尔兹奖 / 千禧年难题级突破，重塑整个数学分支。
> - **`9.1 – 9.5` · `Tier S+`（四大顶刊级）**：达到四大顶刊（*Annals* / *Inventiones* / *JAMS* / *Acta*）水准——攻克悬置几十年的重要公开猜想，或开创影响整个子学科的新理论工具。
> - **`8.5 – 9.0` · `Tier S`（一流专业期刊研究论文级）**：足以独立发表于国际一流专业期刊（如 *Annales Henri Poincaré*、*JCTA* 等）的原创研究主定理。
> - **`7.0 – 8.4` · `Tier A`（硕士论文主结果级）**：达到数学硕士毕业论文主定理 / 完整刻画级别（非单步小推广、文献未直接涵盖、有实质深度或完整分类/紧界）。
> - **`5.0 – 6.9` · `Tier B`（积木/命题级）**：非退化、有新意、已过 Lean 内核验证的高质量小命题（Proposition / 库引理），留作后续组合的垫脚石或深挖种子。
> - **`< 5.0`**：不写入本索引（具形式化补全复用价值的归入 `lib_patches/` 静默回灌图谱，其余直接拒绝）。
> - **严苛评审三原则**：① **逐项增量对标**：每项主张须列出最接近已发表定理并区分“有限求和/拆分直推”与“新增论证公式”，不对共享同一拆解的多项推论重复计权；② **查重失败标 `UNKNOWN`**：文献 API 报 429/503/超时一律记作 `UNKNOWN`（严禁记为 `0 命中`），须人工或网络补查原文后方可评定高档；③ **形式化 0 分权重（仅作验证门禁）**：0 `sorry`、传递公理审计与 Lean 代码行数仅负责担保正确性，**不占任何分数**；10 分制 4 维严格只评纯数学本体，绝不因形式化工程量大而加分。
> - **可扩展性（Extensibility，独立指标，不计入综合分）**：由 `referee` 单独给出 `0–10` 分用于指导是否送入螺旋强化流：`High (7.5–10)` 强烈建议强化 · `Medium (5.0–7.4)` 可试探 1 轮 · `Low (0–4.9)` 已收口或边际原创增量见底，见好就收。
> - **编号规范（家族 + 代次）**：每条全新独立赛道递增主编号（`D-001`、`D-002`、`D-003`、`D-004`…）；围绕已有家族定向螺旋强化产出的升级版本，沿用该家族主编号并追加代次后缀（`D-003.1`、`D-003.2`…，文件前缀对应 `D003_1_`、`D003_2_`）。
> - **文件组织**：本文件仅作总览索引；每条发现的完整中英文表述、4 维评分、查重与审稿评语独立存放在 `discoveries/<编号>_*.md` 中，点击编号即可查看。

| 编号（详情） | 评级 | 评分 | 可扩展性 | 标题 | Lean 源码 |
| :--- | :---: | :---: | :---: | :--- | :--- |
| [DEMO-001](./discoveries/001_kummer_real_root.md) | `DEMO` | `—` | `—` | 奇素数次实方根的纯代数存在性（格式示例） | [001_kummer_real_root.lean](./discoveries/001_kummer_real_root.lean) |
| [D-001](./discoveries/D001_davis_complex_deletion_collapse.md) | `Tier B` | `6.1` | `Medium (6.0)` | 伪森林 Davis 复形顶点删除塌缩的独立集奇偶充要判据 | [D001_davis_complex_deletion_collapse.lean](./discoveries/D001_davis_complex_deletion_collapse.lean) |
| [D-002](./discoveries/D002_truncated_deg_stirling_nonneg_weights.md) | `Tier B` | `6.2` | `Low (3.0)` | 截断退化斯特林级数何时能给出概率权重 | [D002_truncated_deg_stirling_nonneg_weights.lean](./discoveries/D002_truncated_deg_stirling_nonneg_weights.lean) |
| [D-003](./discoveries/D003_poset_difference_integrability.md) | `Tier B` | `6.5` | `High (8.5)` | 偏序序多面体上坐标差奇异积分的精确可积判据 | [D003_poset_difference_integrability.lean](./discoveries/D003_poset_difference_integrability.lean) |
| [D-003.1](./discoveries/D003_1_poset_selberg_beta_integrability.md) | `Tier A` | `7.8` | `High (8.0)` | 偏序序多面体上非齐次有符号 Selberg–Beta 积分的精确可积判据 | [D003_1_poset_selberg_beta_integrability/](./discoveries/D003_1_poset_selberg_beta_integrability/candidate.lean) |
| [D-003.2](./discoveries/D003_2_poset_selberg_meromorphic_residues.md) | `Tier A` | `8.1` | `Low (4.0)` | 偏序序多面体复参数 Selberg–Beta 积分的全局整函数正则化、商偏序留数分解与主壁无冗余性 | [D003_2_poset_selberg_meromorphic_residues/](./discoveries/D003_2_poset_selberg_meromorphic_residues/candidate.lean) |
| [D-004](./discoveries/D004_incidence_algebra_coninvolution_width.md) | `Tier A` | `8.0` | `Medium (7.0)` | 有限偏序关联代数的非交换 Hilbert 90、有限域共对合计数与共对合宽度三分律 | [D004_incidence_algebra_coninvolution_width/](./discoveries/D004_incidence_algebra_coninvolution_width/candidate.lean) |
| [D-005](./discoveries/D005_incidence_algebra_involution_width_chromatic.md) | `Tier A` | `7.6` | `High (7.8)` | 有限偏序关联代数对合宽度的 Hasse 色数下界、无界性与共对合宽度双向分离 | [D005_incidence_algebra_involution_width_chromatic.lean](./discoveries/D005_incidence_algebra_involution_width_chromatic.lean) |
| [D-005.1](./discoveries/D005_1_incidence_algebra_involution_width_bipartite_dichotomy.md) | `Tier A` | `8.2` | `High (7.8)` | 关联代数对合宽度的含幺环改进高度上界、瓶颈外积秩障碍与二分哈斯图无界二分律 | [D005_1_incidence_algebra_involution_width_bipartite_dichotomy.lean](./discoveries/D005_1_incidence_algebra_involution_width_bipartite_dichotomy.lean) |
| [D-005.2](./discoveries/D005_2_incidence_algebra_involution_width_extremal_char2.md) | `Tier S` | `8.6` (整线) / `8.4` (单代) | `Medium (6.5)` | 关联代数对合宽度的特征 2 覆盖路径染色障碍、零误差精确极值高度函数与二分哈斯图紧高度界 | [D005_2_incidence_algebra_involution_width_extremal_char2/](./discoveries/D005_2_incidence_algebra_involution_width_extremal_char2/candidate.lean) |
| [D-005.3](./discoveries/D005_3_incidence_algebra_noncommutative_involution_width_dichotomy.md) | `Tier S` | `8.8` (整线) / `8.4` (单代) | `Medium (6.2)` | 关联代数非交换系数环上的对合宽度二分律：全特征循环迹障碍、无限中心矩阵环常数坍缩与有限维单代数精确刻画 | [D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/](./discoveries/D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/candidate.lean) |
| [D-005.4](./discoveries/D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four.md) | `Tier S` | `8.8` (整线) / `8.7` (单代) | `Low (4.8)` | 关联代数半准素/有限维代数的 Jacobson 根不变性完整分类与非平凡矩阵环精确一致对合宽度 `= 4` | [D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/](./discoveries/D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/candidate.lean) |
| [D-006](./discoveries/D006_zero_hyperbolic_graph_comparison.md) | `Tier A` | `8.3` | `High (7.7)` | 零双曲空间的图比较：四点三叉树测试、连通块融合障碍与五类图的完整刻画 | [D006_zero_hyperbolic_graph_comparison](./discoveries/D006_zero_hyperbolic_graph_comparison/candidate.lean) |
| [D-007](./discoveries/D007_rank_one_pinching_commuting_obstruction.md) | `Tier A` | `8.1` | `High (8.0)` | 近似对易秩一矩阵压缩通道的双边对易修复障碍与单边精确上确界 | [D007_rank_one_pinching_commuting_obstruction](./discoveries/D007_rank_one_pinching_commuting_obstruction/candidate.lean) |
| [D-007.1](./discoveries/D007_1_hermitian_midpoint_masa_repair.md) | `Tier A` | `8.3` | `High (7.5)` | Hermitian 中点酉矩阵对 MASA 压缩的双边对易修复上界与仿射平面族单双边严格分离 | [D007_1_hermitian_midpoint_masa_repair](./discoveries/D007_1_hermitian_midpoint_masa_repair/candidate.lean) |
