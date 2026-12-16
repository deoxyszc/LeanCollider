# Symbolic Cross-Domain Discoveries

每个编号独立记录最近一次有效盲审。评分只覆盖该节点及其祖先的累计数学贡献，不含子代或旁支；`—` 表示待评，不是零分。
点击编号查看双语表述、证明、文献、分项评分和三席评语。以下为内部学术尺度，不是期刊录用预测。

## 评分规则

三席独立初评、公开质询、独立复投。每席按 **原创性 35% · 数学深度 30% · 简洁普适 20% · 尖锐复用 15%** 加权，各项 0–10 分。以最接近的先例为基准，未查到不等于首创，同一机制不重复计分。**Lean 验证是归档门槛，形式化工作量权重为零。**

| 综合分（下限含，除 10 外上限不含） | 等级 | 学术参照 |
| :--- | :--- | :--- |
| 9.6 至 10 | S++ | 重塑研究方向的历史性突破 |
| 9.1 至 9.6 | S+ | 解决重要长期问题或开辟研究方向，四大顶刊级 |
| 8.5 至 9.1 | S | 可独立成篇的一流专业期刊研究成果 |
| 7.0 至 8.5 | A | 硕士论文主定理、完整刻画或有实质深度的紧界 |
| 5.0 至 7.0 | B | 有实质增量的小命题或可复用引理 |
| 低于 5.0 | 不入榜 | 平凡、已有结果直接覆盖或只有形式化增量 |

- **合分与裁决**：新评审取三席加权总分的平均值，按未舍入分数判级，展示一位小数。每次复投后，若三席未舍入总分的总体方差 ≥ 0.16，则在原群继续讨论。第三次复投仍达阈值时，由 Astra 独立裁决，以裁决票为准；证据不足则暂停。
- **历史记录**：旧评审取三席加权总分的中位数，先舍入至一位小数再判级。补录评语不改变原分数和等级。各节点详情注明实际合分方式。
- **可扩展性**：取三席中位数，裁决时取裁决票。High ≥ 7.5，Medium ≥ 5 且 < 7.5，Low < 5。新版衡量下一目标实现后的学术高度，不是成功概率；v3 还考虑路线成熟度，不宜直接比较。
- **突破难度**：各席对自己所提下一步的难度估计，分数越高越难，`—` 表示未评或无明确目标。难度和可扩展性都不计入综合分。

## 成果目录

> - **编号规范（家族 + 代次）**：每条全新独立赛道递增主编号（`D-001`、`D-002`、`D-003`、`D-004`…）；围绕已有家族定向螺旋强化产出的升级版本，沿用该家族主编号并追加代次后缀（`D-003.1`、`D-003.2`…，文件前缀对应 `D003_1_`、`D003_2_`）。

| 编号（详情） | 评级 | 评分 | 可扩展性 | 标题 | Lean 源码 |
| :--- | :---: | :---: | :---: | :--- | :--- |
| [DEMO-001](./discoveries/001_kummer_real_root.md) | `DEMO` | `—` | `—` | 奇素数次实方根的纯代数存在性（格式示例） | [001_kummer_real_root.lean](./discoveries/001_kummer_real_root.lean) |
| [D-001](./discoveries/D001_davis_complex_deletion_collapse.md) | `Tier B` | `5.1` | `Medium (7.0)` | 伪森林 Davis 复形顶点删除塌缩的独立集奇偶充要判据 | [D001_davis_complex_deletion_collapse.lean](./discoveries/D001_davis_complex_deletion_collapse.lean) |
| [D-002](./discoveries/D002_truncated_deg_stirling_nonneg_weights.md) | `Tier B` | `5.5` | `Medium (6.5)` | 截断退化斯特林级数何时能给出概率权重 | [D002_truncated_deg_stirling_nonneg_weights.lean](./discoveries/D002_truncated_deg_stirling_nonneg_weights.lean) |
| [D-003](./discoveries/D003_poset_difference_integrability.md) | — | — | — | 偏序序多面体上坐标差奇异积分的精确可积判据 | [D003_poset_difference_integrability.lean](./discoveries/D003_poset_difference_integrability.lean) |
| [D-003.1](./discoveries/D003_1_poset_selberg_beta_integrability.md) | — | — | — | 偏序序多面体上非齐次有符号 Selberg–Beta 积分的精确可积判据 | [D003_1_poset_selberg_beta_integrability/](./discoveries/D003_1_poset_selberg_beta_integrability/candidate.lean) |
| [D-003.2](./discoveries/D003_2_poset_selberg_meromorphic_residues.md) | `Tier A` | `7.0` | `High (8.2)` | 偏序序多面体复参数 Selberg–Beta 积分的全局整函数正则化、商偏序留数分解与主壁无冗余性 | [D003_2_poset_selberg_meromorphic_residues/](./discoveries/D003_2_poset_selberg_meromorphic_residues/candidate.lean) |
| [D-004](./discoveries/D004_incidence_algebra_coninvolution_width.md) | `Tier B` | `6.5` | `High (7.6)` | 有限偏序关联代数的非交换 Hilbert 90、有限域共对合计数与共对合宽度三分律 | [D004_incidence_algebra_coninvolution_width/](./discoveries/D004_incidence_algebra_coninvolution_width/candidate.lean) |
| [D-005](./discoveries/D005_incidence_algebra_involution_width_chromatic.md) | `Tier B` | `6.5` | `High (7.8)` | 有限偏序关联代数对合宽度的 Hasse 色数下界、无界性与共对合宽度双向分离 | [D005_incidence_algebra_involution_width_chromatic.lean](./discoveries/D005_incidence_algebra_involution_width_chromatic.lean) |
| [D-005.1](./discoveries/D005_1_incidence_algebra_involution_width_bipartite_dichotomy.md) | `Tier A` | `7.7` | `High (8.3)` | 关联代数对合宽度的含幺环改进高度上界、瓶颈外积秩障碍与二分哈斯图无界二分律 | [D005_1_incidence_algebra_involution_width_bipartite_dichotomy.lean](./discoveries/D005_1_incidence_algebra_involution_width_bipartite_dichotomy.lean) |
| [D-005.2](./discoveries/D005_2_incidence_algebra_involution_width_extremal_char2.md) | `Tier A` | `7.8` | `High (8.5)` | 关联代数对合宽度的特征 2 覆盖路径染色障碍、零误差精确极值高度函数与二分哈斯图紧高度界 | [D005_2_incidence_algebra_involution_width_extremal_char2/](./discoveries/D005_2_incidence_algebra_involution_width_extremal_char2/candidate.lean) |
| [D-005.3](./discoveries/D005_3_incidence_algebra_noncommutative_involution_width_dichotomy.md) | `Tier A` | `8.0` | `High (8.5)` | 关联代数非交换系数环上的对合宽度二分律：全特征循环迹障碍、无限中心矩阵环常数坍缩与有限维单代数精确刻画 | [D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/](./discoveries/D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/candidate.lean) |
| [D-005.4](./discoveries/D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four.md) | `Tier A` | `8.2` | `High (8.5)` | 关联代数半准素/有限维代数的 Jacobson 根不变性完整分类与非平凡矩阵环精确一致对合宽度 `= 4` | [D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/](./discoveries/D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/candidate.lean) |
| [D-006](./discoveries/D006_zero_hyperbolic_graph_comparison.md) | `Tier A` | `7.4` | `Medium (6.2)` | 零双曲空间的图比较：四点三叉树测试、连通块融合障碍与五类图的完整刻画 | [D006_zero_hyperbolic_graph_comparison](./discoveries/D006_zero_hyperbolic_graph_comparison/candidate.lean) |
| [D-007](./discoveries/D007_rank_one_pinching_commuting_obstruction.md) | `Tier A` | `7.2` | `High (7.5)` | 近似对易秩一矩阵压缩通道的双边对易修复障碍与单边精确上确界 | [D007_rank_one_pinching_commuting_obstruction](./discoveries/D007_rank_one_pinching_commuting_obstruction/candidate.lean) |
| [D-007.1](./discoveries/D007_1_hermitian_midpoint_masa_repair.md) | `Tier A` | `7.1` | `Medium (6.5)` | Hermitian 中点酉矩阵对 MASA 压缩的双边对易修复上界与仿射平面族单双边严格分离 | [D007_1_hermitian_midpoint_masa_repair](./discoveries/D007_1_hermitian_midpoint_masa_repair/candidate.lean) |
| [D-007.2](./discoveries/D007_2_affine_common_basis_sqrt3_half_optimal.md) | `Tier A` | `7.4` | `High (7.8)` | 仿射平面族共同基 MASA 压缩修复的渐近最优常数 √3/2 | [D007_2_affine_common_basis_sqrt3_half_optimal](./discoveries/D007_2_affine_common_basis_sqrt3_half_optimal/candidate.lean) |
| [D-007.3](./discoveries/D007_3_affine_commuting_pair_sqrt3_half_optimal.md) | `Tier A` | `7.6` | `High (8.3)` | 仿射平面族异基对易 MASA 压缩对的渐近最优常数 √3/2 | [D007_3_affine_commuting_pair_sqrt3_half_optimal](./discoveries/D007_3_affine_commuting_pair_sqrt3_half_optimal/candidate.lean) |
| [D-007.4](./discoveries/D007_4_adaptive_hermitian_commutator_pinching_repair.md) | `Tier A` | `7.4` | `High (8.5)` | 仅凭交换子谱隙的自适应非对称酉插值与赫米特 MASA 压缩修复 | [D007_4_adaptive_hermitian_commutator_pinching_repair](./discoveries/D007_4_adaptive_hermitian_commutator_pinching_repair/candidate.lean) |
| [D-007.5](./discoveries/D007_5_common_basis_midpoint_skew_rigidity_obstruction.md) | `Tier A` | `7.8` | `High (8.6)` | 同基 MASA 压缩在 √3/2 附近的定量中点刚性与模长非对称超越障碍 | [D007_5_common_basis_midpoint_skew_rigidity_obstruction](./discoveries/D007_5_common_basis_midpoint_skew_rigidity_obstruction/candidate.lean) |
| [D-007.6](./discoveries/D007_6_explicit_mixed_affine_fourier_common_basis_gap.md) | `Tier A` | `8.3` | `High (9.0)` | 显式混合仿射-Fourier 几乎对易酉族的无条件同基严格间隙 | [D007_6_explicit_mixed_affine_fourier_common_basis_gap](./discoveries/D007_6_explicit_mixed_affine_fourier_common_basis_gap/candidate.lean) |
| [D-007.7](./discoveries/D007_7_rank_two_strict_repair_separation.md) | `Tier A` | `8.4` | `High (9.0)` | 几乎对易 MASA 的原维秩二异基修复严格优于共同基修复 | [D007_7_rank_two_strict_repair_separation](./discoveries/D007_7_rank_two_strict_repair_separation/candidate.lean) |
| [D-007.8](./discoveries/D007_8_rank_two_all_rank_sharp_separation.md) | `Tier A` | `8.4` | `High (9.0)` | 双稀疏扭转族上的秩二修复达到全秩渐近最优 | [D007_8_rank_two_all_rank_sharp_separation](./discoveries/D007_8_rank_two_all_rank_sharp_separation/candidate.lean) |
| [D-007.9](./discoveries/D007_9_all_rank_midpoint_skew_rigidity.md) | `Tier A` | `8.3` | `High (9.0)` | 任意块秩近最优对易 MASA 修复的定量中点刚性 | [D007_9_all_rank_midpoint_skew_rigidity](./discoveries/D007_9_all_rank_midpoint_skew_rigidity/candidate.lean) |
| [D-007.10](./discoveries/D007_10_multiscale_balanced_coloring_masa_repair_rank.md) | `Tier A` | `8.3` | `High (9.0)` | 多尺度均衡染色强制近最优对易 MASA 修复的块秩增长 | [D007_10_multiscale_balanced_coloring_masa_repair_rank](./discoveries/D007_10_multiscale_balanced_coloring_masa_repair_rank/candidate.lean) |
| [D-007.11](./discoveries/D007_11_localized_multiscale_masa_repair_rank_tail.md) | `Tier A` | `8.4` | `High (9.0)` | 近最优对易 MASA 修复的低秩维数分布界 | [D007_11_localized_multiscale_masa_repair_rank_tail](./discoveries/D007_11_localized_multiscale_masa_repair_rank_tail/candidate.lean) |
| [D-007.12](./discoveries/D007_12_fourier_multiscale_masa_repair_rank_hierarchy.md) | `Tier A` | `8.3` | `High (9.0)` | 显式多尺度 MASA 修复的 Fourier 秩层级 | [D007_12_fourier_multiscale_masa_repair_rank_hierarchy](./discoveries/D007_12_fourier_multiscale_masa_repair_rank_hierarchy/candidate.lean) |
| [D-007.13](./discoveries/D007_13_two_cut_masa_rank_compensation.md) | — | — | — | 混合秩 MASA 修复的双截断输运与双色 q² 尖锐补偿尺度 | [D007_13_two_cut_masa_rank_compensation](./discoveries/D007_13_two_cut_masa_rank_compensation/candidate.lean) |
