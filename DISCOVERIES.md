# Symbolic Cross-Domain Discoveries

每个编号独立记录最近一次有效盲审。评分只覆盖该节点及其祖先的累计数学贡献，不含子代或旁支；`—` 表示待评，不是零分。
评分为内部评审，版本见详情。v3 可扩展性兼顾路线成熟度，不与新版价值上限直接比较。点击编号查看双语描述、来源、文献和证明。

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
| [D-005](./discoveries/D005_incidence_algebra_involution_width_chromatic.md) | — | — | — | 有限偏序关联代数对合宽度的 Hasse 色数下界、无界性与共对合宽度双向分离 | [D005_incidence_algebra_involution_width_chromatic.lean](./discoveries/D005_incidence_algebra_involution_width_chromatic.lean) |
| [D-005.1](./discoveries/D005_1_incidence_algebra_involution_width_bipartite_dichotomy.md) | — | — | — | 关联代数对合宽度的含幺环改进高度上界、瓶颈外积秩障碍与二分哈斯图无界二分律 | [D005_1_incidence_algebra_involution_width_bipartite_dichotomy.lean](./discoveries/D005_1_incidence_algebra_involution_width_bipartite_dichotomy.lean) |
| [D-005.2](./discoveries/D005_2_incidence_algebra_involution_width_extremal_char2.md) | — | — | — | 关联代数对合宽度的特征 2 覆盖路径染色障碍、零误差精确极值高度函数与二分哈斯图紧高度界 | [D005_2_incidence_algebra_involution_width_extremal_char2/](./discoveries/D005_2_incidence_algebra_involution_width_extremal_char2/candidate.lean) |
| [D-005.3](./discoveries/D005_3_incidence_algebra_noncommutative_involution_width_dichotomy.md) | — | — | — | 关联代数非交换系数环上的对合宽度二分律：全特征循环迹障碍、无限中心矩阵环常数坍缩与有限维单代数精确刻画 | [D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/](./discoveries/D005_3_incidence_algebra_noncommutative_involution_width_dichotomy/candidate.lean) |
| [D-005.4](./discoveries/D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four.md) | `Tier S` | `8.5` | `High (8.7)` | 关联代数半准素/有限维代数的 Jacobson 根不变性完整分类与非平凡矩阵环精确一致对合宽度 `= 4` | [D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/](./discoveries/D005_4_incidence_algebra_semiprimary_jacobson_exact_width_four/candidate.lean) |
| [D-006](./discoveries/D006_zero_hyperbolic_graph_comparison.md) | `Tier A` | `7.4` | `Medium (6.2)` | 零双曲空间的图比较：四点三叉树测试、连通块融合障碍与五类图的完整刻画 | [D006_zero_hyperbolic_graph_comparison](./discoveries/D006_zero_hyperbolic_graph_comparison/candidate.lean) |
| [D-007](./discoveries/D007_rank_one_pinching_commuting_obstruction.md) | `Tier A` | `7.2` | `High (7.5)` | 近似对易秩一矩阵压缩通道的双边对易修复障碍与单边精确上确界 | [D007_rank_one_pinching_commuting_obstruction](./discoveries/D007_rank_one_pinching_commuting_obstruction/candidate.lean) |
| [D-007.1](./discoveries/D007_1_hermitian_midpoint_masa_repair.md) | `Tier A` | `7.1` | `Medium (6.5)` | Hermitian 中点酉矩阵对 MASA 压缩的双边对易修复上界与仿射平面族单双边严格分离 | [D007_1_hermitian_midpoint_masa_repair](./discoveries/D007_1_hermitian_midpoint_masa_repair/candidate.lean) |
| [D-007.2](./discoveries/D007_2_affine_common_basis_sqrt3_half_optimal.md) | `Tier A` | `7.4` | `High (7.8)` | 仿射平面族共同基 MASA 压缩修复的渐近最优常数 √3/2 | [D007_2_affine_common_basis_sqrt3_half_optimal](./discoveries/D007_2_affine_common_basis_sqrt3_half_optimal/candidate.lean) |
| [D-007.3](./discoveries/D007_3_affine_commuting_pair_sqrt3_half_optimal.md) | `Tier A` | `7.6` | `High (8.3)` | 仿射平面族异基对易 MASA 压缩对的渐近最优常数 √3/2 | [D007_3_affine_commuting_pair_sqrt3_half_optimal](./discoveries/D007_3_affine_commuting_pair_sqrt3_half_optimal/candidate.lean) |
