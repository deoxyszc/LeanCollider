# Symbolic Cross-Domain Discoveries

记录通过跨领域 Lean 4 依赖组合与中间项消元自动发现、经 Lean 4 内核严格验证（0 `sorry`、传递公理仅标准三公理 + 非退化 `example`）并通过 `referee` 严格审稿的正式定理。

> **归档与分级说明**：
> - **`Tier S`（研究论文 / 突破级）**：足以支撑独立发表同行评审数学研究论文，或对重要开放猜想取得实质性突破的原创主定理。
> - **`Tier A`（硕士论文主结果级）**：达到数学硕士毕业论文主定理 / 完整刻画级别（非单步小推广、文献未直接涵盖、有实质深度或完整分类/紧界）。
> - **`Tier B`（积木/命题级）**：非退化、有新意、已过 Lean 内核验证的高质量小命题（Proposition / 库引理），留作后续组合的垫脚石或深挖种子。
> - 退化或浅层常识直接拒绝；教材/文献已知但补齐上游库缺口的证明存入 `lib_patches/` 静默回灌图谱，不写入本索引。所有文献查重均代表当前公开数据库检索结果。
> - **文件组织**：本文件仅作总览索引；每条发现的完整中英文表述、查重与审稿评语独立存放在 `discoveries/<编号>_*.md` 中，点击编号即可查看。

| 编号（详情） | 评级 | 标题 | Lean 源码 |
| :--- | :---: | :--- | :--- |
| [DEMO-001](./discoveries/001_kummer_real_root.md) | `DEMO` | 奇素数次实方根的纯代数存在性（格式示例） | [001_kummer_real_root.lean](./discoveries/001_kummer_real_root.lean) |
| [D-001](./discoveries/D001_davis_complex_deletion_collapse.md) | `Tier B` | 伪森林 Davis 复形顶点删除塌缩的独立集奇偶充要判据 | [D001_davis_complex_deletion_collapse.lean](./discoveries/D001_davis_complex_deletion_collapse.lean) |
| [D-002](./discoveries/D002_truncated_deg_stirling_nonneg_weights.md) | `Tier B` | 截断退化斯特林级数何时能给出概率权重 | [D002_truncated_deg_stirling_nonneg_weights.lean](./discoveries/D002_truncated_deg_stirling_nonneg_weights.lean) |
| [D-003](./discoveries/D003_poset_difference_integrability.md) | `Tier B` | 偏序序多面体上坐标差奇异积分的精确可积判据 | [D003_poset_difference_integrability.lean](./discoveries/D003_poset_difference_integrability.lean) |
