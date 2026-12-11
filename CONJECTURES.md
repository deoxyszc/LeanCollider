# Open Conjectures (AI-Discovered)

记录在跨领域图谱探索中发现、**当前强模型在限定轮次内未能攻克**、但经 `referee` 评估具备明确数学趣味与研究价值的开放猜想。

> **严格准入标准**：
> 1. **形式化陈述 100% 通过 Lean 4 类型检查**（无语法/类型错误，仅主定理证明体留 1 处 `sorry`）；
> 2. **至少附带 2 个 0 `sorry` 的具体小例子 `example`**（初步验证命题非空真且小规模成立）；
> 3. **陈述简短清晰 + 文献查重未直接见过**；
> 4. 本目录中的未证猜想**绝不 `ingest` 进 `main_theorems.db`**，避免污染已证定理图谱。
> 5. **文件组织**：本文件仅作总览索引；每条猜想的完整详情独立存放在 `conjectures/<编号>_*.md` 中，点击编号即可查看。

| 编号（详情） | 状态 | 标题 | Lean 陈述源码 |
| :--- | :---: | :--- | :--- |
| [DEMO-C001](./conjectures/DEMO_C001_collatz.md) | `DEMO` | Collatz 猜想（$3n+1$ 问题，格式示例） | [DEMO_C001_collatz.lean](./conjectures/DEMO_C001_collatz.lean) |
