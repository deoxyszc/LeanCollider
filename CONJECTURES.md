# Open Conjectures (AI-Discovered)

记录在跨领域图谱探索中发现、**当前强模型在限定轮次内未能攻克**、但经 `referee` 评估具备明确数学趣味与研究价值的开放猜想。

> **严格准入标准（防废话、防假命题）**：
> 1. **形式化陈述 100% 通过 Lean 4 类型检查**（无语法/类型错误，仅主定理证明体留 1 处 `sorry`）；
> 2. **至少附带 2 个 0 `sorry` 的具体小例子 `example`**（证明命题既非空真、在小规模实例上也确实成立，未发现反例）；
> 3. **陈述简短清晰 + 文献查重未直接见过**；
> 4. 本目录中的未证猜想**绝不 `ingest` 进 `main_theorems.db`**，避免污染已证定理图谱；欢迎社区或更强模型挑战证明/证伪（若被证出，迁入 [DISCOVERIES.md](./DISCOVERIES.md)）。

## 总览

| 编号 | 状态 | 标题 | Lean 陈述源码 |
| :--- | :---: | :--- | :--- |
| [DEMO-C001](#demo-c001) | `DEMO` | Collatz 猜想（$3n+1$ 问题，格式示例） | [DEMO_C001_collatz.lean](./conjectures/DEMO_C001_collatz.lean) |

---

## 详情

### <a id="demo-c001"></a>DEMO-C001 · `DEMO`（格式示例）
- **自然语言表述（中文）**：对任意正整数 $n$，反复执行“偶数除以 2、奇数乘 3 加 1”，有限步后总能到达 $1$。
- **Informal Statement (English)**：For every positive integer $n$, iterating the map $n \mapsto n/2$ (if even) and $n \mapsto 3n+1$ (if odd) eventually reaches $1$.
- **Lean 陈述**：[DEMO_C001_collatz.lean](./conjectures/DEMO_C001_collatz.lean) — `Conjecture.demo_collatz_conjecture`（1 `sorry`；含 `n=3` 与 `n=6` 两个 0 `sorry` 具体 `example` 见证）
- **组合来源**：经典现成示例（非 AI 挖掘，仅用于规范 `archivist` 追加 `C-001+` 的卡片格式）
- **卡点与已探明进展**：著名公开难题，尚无一般证明。
- **文献查重**：不适用（经典已知开放猜想，仅作格式示例）
- **审稿评语**：仅作 `CONJECTURES.md` 格式示例；后续 AI 自主发现的未证猜想请从 **`C-001`** 起顺序追加。
