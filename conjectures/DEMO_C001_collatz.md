# DEMO-C001 · `DEMO`（格式示例）— Collatz 猜想（$3n+1$ 问题）

- **自然语言表述（中文）**：对任意正整数 $n$，反复执行“偶数除以 2、奇数乘 3 加 1”，有限步后总能到达 $1$。
- **Informal Statement (English)**：For every positive integer $n$, iterating the map $n \mapsto n/2$ (if even) and $n \mapsto 3n+1$ (if odd) eventually reaches $1$.
- **Lean 陈述**：[DEMO_C001_collatz.lean](./DEMO_C001_collatz.lean) — `Conjecture.demo_collatz_conjecture`（1 `sorry`；含 `n=3` 与 `n=6` 两个 0 `sorry` 具体 `example` 见证）
- **组合来源**：经典现成示例（非 AI 挖掘，仅用于规范 `archivist` 追加 `C-001+` 的详情文件格式）
- **卡点与已探明进展**：著名公开难题，尚无一般证明。
- **文献查重**：不适用（经典已知开放猜想，仅作格式示例）
- **审稿评语**：仅作 `CONJECTURES.md` 格式示例；后续 AI 自主发现的未证猜想请从 **`C-001`** 起顺序追加。
