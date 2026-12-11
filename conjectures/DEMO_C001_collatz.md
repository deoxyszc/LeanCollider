# DEMO-C001 · `DEMO`（格式示例）— Collatz 猜想（$3n+1$ 问题）

- **自然语言表述（中文）**：对任意正整数 $n$，反复执行“偶数除以 2、奇数乘 3 加 1”，有限步后总能到达 $1$。
- **Informal Statement (English)**：For every positive integer $n$, iterating the map $n \mapsto n/2$ (if even) and $n \mapsto 3n+1$ (if odd) eventually reaches $1$.
- **Lean 陈述**：[DEMO_C001_collatz.lean](./DEMO_C001_collatz.lean) — `Conjecture.demo_collatz_conjecture`（1 `sorry`；含 `n=3` 与 `n=6` 两个 0 `sorry` 具体 `example` 见证）
- **组合来源**：经典现成示例（非 AI 挖掘，仅用于规范 `archivist` 追加 `C-001+` 的详情文件格式）
- **核心数学瓶颈**：算术动力系统缺乏控制 $3n+1$ 与 $n/2$ 交替轨道长期行为的全局不变量（虽已对 $n < 2^{68}$ 数值验证无反例，且 Tao 2019 证明几乎所有轨道达到几乎有界值，但彻底排除发散轨道与非平凡周期仍无一般方法）。
- **文献查重**：不适用（经典已知开放猜想，仅作格式示例）
- **综合评分**：`8.7 / 10`（`DEMO · C-Tier S` 标杆示例；可信度与实证证据 `9.5` · 形式化规范质量 `9.5` · 核心瓶颈清晰度 `7.5` · 潜在价值与新颖性 `7.5`——对标 `P vs NP ≈ 9.7`，Collatz 虽极难且实证极强，但对主流数学大厦的辐射相对孤立，故锚定在 `C-Tier S` 下沿）
- **审稿评语**：仅作 `CONJECTURES.md` 与猜想 10 分制量表的标杆格式示例（非本系统发现）；后续 AI 自主发现的未证猜想请从 **`C-001`** 起顺序追加。
