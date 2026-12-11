# D-003 · `Tier B` — 偏序序多面体上坐标差奇异积分的精确可积判据

- **自然语言表述（中文）**：在有限偏序的序多面体上，坐标取 0 到 1 之间并随偏序严格递减。给各坐标的 beta 权重乘上可比较坐标差的负 $s$ 次幂后，积分有限，当且仅当 $s$ 严格小于两元素间的元素数（含端点）减一；并且每个非空上集的 $a$ 权重和、每个非空下集的 $b$ 权重和，都严格超过对应门槛：包含两个指定元素时门槛为 $s$，否则为 $0$。上集和下集分别是向上、向下封闭的集合。
- **Informal Statement (English)**：On a finite poset's order polytope (coordinates in $(0,1)$ strictly decreasing along the order), a beta-weighted density with one inverse-power gap between comparable coordinates is integrable exactly when the gap exponent is below the size of the poset interval minus one, and the $a$-weight sums on nonempty upper sets and the $b$-weight sums on nonempty lower sets exceed the exponent for sets containing both elements and exceed zero otherwise.
- **Lean 代码**：[D003_poset_difference_integrability.lean](./D003_poset_difference_integrability.lean) — `PosetDifferenceIntegral.integrableOn_orderPolytope_with_difference_iff`
- **组合来源**：`PaperLib.NumberTheory.MultipleZeta.PosetIntegral` 的序多面体积分 × 有限偏序的线性扩张分室与间隙变量幂次估计 × 区间内部碰撞和上/下集端点缩放盒的充要性论证；相较原库/`L002` 的纯端点权重判据，新增了坐标差奇性与端点权重之间的精确竞争分类。
- **内核验证**：PaperLib / Lean `v4.36.0`；0 `sorry`，3 个顶层非退化 `example`；主定理传递公理仅 `[propext, Classical.choice, Quot.sound]`，无禁用公理（核验报告 `branch-verify-b1-c0a031d06f`）。
- **文献查重**：OpenAlex 精准组合查询 `(order polytope OR poset polytope) AND (coordinate difference OR diagonal singularity OR power counting) AND (Lebesgue integrability OR critical integrability exponent)` **0 命中**；相关上位先例为 Euler–Mellin 通用收敛理论（[arXiv:1103.6273](https://arxiv.org/abs/1103.6273)）。
- **综合评分**：`6.5 / 10`（原创增量 `6.5` · 数学深度 `6.8` · 简洁普适 `6.2` · 尖锐复用 `6.5`）
- **审稿评语**：批准为 `Tier B`。非平凡新增量是将纯端点权重条件扩展为任意有限偏序上、含一处坐标差奇性的尖锐充要刻画，显式捕捉内部碰撞与端点权重的竞争，而非把既有定理作类型拼接。三元素链中单位权重时 $s=3/2$ 可积而 $s=2$ 发散；取 $a=1/3, b=1$ 时 $s=1$ 已因端点权重不足而发散，展示了两类阈值各自的作用。
