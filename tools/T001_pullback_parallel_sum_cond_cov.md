# T-001 — PullbackParallelSumCondCov

- **内部盲审**：设计评分 — · 迁移潜力 — · `待评`
- **成熟度**：T1
- **自然语言表述（中文）**：实或复 Hilbert 空间 E,F 上给定有界 H:E→F 和有界自伴半正定 C:E→E、S:F→F。D=condCov(H,C,S) 是唯一有界自伴算子，满足 Re⟨x,Dx⟩=inf_{v∈F} Q(x,v)，Q=Re⟨x-H*v,C(x-H*v)⟩+Re⟨v,Sv⟩。
- **Informal Statement (English)**：Formalizes the generalized conditional covariance operator `condCov H C S` on real or complex Hilbert spaces `E, F` for a bounded linear observation operator `H : E →L[𝕜] F` and bounded positive semidefinite operators `C : E →L[𝕜] E`, `S : F →L[𝕜] F`, without assuming invertibility of the innovation operator `H ∘L C ∘L H† + S`.
- **使用场景**：统一奇异观测、无噪声约束与并联和，避免假设创新协方差可逆。
- **核心优势（设计思路）**：以单侧正则化 Schur 补构造算子，再用变分式交换有限直和上的下确界。矩阵仅经 Bridge.lean 转译。
- **适用边界**：不保证下确界可达、范数收敛或一般状态映射不等式。无限维逆公式须有界可逆；仅断言算子恒等式，不推断任意先验的贝叶斯后验。不主张 DAG 稀疏性。
- **Lean 代码**：[核心](./T001_pullback_parallel_sum_cond_cov/ToolCore.lean) · [首应用](./T001_pullback_parallel_sum_cond_cov/FirstApp.lean)
- **组合来源**：工具实验室 `SF-C1` · Krein 短接算子、Anderson–Duffin 并联和、Anderson–Trapp 短接理论与经典 Schur 补均为先例；贡献在统一形式化接口而非首创算子。
- **内核验证**：leanprover/lean4:v4.36.0 · `task-202612150008-tool-blueprint-2ea12e93` · `SingularKalmanFusion.singularKalmanFusion_main` 依赖 `PullbackParallelSumCondCov.prodNoise_apply`、`PullbackParallelSumCondCov.prodObs_adjoint_apply`、`PullbackParallelSumCondCov.prodNoise_isPositive`、`PullbackParallelSumCondCov.condCov_seq_eq_prod`、`PullbackParallelSumCondCov.condCovQuadForm_bddBelow`、`PullbackParallelSumCondCov.condCov_re_inner_eq_iInf`、`PullbackParallelSumCondCov.condCov_isSelfAdjoint`、`PullbackParallelSumCondCov.condCov_unique`、`PullbackParallelSumCondCov.condCov_isPositive`、`PullbackParallelSumCondCov.condCov_seq_comm`、`PullbackParallelSumCondCov.condCov_le_compress`、`PullbackParallelSumCondCov.condCov_compress_eq_of_denseRange`
- **文献查重**：待核实；不以形式化认定首创。
- **已验证应用**：[首应用](./T001_pullback_parallel_sum_cond_cov/FirstApp.lean) — Statistics/Bayesian/SingularKalmanFusion.lean（拟）：有限多有界线性传感器、半正定先验及块对角半正定噪声，证明递归协方差等于批量值、排列不变、压缩观测不降低结果，并覆盖重复无噪观测实例。
