import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# SF-C1: Pullback Parallel-Sum Conditional Covariance (`ToolCore`)

Formalizes the generalized conditional covariance operator `condCov H C S` on real or complex
Hilbert spaces `E, F` for a bounded linear observation operator `H : E →L[𝕜] F` and bounded
positive semidefinite operators `C : E →L[𝕜] E`, `S : F →L[𝕜] F`, without assuming invertibility
of the innovation operator `H ∘L C ∘L H† + S`.

## Main definitions
* `PullbackParallelSumCondCov.condCovQuadForm`: variational quadratic form
  `Q(x, v) = Re ⟪x - H† v, C (x - H† v)⟫ + Re ⟪v, S v⟫`.
* `PullbackParallelSumCondCov.condCov`: unique bounded self-adjoint operator `D` satisfying
  `Re ⟪x, D x⟫ = ⨅ v : F, Q(x, v)`.

## Main results
* Existence and uniqueness via regularized Schur complements and Vigier's monotone convergence
  theorem (`exists_unique_condCov`, `condCov_re_inner_eq_iInf`, `condCov_unique`).
* Bounds, monotonicity, positive homogeneity, and joint concavity (`condCov_isPositive`,
  `condCov_le_prior`, `condCov_mono`, `condCov_smul`, `condCov_concave`).
* Block-operator positivity characterization and invertible innovation formula
  (`le_condCov_iff_blockOp_isPositive`, `condCov_eq_schur_of_isUnit`).
* Uniformly positive definite inverse formula (`condCov_inv_eq_of_uniformly_pos`) and
  one-sided / two-sided regularization strong convergence (`tendsto_condCov_oneSided`,
  `tendsto_condCov_twoSided`).
* Sequential update = direct-sum batch update and order independence
  (`condCov_seq_eq_prod`, `condCov_seq_comm`).
* Coordinate transformation equivariance and observation compression inequality / equality
  (`condCov_coord_transform`, `condCov_le_compress`, `condCov_compress_eq_of_denseRange`).
* Explicit non-trivial 3D singular observation example (`diag(0, 1/2, 1)`).
-/

noncomputable section

open InnerProductSpace RCLike ContinuousLinearMap Filter Topology
open scoped InnerProduct ComplexOrder NNReal

namespace PullbackParallelSumCondCov

section Helpers

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Generalized Cauchy-Schwarz inequality for a positive operator:
`‖⟪T x, y⟫‖^2 ≤ Re ⟪T x, x⟫ * Re ⟪T y, y⟫`. -/
lemma norm_inner_sq_le_of_isPositive {T : E →L[𝕜] E} (hT : T.IsPositive) (x y : E) :
    ‖⟪T x, y⟫‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫ * RCLike.re ⟪T y, y⟫ := by
  have h_quad : ∀ (c : 𝕜), 0 ≤ RCLike.re ⟪T (x + c • y), x + c • y⟫ := fun c =>
    hT.re_inner_nonneg_left (x + c • y)
  have h_expand : ∀ (c : 𝕜),
      RCLike.re ⟪T (x + c • y), x + c • y⟫ =
        RCLike.re ⟪T x, x⟫ + 2 * RCLike.re (c * ⟪T x, y⟫) + ‖c‖ ^ 2 * RCLike.re ⟪T y, y⟫ := by
    intro c
    have hsym : ⟪T y, x⟫ = starRingEnd 𝕜 ⟪T x, y⟫ := by
      rw [hT.inner_left_eq_inner_right y x, ← inner_conj_symm]
    have h1 : ⟪T (x + c • y), x + c • y⟫ =
        ⟪T x, x⟫ + c * ⟪T x, y⟫ + starRingEnd 𝕜 c * ⟪T y, x⟫ +
          (starRingEnd 𝕜 c * c) * ⟪T y, y⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right]
      ring
    rw [h1, hsym, map_add, map_add, map_add]
    have hconj : RCLike.re (starRingEnd 𝕜 c * starRingEnd 𝕜 ⟪T x, y⟫) = RCLike.re (c * ⟪T x, y⟫) := by
      rw [← map_mul, RCLike.conj_re]
    have hnorm : starRingEnd 𝕜 c * c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.conj_mul, RCLike.ofReal_pow]
    rw [hconj, hnorm, RCLike.re_ofReal_mul]
    ring
  by_cases hxy : ⟪T x, y⟫ = 0
  · rw [hxy, norm_zero, sq, mul_zero]
    exact mul_nonneg (hT.re_inner_nonneg_left x) (hT.re_inner_nonneg_left y)
  · have hpos : 0 < ‖⟪T x, y⟫‖ := norm_pos_iff.mpr hxy
    -- Choose unit phase `u` so that `u * ⟪T x, y⟫ = ‖⟪T x, y⟫‖`
    let u : 𝕜 := ((‖⟪T x, y⟫‖ : ℝ) : 𝕜)⁻¹ * starRingEnd 𝕜 ⟪T x, y⟫
    have hu_mul : u * ⟪T x, y⟫ = ((‖⟪T x, y⟫‖ : ℝ) : 𝕜) := by
      dsimp [u]
      rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_inv,
        ← RCLike.ofReal_mul, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, RCLike.norm_conj,
        inv_mul_cancel₀ hpos.ne']
    have hdisc : ∀ t : ℝ, 0 ≤ RCLike.re ⟪T x, x⟫ + 2 * t * ‖⟪T x, y⟫‖ + t ^ 2 * RCLike.re ⟪T y, y⟫ := by
      intro t
      have h0 := h_quad ((t : 𝕜) * u)
      rw [h_expand] at h0
      have hre : RCLike.re ((t : 𝕜) * u * ⟪T x, y⟫) = t * ‖⟪T x, y⟫‖ := by
        rw [mul_assoc, hu_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have htn : ‖(t : 𝕜) * u‖ ^ 2 = t ^ 2 := by
        rw [norm_mul, hu_norm, mul_one, RCLike.norm_ofReal, sq_abs]
      rw [hre, htn] at h0
      linarith
    by_cases hy0 : RCLike.re ⟪T y, y⟫ = 0
    · exfalso
      have hlin : ∀ t : ℝ, 0 ≤ RCLike.re ⟪T x, x⟫ + 2 * t * ‖⟪T x, y⟫‖ := by
        intro t; simpa [hy0] using hdisc t
      have hbad := hlin (-(RCLike.re ⟪T x, x⟫ + 1) / (2 * ‖⟪T x, y⟫‖))
      have h2pos : 0 < 2 * ‖⟪T x, y⟫‖ := by positivity
      have hcalc : 2 * (-(RCLike.re ⟪T x, x⟫ + 1) / (2 * ‖⟪T x, y⟫‖)) * ‖⟪T x, y⟫‖ =
          -(RCLike.re ⟪T x, x⟫ + 1) := by
        field_simp [hpos.ne']
      linarith
    · have hypos : 0 < RCLike.re ⟪T y, y⟫ := lt_of_le_of_ne (hT.re_inner_nonneg_left y) (Ne.symm hy0)
      have hmin := hdisc (-‖⟪T x, y⟫‖ / RCLike.re ⟪T y, y⟫)
      have hmul := mul_nonneg hmin hypos.le
      have hsimp : (RCLike.re ⟪T x, x⟫ + 2 * (-‖⟪T x, y⟫‖ / RCLike.re ⟪T y, y⟫) * ‖⟪T x, y⟫‖ +
          (-‖⟪T x, y⟫‖ / RCLike.re ⟪T y, y⟫) ^ 2 * RCLike.re ⟪T y, y⟫) * RCLike.re ⟪T y, y⟫ =
          RCLike.re ⟪T x, x⟫ * RCLike.re ⟪T y, y⟫ - ‖⟪T x, y⟫‖ ^ 2 := by
        field_simp [hypos.ne']
        ring
      linarith

/-- Key operator norm-quadratic bound for positive operators dominated by `C`:
if `0 ≤ T ≤ C`, then `‖T x‖^2 ≤ ‖C‖ * Re ⟪T x, x⟫`. -/
lemma norm_apply_sq_le_of_le {T C : E →L[𝕜] E} (hT : T.IsPositive) (hTC : T ≤ C) (x : E) :
    ‖T x‖ ^ 2 ≤ ‖C‖ * RCLike.re ⟪T x, x⟫ := by
  by_cases hTx : T x = 0
  · simp [hTx]
  · have hpos : 0 < ‖T x‖ ^ 2 := by positivity
    have hCS := norm_inner_sq_le_of_isPositive hT x (T x)
    have h_lhs : ‖⟪T x, T x⟫‖ = ‖T x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [h_lhs] at hCS
    have h_le_C : RCLike.re ⟪T (T x), T x⟫ ≤ RCLike.re ⟪C (T x), T x⟫ := by
      have hsub := (ContinuousLinearMap.le_def.mp hTC).re_inner_nonneg_left (T x)
      simp only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at hsub
      exact hsub
    have h_C_bound : RCLike.re ⟪C (T x), T x⟫ ≤ ‖C‖ * ‖T x‖ ^ 2 := by
      calc RCLike.re ⟪C (T x), T x⟫
          ≤ ‖⟪C (T x), T x⟫‖ := RCLike.re_le_norm _
        _ ≤ ‖C (T x)‖ * ‖T x‖ := norm_inner_le_norm _ _
        _ ≤ (‖C‖ * ‖T x‖) * ‖T x‖ := mul_le_mul_of_nonneg_right (C.le_opNorm _) (norm_nonneg _)
        _ = ‖C‖ * ‖T x‖ ^ 2 := by ring
    have h4 : (‖T x‖ ^ 2) * (‖T x‖ ^ 2) ≤ (‖C‖ * RCLike.re ⟪T x, x⟫) * (‖T x‖ ^ 2) := by
      calc (‖T x‖ ^ 2) * (‖T x‖ ^ 2)
          = (‖T x‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ RCLike.re ⟪T x, x⟫ * RCLike.re ⟪T (T x), T x⟫ := hCS
        _ ≤ RCLike.re ⟪T x, x⟫ * (‖C‖ * ‖T x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (h_le_C.trans h_C_bound) (hT.re_inner_nonneg_left x)
        _ = (‖C‖ * RCLike.re ⟪T x, x⟫) * (‖T x‖ ^ 2) := by ring
    exact le_of_mul_le_mul_right h4 hpos

/-- For a positive operator `T`, `‖T x‖^2 ≤ ‖T‖ * Re ⟪T x, x⟫`. -/
lemma norm_apply_sq_le_opNorm_mul_re_inner {T : E →L[𝕜] E} (hT : T.IsPositive) (x : E) :
    ‖T x‖ ^ 2 ≤ ‖T‖ * RCLike.re ⟪T x, x⟫ :=
  norm_apply_sq_le_of_le hT le_rfl x

/-- If `T : E →L[𝕜] E` is uniformly positive definite (`∃ c > 0, ∀ x, c * ‖x‖^2 ≤ Re ⟪T x, x⟫`)
and symmetric, then `T` is a unit (`IsUnit T`). -/
lemma isUnit_of_uniformly_pos {T : E →L[𝕜] E} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫) : IsUnit T := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T (c := ⟨c, hc.le⟩)
    (by exact_mod_cast hc) fun x => ?_
  calc ‖x‖ ^ 2 * (⟨c, hc.le⟩ : ℝ≥0)
      = c * ‖x‖ ^ 2 := by simp [mul_comm]
    _ ≤ RCLike.re ⟪T x, x⟫ := hcoerc x
    _ ≤ ‖⟪T x, x⟫‖ := RCLike.re_le_norm _

/-- Extract the bounded inverse of an `IsUnit` continuous linear map. -/
def invOfIsUnit {A : E →L[𝕜] E} (hA : IsUnit A) : E →L[𝕜] E :=
  (hA.unit⁻¹ : (E →L[𝕜] E)ˣ)

@[simp]
lemma invOfIsUnit_comp {A : E →L[𝕜] E} (hA : IsUnit A) :
    invOfIsUnit hA ∘L A = 1 :=
  hA.unit.inv_mul

@[simp]
lemma comp_invOfIsUnit {A : E →L[𝕜] E} (hA : IsUnit A) :
    A ∘L invOfIsUnit hA = 1 :=
  hA.unit.mul_inv

@[simp]
lemma invOfIsUnit_apply_apply {A : E →L[𝕜] E} (hA : IsUnit A) (x : E) :
    invOfIsUnit hA (A x) = x := by
  change (invOfIsUnit hA ∘L A) x = x
  rw [invOfIsUnit_comp hA]
  rfl

@[simp]
lemma apply_invOfIsUnit_apply {A : E →L[𝕜] E} (hA : IsUnit A) (x : E) :
    A (invOfIsUnit hA x) = x := by
  change (A ∘L invOfIsUnit hA) x = x
  rw [comp_invOfIsUnit hA]
  rfl

/-- The inverse of an invertible positive operator is positive. -/
lemma invOfIsUnit_isPositive {A : E →L[𝕜] E} (hA : A.IsPositive) (hu : IsUnit A) :
    (invOfIsUnit hu).IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · calc ⟪invOfIsUnit hu x, y⟫
        = ⟪invOfIsUnit hu x, A (invOfIsUnit hu y)⟫ := by rw [apply_invOfIsUnit_apply]
      _ = ⟪A (invOfIsUnit hu x), invOfIsUnit hu y⟫ := (hA.isSymmetric _ _).symm
      _ = ⟪x, invOfIsUnit hu y⟫ := by rw [apply_invOfIsUnit_apply]
  · change 0 ≤ RCLike.re ⟪invOfIsUnit hu x, x⟫
    conv_lhs => skip
    have h1 : ⟪invOfIsUnit hu x, x⟫ = ⟪invOfIsUnit hu x, A (invOfIsUnit hu x)⟫ := by
      rw [apply_invOfIsUnit_apply]
    rw [h1]
    exact hA.re_inner_nonneg_right (invOfIsUnit hu x)

/-- For positive `M` and `ε > 0`, `M + (ε : 𝕜) • 1` is positive and invertible. -/
lemma add_pos_smul_one_isPositive {M : F →L[𝕜] F} (hM : M.IsPositive) {ε : ℝ} (hε : 0 ≤ ε) :
    (M + (ε : 𝕜) • (1 : F →L[𝕜] F)).IsPositive := by
  refine hM.add (ContinuousLinearMap.isPositive_one.smul_of_nonneg ?_)
  exact RCLike.ofReal_nonneg.mpr hε

lemma add_pos_smul_one_isUnit {M : F →L[𝕜] F} (hM : M.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (M + (ε : 𝕜) • (1 : F →L[𝕜] F)) := by
  refine isUnit_of_uniformly_pos hε fun v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_left, inner_smul_left, map_add,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  linarith [hM.re_inner_nonneg_left v]

/-- Vigier's theorem for a decreasing sequence of positive operators `0 ≤ A (n+1) ≤ A n ≤ C`:
there exists a bounded positive operator `D` such that `A n x → D x` strongly for all `x`,
`D ≤ A n` for all `n`, and `Re ⟪x, D x⟫ = ⨅ n, Re ⟪x, A n x⟫`. -/
theorem vigier_antitone {A : ℕ → (E →L[𝕜] E)} {C : E →L[𝕜] E}
    (hpos : ∀ n, (A n).IsPositive) (hanti : Antitone A) (hleC : ∀ n, A n ≤ C) :
    ∃ D : E →L[𝕜] E, D.IsPositive ∧ (∀ n, D ≤ A n) ∧
      (∀ x : E, Tendsto (fun n => A n x) atTop (𝓝 (D x))) ∧
      (∀ x : E, RCLike.re ⟪x, D x⟫ = ⨅ n : ℕ, RCLike.re ⟪x, A n x⟫) := by
  have hre_anti : ∀ x : E, Antitone (fun n => RCLike.re ⟪A n x, x⟫) := by
    intro x m n hmn
    have hsub := (ContinuousLinearMap.le_def.mp (hanti hmn)).re_inner_nonneg_left x
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at hsub
    exact hsub
  have hre_bdd : ∀ x : E, BddBelow (Set.range fun n => RCLike.re ⟪A n x, x⟫) := by
    intro x
    exact ⟨0, by rintro _ ⟨n, rfl⟩; exact (hpos n).re_inner_nonneg_left x⟩
  have hre_tendsto : ∀ x : E,
      Tendsto (fun n => RCLike.re ⟪A n x, x⟫) atTop (𝓝 (⨅ n, RCLike.re ⟪A n x, x⟫)) :=
    fun x => tendsto_atTop_ciInf (hre_anti x) (hre_bdd x)
  have hcauchy : ∀ x : E, CauchySeq (fun n => A n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hreC := (hre_tendsto x).cauchySeq
    rw [Metric.cauchySeq_iff] at hreC
    set δ : ℝ := ε ^ 2 / (‖C‖ + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := hreC δ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    have hdiff_pos : (A m - A n).IsPositive := ContinuousLinearMap.le_def.mp (hanti hmn)
    have hdiff_le : A m - A n ≤ C := by
      have h1 : A m - A n ≤ A m := by
        rw [ContinuousLinearMap.le_def]
        simpa using hpos n
      exact h1.trans (hleC m)
    have hsq := norm_apply_sq_le_of_le hdiff_pos hdiff_le x
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub] at hsq
    have hdist : |RCLike.re ⟪A m x, x⟫ - RCLike.re ⟪A n x, x⟫| < δ := by
      simpa [Real.dist_eq] using hN m hm n hn
    have hdiff_lt : RCLike.re ⟪A m x, x⟫ - RCLike.re ⟪A n x, x⟫ < δ :=
      lt_of_le_of_lt (le_abs_self _) hdist
    have hsq_lt : ‖A m x - A n x‖ ^ 2 < ε ^ 2 := by
      calc ‖A m x - A n x‖ ^ 2
          ≤ ‖C‖ * (RCLike.re ⟪A m x, x⟫ - RCLike.re ⟪A n x, x⟫) := hsq
        _ ≤ (‖C‖ + 1) * (RCLike.re ⟪A m x, x⟫ - RCLike.re ⟪A n x, x⟫) := by
            have hnn : 0 ≤ RCLike.re ⟪A m x, x⟫ - RCLike.re ⟪A n x, x⟫ :=
              sub_nonneg.mpr (hre_anti x hmn)
            nlinarith
        _ < (‖C‖ + 1) * δ := mul_lt_mul_of_pos_left hdiff_lt (by positivity)
        _ = ε ^ 2 := by dsimp [δ]; field_simp [(by positivity : ‖C‖ + 1 ≠ 0)]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  have hex : ∀ x : E, ∃ y : E, Tendsto (fun n => A n x) atTop (𝓝 y) :=
    fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  choose Dfun hDfun using hex
  have hD_add : ∀ x y : E, Dfun (x + y) = Dfun x + Dfun y := by
    intro x y
    have h1 : Tendsto (fun n => A n (x + y)) atTop (𝓝 (Dfun x + Dfun y)) := by
      simpa only [map_add] using (hDfun x).add (hDfun y)
    exact tendsto_nhds_unique (hDfun (x + y)) h1
  have hD_smul : ∀ (c : 𝕜) (x : E), Dfun (c • x) = c • Dfun x := by
    intro c x
    have h1 : Tendsto (fun n => A n (c • x)) atTop (𝓝 (c • Dfun x)) := by
      simpa only [map_smul] using (hDfun x).const_smul c
    exact tendsto_nhds_unique (hDfun (c • x)) h1
  have hD_bound : ∀ x : E, ‖Dfun x‖ ≤ ‖C‖ * ‖x‖ := by
    intro x
    have hAn_bound : ∀ n, ‖A n x‖ ≤ ‖C‖ * ‖x‖ := by
      intro n
      have h1 := norm_apply_sq_le_of_le (hpos n) (hleC n) x
      have h2 : RCLike.re ⟪A n x, x⟫ ≤ RCLike.re ⟪C x, x⟫ := by
        have hs := (ContinuousLinearMap.le_def.mp (hleC n)).re_inner_nonneg_left x
        simp only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at hs
        exact hs
      have h3 : RCLike.re ⟪C x, x⟫ ≤ ‖C‖ * ‖x‖ ^ 2 := by
        calc RCLike.re ⟪C x, x⟫
            ≤ ‖⟪C x, x⟫‖ := RCLike.re_le_norm _
          _ ≤ ‖C x‖ * ‖x‖ := norm_inner_le_norm _ _
          _ ≤ (‖C‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (C.le_opNorm x) (norm_nonneg x)
          _ = ‖C‖ * ‖x‖ ^ 2 := by ring
      have hsq : ‖A n x‖ ^ 2 ≤ (‖C‖ * ‖x‖) ^ 2 := by
        calc ‖A n x‖ ^ 2 ≤ ‖C‖ * RCLike.re ⟪A n x, x⟫ := h1
          _ ≤ ‖C‖ * (‖C‖ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg C)
          _ = (‖C‖ * ‖x‖) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg C) (norm_nonneg x))
    exact le_of_tendsto (hDfun x).norm (Eventually.of_forall hAn_bound)
  let D : E →L[𝕜] E := LinearMap.mkContinuous
    { toFun := Dfun
      map_add' := hD_add
      map_smul' := hD_smul }
    ‖C‖ hD_bound
  have hD_tendsto : ∀ x : E, Tendsto (fun n => A n x) atTop (𝓝 (D x)) := hDfun
  have hD_sym : D.IsSymmetric := by
    intro x y
    have h1 : Tendsto (fun n => ⟪A n x, y⟫) atTop (𝓝 ⟪D x, y⟫) :=
      (hD_tendsto x).inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ⟪x, A n y⟫) atTop (𝓝 ⟪x, D y⟫) :=
      tendsto_const_nhds.inner (hD_tendsto y)
    have heq : (fun n => ⟪A n x, y⟫) = (fun n => ⟪x, A n y⟫) := by
      ext n; exact (hpos n).isSymmetric x y
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hD_re_lim : ∀ x : E, RCLike.re ⟪D x, x⟫ = ⨅ n, RCLike.re ⟪A n x, x⟫ := by
    intro x
    have h1 : Tendsto (fun n => RCLike.re ⟪A n x, x⟫) atTop (𝓝 (RCLike.re ⟪D x, x⟫)) :=
      (RCLike.continuous_re.tendsto _).comp ((hD_tendsto x).inner tendsto_const_nhds)
    exact tendsto_nhds_unique h1 (hre_tendsto x)
  have hD_pos : D.IsPositive := by
    refine ⟨hD_sym, fun x => ?_⟩
    change 0 ≤ RCLike.re ⟪D x, x⟫
    rw [hD_re_lim x]
    exact le_ciInf fun n => (hpos n).re_inner_nonneg_left x
  have hD_le : ∀ n, D ≤ A n := by
    intro n
    refine ⟨(hpos n).isSymmetric.sub hD_sym, fun x => ?_⟩
    change 0 ≤ RCLike.re ⟪(A n - D) x, x⟫
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg, hD_re_lim x]
    exact ciInf_le (hre_bdd x) n
  refine ⟨D, hD_pos, hD_le, hD_tendsto, fun x => ?_⟩
  simp_rw [inner_re_symm (𝕜 := 𝕜) x]
  exact hD_re_lim x

end Helpers

section CoreDefinition

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The variational quadratic form defining the conditional covariance operator:
`Q(x, v) = Re ⟪x - H† v, C (x - H† v)⟫ + Re ⟪v, S v⟫`. -/
def condCovQuadForm (H : E →L[𝕜] F) (C : E →L[𝕜] E) (S : F →L[𝕜] F) (x : E) (v : F) : ℝ :=
  RCLike.re ⟪x - (H†) v, C (x - (H†) v)⟫ + RCLike.re ⟪v, S v⟫

/-- The innovation operator `M = H ∘L C ∘L H† + S`. -/
def innovationOp (H : E →L[𝕜] F) (C : E →L[𝕜] E) (S : F →L[𝕜] F) : F →L[𝕜] F :=
  H ∘L C ∘L H† + S

lemma innovationOp_isPositive (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) : (innovationOp H C S).IsPositive :=
  (hC.conj_adjoint H).add hS

lemma condCovQuadForm_nonneg (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) (x : E) (v : F) :
    0 ≤ condCovQuadForm H C S x v :=
  add_nonneg (hC.re_inner_nonneg_right _) (hS.re_inner_nonneg_right _)

lemma condCovQuadForm_bddBelow (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) (x : E) :
    BddBelow (Set.range (condCovQuadForm H C S x)) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact condCovQuadForm_nonneg H hC hS x v⟩

lemma condCovQuadForm_zero (H : E →L[𝕜] F) (C : E →L[𝕜] E) (S : F →L[𝕜] F) (x : E) :
    condCovQuadForm H C S x 0 = RCLike.re ⟪x, C x⟫ := by
  simp [condCovQuadForm]

/-- Expansion of `Q(x, v)` in terms of `M = H C H† + S`. -/
lemma condCovQuadForm_expand (H : E →L[𝕜] F) {C : E →L[𝕜] E} (S : F →L[𝕜] F)
    (hC : C.IsPositive) (x : E) (v : F) :
    condCovQuadForm H C S x v =
      RCLike.re ⟪x, C x⟫ - 2 * RCLike.re ⟪v, H (C x)⟫ +
        RCLike.re ⟪v, innovationOp H C S v⟫ := by
  unfold condCovQuadForm innovationOp
  have h1 : ⟪x - (H†) v, C (x - (H†) v)⟫ =
      ⟪x, C x⟫ - ⟪x, C ((H†) v)⟫ - ⟪(H†) v, C x⟫ + ⟪(H†) v, C ((H†) v)⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h1, map_add, map_sub, map_sub]
  have hcross1 : RCLike.re ⟪x, C ((H†) v)⟫ = RCLike.re ⟪v, H (C x)⟫ := by
    rw [← hC.inner_left_eq_inner_right x ((H†) v), adjoint_inner_right, inner_re_symm]
  have hcross2 : RCLike.re ⟪(H†) v, C x⟫ = RCLike.re ⟪v, H (C x)⟫ := by
    rw [adjoint_inner_left]
  have hquad : RCLike.re ⟪(H†) v, C ((H†) v)⟫ + RCLike.re ⟪v, S v⟫ =
      RCLike.re ⟪v, (H ∘L C ∘L H† + S) v⟫ := by
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, map_add, adjoint_inner_left]
  linarith

/-- Completing the square when the innovation operator `M = H C H† + S` is invertible. -/
lemma condCovQuadForm_complete_square (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) (hu : IsUnit (innovationOp H C S))
    (x : E) (v : F) :
    let M := innovationOp H C S
    let Minv := invOfIsUnit hu
    let D := C - C ∘L H† ∘L Minv ∘L H ∘L C
    let v₀ := Minv (H (C x))
    condCovQuadForm H C S x v =
      RCLike.re ⟪x, D x⟫ + RCLike.re ⟪v - v₀, M (v - v₀)⟫ := by
  intro M Minv D v₀
  have hM : M.IsPositive := innovationOp_isPositive H hC hS
  have hMv0 : M v₀ = H (C x) := apply_invOfIsUnit_apply hu (H (C x))
  have hexp := condCovQuadForm_expand H S hC x v
  have hD : RCLike.re ⟪x, D x⟫ = RCLike.re ⟪x, C x⟫ - RCLike.re ⟪v₀, M v₀⟫ := by
    dsimp [D, v₀]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      inner_sub_right, map_sub]
    congr 1
    rw [hMv0, ← hC.inner_left_eq_inner_right x, adjoint_inner_right, inner_re_symm]
  have hsq : RCLike.re ⟪v - v₀, M (v - v₀)⟫ =
      RCLike.re ⟪v, M v⟫ - 2 * RCLike.re ⟪v, H (C x)⟫ + RCLike.re ⟪v₀, M v₀⟫ := by
    have h2 : ⟪v - v₀, M (v - v₀)⟫ =
        ⟪v, M v⟫ - ⟪v, M v₀⟫ - ⟪v₀, M v⟫ + ⟪v₀, M v₀⟫ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [h2, map_add, map_sub, map_sub]
    have hsym : RCLike.re ⟪v₀, M v⟫ = RCLike.re ⟪v, M v₀⟫ := by
      rw [← hM.inner_left_eq_inner_right v₀ v, inner_re_symm]
    rw [hsym, hMv0]
    ring
  linarith

/-- When `M = H C H† + S` is invertible, the Schur complement `C - C H† M⁻¹ H C` is self-adjoint
and achieves the exact variational infimum. -/
lemma schur_re_inner_eq_iInf_of_isUnit (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) (hu : IsUnit (innovationOp H C S)) :
    let D := C - C ∘L H† ∘L invOfIsUnit hu ∘L H ∘L C
    IsSelfAdjoint D ∧ ∀ x : E, RCLike.re ⟪x, D x⟫ = ⨅ v : F, condCovQuadForm H C S x v := by
  intro D
  have hM : (innovationOp H C S).IsPositive := innovationOp_isPositive H hC hS
  have hMinv : (invOfIsUnit hu).IsPositive := invOfIsUnit_isPositive hM hu
  have hD_sa : IsSelfAdjoint D := by
    have hterm : (C ∘L H† ∘L invOfIsUnit hu ∘L H ∘L C).IsPositive := by
      have h1 : ((H ∘L C)† ∘L invOfIsUnit hu ∘L (H ∘L C)).IsPositive :=
        hMinv.adjoint_conj (H ∘L C)
      have h2 : (H ∘L C)† = C ∘L H† := by
        rw [ContinuousLinearMap.adjoint_comp, hC.isSelfAdjoint.adjoint_eq]
      simpa only [h2, ContinuousLinearMap.comp_assoc] using h1
    exact hC.isSelfAdjoint.sub hterm.isSelfAdjoint
  refine ⟨hD_sa, fun x => ?_⟩
  apply le_antisymm
  · refine le_ciInf fun v => ?_
    rw [condCovQuadForm_complete_square H hC hS hu x v]
    linarith [hM.re_inner_nonneg_right (v - invOfIsUnit hu (H (C x)))]
  · calc ⨅ v : F, condCovQuadForm H C S x v
        ≤ condCovQuadForm H C S x (invOfIsUnit hu (H (C x))) :=
          ciInf_le (condCovQuadForm_bddBelow H hC hS x) _
      _ = RCLike.re ⟪x, D x⟫ := by
          rw [condCovQuadForm_complete_square H hC hS hu x (invOfIsUnit hu (H (C x)))]
          simp [D]

/-- Regularized Schur complement `D_ε = C - C H† (M + ε I)⁻¹ H C` for `ε > 0`. -/
def condCovReg (H : E →L[𝕜] F) (C : E →L[𝕜] E) (S : F →L[𝕜] F)
    (hC : C.IsPositive) (hS : S.IsPositive) {ε : ℝ} (hε : 0 < ε) : E →L[𝕜] E :=
  have hu : IsUnit (innovationOp H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F))) := by
    have hM := innovationOp_isPositive H hC hS
    have heq : innovationOp H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) =
        innovationOp H C S + (ε : 𝕜) • (1 : F →L[𝕜] F) := by
      simp [innovationOp, add_assoc]
    rw [heq]
    exact add_pos_smul_one_isUnit hM hε
  C - C ∘L H† ∘L invOfIsUnit hu ∘L H ∘L C

lemma condCovReg_re_inner_eq_iInf (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) {ε : ℝ} (hε : 0 < ε) (x : E) :
    RCLike.re ⟪x, condCovReg H C S hC hS hε x⟫ =
      ⨅ v : F, (condCovQuadForm H C S x v + ε * ‖v‖ ^ 2) := by
  have hSε : (S + (ε : 𝕜) • (1 : F →L[𝕜] F)).IsPositive := add_pos_smul_one_isPositive hS hε.le
  have hu : IsUnit (innovationOp H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F))) := by
    have heq : innovationOp H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) =
        innovationOp H C S + (ε : 𝕜) • (1 : F →L[𝕜] F) := by
      simp [innovationOp, add_assoc]
    rw [heq]
    exact add_pos_smul_one_isUnit (innovationOp_isPositive H hC hS) hε
  have h := (schur_re_inner_eq_iInf_of_isUnit H hC hSε hu).2 x
  have hD : condCovReg H C S hC hS hε = C - C ∘L H† ∘L invOfIsUnit hu ∘L H ∘L C := rfl
  rw [hD, h]
  congr 1; ext v
  simp only [condCovQuadForm, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
    inner_smul_right, map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, add_assoc]

lemma condCovReg_isPositive (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    (condCovReg H C S hC hS hε).IsPositive := by
  have hSε : (S + (ε : 𝕜) • (1 : F →L[𝕜] F)).IsPositive := add_pos_smul_one_isPositive hS hε.le
  have hu : IsUnit (innovationOp H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F))) := by
    have heq : innovationOp H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) =
        innovationOp H C S + (ε : 𝕜) • (1 : F →L[𝕜] F) := by
      simp [innovationOp, add_assoc]
    rw [heq]
    exact add_pos_smul_one_isUnit (innovationOp_isPositive H hC hS) hε
  have hsa := (schur_re_inner_eq_iInf_of_isUnit H hC hSε hu).1
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨hsa, fun x => ?_⟩
  change 0 ≤ RCLike.re ⟪condCovReg H C S hC hS hε x, x⟫
  rw [inner_re_symm, condCovReg_re_inner_eq_iInf H hC hS hε x]
  refine le_ciInf fun v => add_nonneg (condCovQuadForm_nonneg H hC hS x v) (by positivity)

lemma condCovReg_le_prior (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    condCovReg H C S hC hS hε ≤ C := by
  have hpos := condCovReg_isPositive H hC hS hε
  refine ⟨hC.isSymmetric.sub hpos.isSymmetric, fun x => ?_⟩
  change 0 ≤ RCLike.re ⟪(C - condCovReg H C S hC hS hε) x, x⟫
  simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg]
  rw [inner_re_symm (𝕜 := 𝕜) _ x, inner_re_symm (𝕜 := 𝕜) (C x) x,
    condCovReg_re_inner_eq_iInf H hC hS hε x]
  have hbdd : BddBelow (Set.range fun v : F => condCovQuadForm H C S x v + ε * ‖v‖ ^ 2) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact add_nonneg (condCovQuadForm_nonneg H hC hS x v) (by positivity)⟩
  calc ⨅ v : F, (condCovQuadForm H C S x v + ε * ‖v‖ ^ 2)
      ≤ condCovQuadForm H C S x 0 + ε * ‖(0 : F)‖ ^ 2 := ciInf_le hbdd 0
    _ = RCLike.re ⟪x, C x⟫ := by simp [condCovQuadForm_zero]

lemma condCovReg_mono (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hle : ε₁ ≤ ε₂) :
    condCovReg H C S hC hS hε₁ ≤ condCovReg H C S hC hS hε₂ := by
  have hp1 := condCovReg_isPositive H hC hS hε₁
  have hp2 := condCovReg_isPositive H hC hS hε₂
  refine ⟨hp2.isSymmetric.sub hp1.isSymmetric, fun x => ?_⟩
  change 0 ≤ RCLike.re ⟪(condCovReg H C S hC hS hε₂ - condCovReg H C S hC hS hε₁) x, x⟫
  simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg]
  rw [inner_re_symm (𝕜 := 𝕜) _ x, inner_re_symm (𝕜 := 𝕜) _ x,
    condCovReg_re_inner_eq_iInf H hC hS hε₁ x, condCovReg_re_inner_eq_iInf H hC hS hε₂ x]
  have hbdd1 : BddBelow (Set.range fun v : F => condCovQuadForm H C S x v + ε₁ * ‖v‖ ^ 2) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact add_nonneg (condCovQuadForm_nonneg H hC hS x v) (by positivity)⟩
  refine le_ciInf fun v => (ciInf_le hbdd1 v).trans ?_
  gcongr

/-- **Existence and uniqueness** of the conditional covariance operator `D = condCov(H, C, S)`
via regularized Schur complements and Vigier's theorem. -/
theorem exists_unique_condCov (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) :
    ∃! D : E →L[𝕜] E, IsSelfAdjoint D ∧
      ∀ x : E, RCLike.re ⟪x, D x⟫ = ⨅ v : F, condCovQuadForm H C S x v := by
  let ε : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp [ε]; positivity
  let A : ℕ → (E →L[𝕜] E) := fun n => condCovReg H C S hC hS (hε_pos n)
  have hA_pos : ∀ n, (A n).IsPositive := fun n => condCovReg_isPositive H hC hS (hε_pos n)
  have hA_leC : ∀ n, A n ≤ C := fun n => condCovReg_le_prior H hC hS (hε_pos n)
  have hA_anti : Antitone A := by
    intro m n hmn
    apply condCovReg_mono H hC hS (hε_pos n) (hε_pos m)
    dsimp [ε]
    gcongr
  obtain ⟨D, hD_pos, _, _, hD_inf⟩ := vigier_antitone hA_pos hA_anti hA_leC
  have hD_var : ∀ x : E, RCLike.re ⟪x, D x⟫ = ⨅ v : F, condCovQuadForm H C S x v := by
    intro x
    rw [hD_inf x]
    have hA_eq : ∀ n, RCLike.re ⟪x, A n x⟫ =
        ⨅ v : F, (condCovQuadForm H C S x v + ε n * ‖v‖ ^ 2) :=
      fun n => condCovReg_re_inner_eq_iInf H hC hS (hε_pos n) x
    simp_rw [hA_eq]
    apply le_antisymm
    · refine le_ciInf fun v => ?_
      -- For every `v`, `⨅ n, ⨅ u, (Q(x, u) + ε n * ‖u‖^2) ≤ ⨅ n, (Q(x, v) + ε n * ‖v‖^2) = Q(x, v)`
      have hbdd_n : BddBelow (Set.range fun n : ℕ =>
          ⨅ u : F, (condCovQuadForm H C S x u + ε n * ‖u‖ ^ 2)) :=
        ⟨0, by
          rintro _ ⟨n, rfl⟩
          exact le_ciInf fun u => add_nonneg (condCovQuadForm_nonneg H hC hS x u) (by positivity)⟩
      have hle_n : ∀ n : ℕ,
          (⨅ m : ℕ, ⨅ u : F, (condCovQuadForm H C S x u + ε m * ‖u‖ ^ 2)) ≤
            condCovQuadForm H C S x v + ε n * ‖v‖ ^ 2 := by
        intro n
        have hbdd_u : BddBelow (Set.range fun u : F =>
            condCovQuadForm H C S x u + ε n * ‖u‖ ^ 2) :=
          ⟨0, by rintro _ ⟨u, rfl⟩; exact add_nonneg (condCovQuadForm_nonneg H hC hS x u) (by positivity)⟩
        exact (ciInf_le hbdd_n n).trans (ciInf_le hbdd_u v)
      have htend : Tendsto (fun n : ℕ => condCovQuadForm H C S x v + ε n * ‖v‖ ^ 2)
          atTop (𝓝 (condCovQuadForm H C S x v)) := by
        have h0 : Tendsto (fun n : ℕ => ε n) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add (h0.mul_const (‖v‖ ^ 2))
      exact ge_of_tendsto htend (Eventually.of_forall hle_n)
    · refine le_ciInf fun n => le_ciInf fun v => ?_
      have hle : condCovQuadForm H C S x v ≤ condCovQuadForm H C S x v + ε n * ‖v‖ ^ 2 := by
        linarith [mul_nonneg (hε_pos n).le (sq_nonneg ‖v‖)]
      exact (ciInf_le (condCovQuadForm_bddBelow H hC hS x) v).trans hle
  refine ⟨D, ⟨hD_pos.isSelfAdjoint, hD_var⟩, ?_⟩
  rintro D' ⟨hD'_sa, hD'_var⟩
  have hle1 : D' ≤ D := by
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hD_pos.isSelfAdjoint.sub hD'_sa, fun x => ?_⟩
    change 0 ≤ RCLike.re ⟪(D - D') x, x⟫
    simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg]
    rw [inner_re_symm (𝕜 := 𝕜) (D x) x, inner_re_symm (𝕜 := 𝕜) (D' x) x, hD_var x, hD'_var x]
  have hle2 : D ≤ D' := by
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hD'_sa.sub hD_pos.isSelfAdjoint, fun x => ?_⟩
    change 0 ≤ RCLike.re ⟪(D' - D) x, x⟫
    simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg]
    rw [inner_re_symm (𝕜 := 𝕜) (D x) x, inner_re_symm (𝕜 := 𝕜) (D' x) x, hD_var x, hD'_var x]
  exact le_antisymm hle1 hle2

/-- The generalized conditional covariance operator `condCov H C S`.
When `C` and `S` are positive, it is the unique bounded self-adjoint operator satisfying
`Re ⟪x, condCov H C S x⟫ = ⨅ v : F, condCovQuadForm H C S x v`. -/
def condCov (H : E →L[𝕜] F) (C : E →L[𝕜] E) (S : F →L[𝕜] F) : E →L[𝕜] E :=
  @dite _ (C.IsPositive ∧ S.IsPositive) (Classical.propDecidable _)
    (fun h => (exists_unique_condCov H h.1 h.2).choose)
    (fun _ => 0)

lemma condCov_isSelfAdjoint {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) :
    IsSelfAdjoint (condCov H C S) := by
  rw [condCov, dif_pos ⟨hC, hS⟩]
  exact (exists_unique_condCov H hC hS).choose_spec.1.1

lemma condCov_re_inner_eq_iInf {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) (x : E) :
    RCLike.re ⟪x, condCov H C S x⟫ = ⨅ v : F, condCovQuadForm H C S x v := by
  rw [condCov, dif_pos ⟨hC, hS⟩]
  exact (exists_unique_condCov H hC hS).choose_spec.1.2 x

/-- Uniqueness characterization of `condCov H C S`. -/
theorem condCov_unique {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) {D : E →L[𝕜] E}
    (hD_sa : IsSelfAdjoint D)
    (hD_var : ∀ x : E, RCLike.re ⟪x, D x⟫ = ⨅ v : F, condCovQuadForm H C S x v) :
    D = condCov H C S := by
  rw [condCov, dif_pos ⟨hC, hS⟩]
  exact (exists_unique_condCov H hC hS).choose_spec.2 D ⟨hD_sa, hD_var⟩

end CoreDefinition

section CoreProperties

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Helper: for self-adjoint `A, B`, `A ≤ B ↔ ∀ x, Re ⟪x, A x⟫ ≤ Re ⟪x, B x⟫`. -/
lemma le_iff_re_inner_le {A B : E →L[𝕜] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ x : E, RCLike.re ⟪x, A x⟫ ≤ RCLike.re ⟪x, B x⟫ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨fun h x => ?_, fun h => ⟨hB.sub hA, fun x => ?_⟩⟩
  · have hx := h.2 x
    change 0 ≤ RCLike.re ⟪(B - A) x, x⟫ at hx
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at hx
    rwa [inner_re_symm (𝕜 := 𝕜) (A x) x, inner_re_symm (𝕜 := 𝕜) (B x) x] at hx
  · change 0 ≤ RCLike.re ⟪(B - A) x, x⟫
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg]
    rw [inner_re_symm (𝕜 := 𝕜) (A x) x, inner_re_symm (𝕜 := 𝕜) (B x) x]
    exact h x

/-- `0 ≤ condCov H C S`. -/
theorem condCov_isPositive {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) :
    (condCov H C S).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨condCov_isSelfAdjoint hC hS, fun x => ?_⟩
  change 0 ≤ RCLike.re ⟪condCov H C S x, x⟫
  rw [inner_re_symm, condCov_re_inner_eq_iInf hC hS x]
  exact le_ciInf fun v => condCovQuadForm_nonneg H hC hS x v

theorem zero_le_condCov {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) :
    0 ≤ condCov H C S :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (condCov_isPositive hC hS)

/-- `condCov H C S ≤ C`. -/
theorem condCov_le_prior {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) :
    condCov H C S ≤ C := by
  rw [le_iff_re_inner_le (condCov_isSelfAdjoint hC hS) hC.isSelfAdjoint]
  intro x
  rw [condCov_re_inner_eq_iInf hC hS x]
  calc ⨅ v : F, condCovQuadForm H C S x v
      ≤ condCovQuadForm H C S x 0 := ciInf_le (condCovQuadForm_bddBelow H hC hS x) 0
    _ = RCLike.re ⟪x, C x⟫ := condCovQuadForm_zero H C S x

/-- Monotonicity of `condCov H C S` in `(C, S)`. -/
theorem condCov_mono {H : E →L[𝕜] F} {C₁ C₂ : E →L[𝕜] E} {S₁ S₂ : F →L[𝕜] F}
    (hC₁ : C₁.IsPositive) (hS₁ : S₁.IsPositive)
    (hC : C₁ ≤ C₂) (hS : S₁ ≤ S₂) :
    condCov H C₁ S₁ ≤ condCov H C₂ S₂ := by
  have hC₂ : C₂.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp
    ((ContinuousLinearMap.nonneg_iff_isPositive.mpr hC₁).trans hC)
  have hS₂ : S₂.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp
    ((ContinuousLinearMap.nonneg_iff_isPositive.mpr hS₁).trans hS)
  rw [le_iff_re_inner_le (condCov_isSelfAdjoint hC₁ hS₁) (condCov_isSelfAdjoint hC₂ hS₂)]
  intro x
  rw [condCov_re_inner_eq_iInf hC₁ hS₁ x, condCov_re_inner_eq_iInf hC₂ hS₂ x]
  refine le_ciInf fun v => (ciInf_le (condCovQuadForm_bddBelow H hC₁ hS₁ x) v).trans ?_
  unfold condCovQuadForm
  have hC' := (le_iff_re_inner_le hC₁.isSelfAdjoint hC₂.isSelfAdjoint).mp hC (x - (H†) v)
  have hS' := (le_iff_re_inner_le hS₁.isSelfAdjoint hS₂.isSelfAdjoint).mp hS v
  linarith

/-- Positive homogeneity: `condCov H (t • C) (t • S) = t • condCov H C S` for `t ≥ 0`. -/
theorem condCov_smul {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) {t : ℝ} (ht : 0 ≤ t) :
    condCov H ((t : 𝕜) • C) ((t : 𝕜) • S) = (t : 𝕜) • condCov H C S := by
  have htK : (0 : 𝕜) ≤ (t : 𝕜) := RCLike.ofReal_nonneg.mpr ht
  have htC : ((t : 𝕜) • C).IsPositive := hC.smul_of_nonneg htK
  have htS : ((t : 𝕜) • S).IsPositive := hS.smul_of_nonneg htK
  symm
  refine condCov_unique htC htS ((condCov_isPositive hC hS).smul_of_nonneg htK).isSelfAdjoint fun x => ?_
  have hquad : ∀ v : F, condCovQuadForm H ((t : 𝕜) • C) ((t : 𝕜) • S) x v =
      t * condCovQuadForm H C S x v := by
    intro v
    simp only [condCovQuadForm, ContinuousLinearMap.smul_apply, inner_smul_right,
      RCLike.re_ofReal_mul]
    ring
  simp_rw [hquad]
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, RCLike.re_ofReal_mul,
    condCov_re_inner_eq_iInf hC hS x]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [Real.mul_iInf_of_nonneg ht_pos.le]

/-- Superadditivity of `condCov` in `(C, S)`. -/
theorem condCov_superadd {H : E →L[𝕜] F} {C₁ C₂ : E →L[𝕜] E} {S₁ S₂ : F →L[𝕜] F}
    (hC₁ : C₁.IsPositive) (hS₁ : S₁.IsPositive)
    (hC₂ : C₂.IsPositive) (hS₂ : S₂.IsPositive) :
    condCov H C₁ S₁ + condCov H C₂ S₂ ≤ condCov H (C₁ + C₂) (S₁ + S₂) := by
  have hC12 : (C₁ + C₂).IsPositive := hC₁.add hC₂
  have hS12 : (S₁ + S₂).IsPositive := hS₁.add hS₂
  rw [le_iff_re_inner_le
    ((condCov_isSelfAdjoint hC₁ hS₁).add (condCov_isSelfAdjoint hC₂ hS₂))
    (condCov_isSelfAdjoint hC12 hS12)]
  intro x
  simp only [ContinuousLinearMap.add_apply, inner_add_right, map_add,
    condCov_re_inner_eq_iInf hC₁ hS₁ x, condCov_re_inner_eq_iInf hC₂ hS₂ x,
    condCov_re_inner_eq_iInf hC12 hS12 x]
  refine le_ciInf fun v => ?_
  have h1 := ciInf_le (condCovQuadForm_bddBelow H hC₁ hS₁ x) v
  have h2 := ciInf_le (condCovQuadForm_bddBelow H hC₂ hS₂ x) v
  have hadd : condCovQuadForm H (C₁ + C₂) (S₁ + S₂) x v =
      condCovQuadForm H C₁ S₁ x v + condCovQuadForm H C₂ S₂ x v := by
    simp only [condCovQuadForm, add_apply, inner_add_right, map_add]
    ring
  linarith

/-- Joint concavity of `condCov` in `(C, S)`. -/
theorem condCov_concave {H : E →L[𝕜] F} {C₁ C₂ : E →L[𝕜] E} {S₁ S₂ : F →L[𝕜] F}
    (hC₁ : C₁.IsPositive) (hS₁ : S₁.IsPositive)
    (hC₂ : C₂.IsPositive) (hS₂ : S₂.IsPositive)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t : 𝕜) • condCov H C₁ S₁ + ((1 - t : ℝ) : 𝕜) • condCov H C₂ S₂ ≤
      condCov H ((t : 𝕜) • C₁ + ((1 - t : ℝ) : 𝕜) • C₂)
        ((t : 𝕜) • S₁ + ((1 - t : ℝ) : 𝕜) • S₂) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [← condCov_smul hC₁ hS₁ ht0, ← condCov_smul hC₂ hS₂ h1t]
  exact condCov_superadd
    (hC₁.smul_of_nonneg (RCLike.ofReal_nonneg.mpr ht0))
    (hS₁.smul_of_nonneg (RCLike.ofReal_nonneg.mpr ht0))
    (hC₂.smul_of_nonneg (RCLike.ofReal_nonneg.mpr h1t))
    (hS₂.smul_of_nonneg (RCLike.ofReal_nonneg.mpr h1t))

/-- Block operator `[[A, B₁], [B₂, M]]` on `WithLp 2 (E × F)`. -/
def blockOp (A : E →L[𝕜] E) (B₁ : F →L[𝕜] E) (B₂ : E →L[𝕜] F) (M : F →L[𝕜] F) :
    WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
    ((A ∘L WithLp.fstL 2 𝕜 E F + B₁ ∘L WithLp.sndL 2 𝕜 E F).prod
      (B₂ ∘L WithLp.fstL 2 𝕜 E F + M ∘L WithLp.sndL 2 𝕜 E F))

@[simp]
lemma blockOp_apply (A : E →L[𝕜] E) (B₁ : F →L[𝕜] E) (B₂ : E →L[𝕜] F) (M : F →L[𝕜] F)
    (p : WithLp 2 (E × F)) :
    blockOp A B₁ B₂ M p =
      WithLp.toLp 2 (A (WithLp.ofLp p).1 + B₁ (WithLp.ofLp p).2,
        B₂ (WithLp.ofLp p).1 + M (WithLp.ofLp p).2) := rfl

/-- Block-operator positivity characterization: for self-adjoint `X`,
`X ≤ condCov H C S` iff the block operator `[[C - X, C H†], [H C, H C H† + S]]` is positive. -/
theorem le_condCov_iff_blockOp_isPositive {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) {X : E →L[𝕜] E} (hX : IsSelfAdjoint X) :
    X ≤ condCov H C S ↔
      (blockOp (C - X) (C ∘L H†) (H ∘L C) (innovationOp H C S)).IsPositive := by
  have hM : (innovationOp H C S).IsPositive := innovationOp_isPositive H hC hS
  have hCX_sym : (C - X).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hC.isSelfAdjoint.sub hX))
  have hblock_sym : (blockOp (C - X) (C ∘L H†) (H ∘L C) (innovationOp H C S)).IsSymmetric := by
    intro p q
    simp only [WithLp.prod_inner_apply, ContinuousLinearMap.coe_coe, blockOp_apply,
      WithLp.ofLp_toLp, inner_add_left, inner_add_right, ContinuousLinearMap.comp_apply]
    have h1 : ⟪(C - X) (WithLp.ofLp p).1, (WithLp.ofLp q).1⟫ =
        ⟪(WithLp.ofLp p).1, (C - X) (WithLp.ofLp q).1⟫ := hCX_sym _ _
    have h2 : ⟪C ((H†) (WithLp.ofLp p).2), (WithLp.ofLp q).1⟫ =
        ⟪(WithLp.ofLp p).2, H (C (WithLp.ofLp q).1)⟫ := by
      rw [hC.inner_left_eq_inner_right, adjoint_inner_left]
    have h3 : ⟪H (C (WithLp.ofLp p).1), (WithLp.ofLp q).2⟫ =
        ⟪(WithLp.ofLp p).1, C ((H†) (WithLp.ofLp q).2)⟫ := by
      rw [← adjoint_inner_right, hC.inner_left_eq_inner_right]
    have h4 : ⟪innovationOp H C S (WithLp.ofLp p).2, (WithLp.ofLp q).2⟫ =
        ⟪(WithLp.ofLp p).2, innovationOp H C S (WithLp.ofLp q).2⟫ :=
      hM.inner_left_eq_inner_right _ _
    rw [h1, h2, h3, h4]
    ring
  have hquad_id : ∀ (x : E) (v : F),
      RCLike.re ⟪WithLp.toLp 2 (x, -v),
        blockOp (C - X) (C ∘L H†) (H ∘L C) (innovationOp H C S) (WithLp.toLp 2 (x, -v))⟫ =
      condCovQuadForm H C S x v - RCLike.re ⟪x, X x⟫ := by
    intro x v
    rw [condCovQuadForm_expand H S hC x v]
    simp only [WithLp.prod_inner_apply, blockOp_apply, WithLp.ofLp_toLp,
      sub_apply, ContinuousLinearMap.comp_apply, map_neg,
      inner_add_right, inner_sub_right, inner_neg_left, inner_neg_right, neg_neg,
      map_add, map_sub, map_neg]
    have hcross : RCLike.re ⟪x, C ((H†) v)⟫ = RCLike.re ⟪v, H (C x)⟫ := by
      rw [← hC.inner_left_eq_inner_right x ((H†) v), adjoint_inner_right, inner_re_symm]
    linarith
  rw [le_iff_re_inner_le hX (condCov_isSelfAdjoint hC hS)]
  constructor
  · intro hle
    refine ⟨hblock_sym, fun p => ?_⟩
    change 0 ≤ RCLike.re ⟪blockOp (C - X) (C ∘L H†) (H ∘L C) (innovationOp H C S) p, p⟫
    rw [inner_re_symm]
    have hp : p = WithLp.toLp 2 ((WithLp.ofLp p).1, -(-(WithLp.ofLp p).2)) := by
      rw [neg_neg]
    rw [hp, hquad_id]
    have h1 := hle (WithLp.ofLp p).1
    rw [condCov_re_inner_eq_iInf hC hS] at h1
    have h2 := ciInf_le (condCovQuadForm_bddBelow H hC hS (WithLp.ofLp p).1) (-(WithLp.ofLp p).2)
    linarith
  · intro hpos x
    rw [condCov_re_inner_eq_iInf hC hS x]
    refine le_ciInf fun v => ?_
    have hp := hpos.re_inner_nonneg_right (WithLp.toLp 2 (x, -v))
    rw [hquad_id x v] at hp
    linarith

/-- When the innovation operator `M = H C H† + S` is boundedly invertible,
`condCov H C S = C - C ∘L H† ∘L M⁻¹ ∘L H ∘L C`. -/
theorem condCov_eq_schur_of_isUnit {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) (hu : IsUnit (innovationOp H C S)) :
    condCov H C S = C - C ∘L H† ∘L invOfIsUnit hu ∘L H ∘L C := by
  symm
  have h := schur_re_inner_eq_iInf_of_isUnit H hC hS hu
  exact condCov_unique hC hS h.1 h.2

/-- When `C` and `S` are uniformly positive definite, `D = condCov H C S` is uniformly positive
definite (hence invertible) and satisfies `D⁻¹ = C⁻¹ + H† ∘L S⁻¹ ∘L H`. -/
theorem condCov_inv_eq_of_uniformly_pos {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive)
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hC_unif : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, C x⟫)
    (hS_unif : ∀ v : F, s * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, S v⟫) :
    have huC : IsUnit C := isUnit_of_uniformly_pos hc (fun x => by rw [inner_re_symm]; exact hC_unif x)
    have huS : IsUnit S := isUnit_of_uniformly_pos hs (fun v => by rw [inner_re_symm]; exact hS_unif v)
    ∃ (d : ℝ), 0 < d ∧ (∀ x : E, d * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, condCov H C S x⟫) ∧
      ∃ (huD : IsUnit (condCov H C S)),
        invOfIsUnit huD = invOfIsUnit huC + H† ∘L invOfIsUnit huS ∘L H := by
  have huC : IsUnit C := isUnit_of_uniformly_pos hc (fun x => by rw [inner_re_symm]; exact hC_unif x)
  have huS : IsUnit S := isUnit_of_uniformly_pos hs (fun v => by rw [inner_re_symm]; exact hS_unif v)
  have huM : IsUnit (innovationOp H C S) := by
    refine isUnit_of_uniformly_pos hs fun v => ?_
    rw [inner_re_symm]
    have h1 := (hC.conj_adjoint H).re_inner_nonneg_right v
    have h2 := hS_unif v
    simp only [innovationOp, ContinuousLinearMap.add_apply, inner_add_right, map_add]
    linarith
  have hD_eq : condCov H C S = C - C ∘L H† ∘L invOfIsUnit huM ∘L H ∘L C :=
    condCov_eq_schur_of_isUnit hC hS huM
  set A : E →L[𝕜] E := invOfIsUnit huC + H† ∘L invOfIsUnit huS ∘L H
  have hAD : A ∘L condCov H C S = 1 := by
    rw [hD_eq]
    have hM_def : innovationOp H C S = H ∘L C ∘L H† + S := rfl
    have hkey : invOfIsUnit huS ∘L H ∘L C - invOfIsUnit huM ∘L H ∘L C -
        invOfIsUnit huS ∘L H ∘L C ∘L H† ∘L invOfIsUnit huM ∘L H ∘L C = 0 := by
      have hsub : innovationOp H C S - S - H ∘L C ∘L H† = 0 := by
        rw [hM_def]; abel
      have honeL : ∀ (f : E →L[𝕜] F), (1 : F →L[𝕜] F) ∘L f = f := fun f => by ext y; rfl
      calc invOfIsUnit huS ∘L H ∘L C - invOfIsUnit huM ∘L H ∘L C -
              invOfIsUnit huS ∘L H ∘L C ∘L H† ∘L invOfIsUnit huM ∘L H ∘L C
          = invOfIsUnit huS ∘L (innovationOp H C S - S - H ∘L C ∘L H†) ∘L
              invOfIsUnit huM ∘L H ∘L C := by
            simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
              ContinuousLinearMap.comp_assoc]
            rw [← ContinuousLinearMap.comp_assoc (innovationOp H C S),
              comp_invOfIsUnit huM, honeL,
              ← ContinuousLinearMap.comp_assoc (invOfIsUnit huS) S,
              invOfIsUnit_comp huS, honeL]
        _ = 0 := by rw [hsub, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    have honeL : ∀ (f : E →L[𝕜] E), (1 : E →L[𝕜] E) ∘L f = f := fun f => by ext y; rfl
    dsimp [A]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (invOfIsUnit huC) C, invOfIsUnit_comp huC, honeL]
    have h1 : (1 : E →L[𝕜] E) + H† ∘L invOfIsUnit huS ∘L H ∘L C -
        (H† ∘L invOfIsUnit huM ∘L H ∘L C +
          H† ∘L invOfIsUnit huS ∘L H ∘L C ∘L H† ∘L invOfIsUnit huM ∘L H ∘L C) =
        1 + H† ∘L (invOfIsUnit huS ∘L H ∘L C - invOfIsUnit huM ∘L H ∘L C -
          invOfIsUnit huS ∘L H ∘L C ∘L H† ∘L invOfIsUnit huM ∘L H ∘L C) := by
      simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]
      abel
    rw [h1, hkey, ContinuousLinearMap.comp_zero, add_zero]
  have hDA : condCov H C S ∘L A = 1 := by
    have hA_sa : IsSelfAdjoint A := by
      refine (invOfIsUnit_isPositive hC huC).isSelfAdjoint.add ?_
      exact ((invOfIsUnit_isPositive hS huS).adjoint_conj H).isSelfAdjoint
    have hD_sa : IsSelfAdjoint (condCov H C S) := condCov_isSelfAdjoint hC hS
    have hadj := congrArg ContinuousLinearMap.adjoint hAD
    rw [ContinuousLinearMap.adjoint_comp, hA_sa.adjoint_eq, hD_sa.adjoint_eq,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
      ← ContinuousLinearMap.one_def] at hadj
    exact hadj
  have huD : IsUnit (condCov H C S) :=
    ⟨⟨condCov H C S, A, hDA, hAD⟩, rfl⟩
  have hinv_eq : invOfIsUnit huD = A := by
    calc invOfIsUnit huD = invOfIsUnit huD ∘L 1 := (mul_one _).symm
      _ = invOfIsUnit huD ∘L (condCov H C S ∘L A) := by rw [hDA]
      _ = (invOfIsUnit huD ∘L condCov H C S) ∘L A := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = A := by rw [invOfIsUnit_comp huD]; ext y; rfl
  have hA_pos : A.IsPositive :=
    (invOfIsUnit_isPositive hC huC).add ((invOfIsUnit_isPositive hS huS).adjoint_conj H)
  let d : ℝ := 1 / (‖A‖ + 1)
  have hd : 0 < d := by positivity
  refine ⟨d, hd, fun x => ?_, huD, hinv_eq⟩
  have hnorm_sq : ‖x‖ ^ 2 ≤ (‖A‖ + 1) * RCLike.re ⟪x, condCov H C S x⟫ := by
    have h1 := norm_apply_sq_le_opNorm_mul_re_inner hA_pos (condCov H C S x)
    have hAx : A (condCov H C S x) = x := by
      change (A ∘L condCov H C S) x = x
      rw [hAD]; rfl
    rw [hAx] at h1
    have hnn : 0 ≤ RCLike.re ⟪x, condCov H C S x⟫ :=
      (condCov_isPositive hC hS).re_inner_nonneg_right x
    nlinarith
  dsimp [d]
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- One-sided regularization `condCov H C (S + ε I)` is monotone in `ε > 0` and converges
strongly to `condCov H C S` as `ε → 0⁺`. -/
theorem tendsto_condCov_oneSided {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) :
    (∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ ≤ ε₂ →
      condCov H C (S + (ε₁ : 𝕜) • (1 : F →L[𝕜] F)) ≤
        condCov H C (S + (ε₂ : 𝕜) • (1 : F →L[𝕜] F))) ∧
    (∀ x : E, Tendsto (fun ε : ℝ => condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (condCov H C S x))) := by
  constructor
  · intro ε₁ ε₂ hε₁ hle
    refine condCov_mono hC (add_pos_smul_one_isPositive hS hε₁) le_rfl ?_
    rw [ContinuousLinearMap.le_def]
    have hsub : S + (ε₂ : 𝕜) • (1 : F →L[𝕜] F) - (S + (ε₁ : 𝕜) • (1 : F →L[𝕜] F)) =
        ((ε₂ - ε₁ : ℝ) : 𝕜) • (1 : F →L[𝕜] F) := by
      simp [sub_smul]
    rw [hsub]
    exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hle))
  · intro x
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hre_le : ∀ ε : ℝ, 0 < ε →
        RCLike.re ⟪x, condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x⟫ -
          RCLike.re ⟪x, condCov H C S x⟫ < δ ^ 2 / (‖C‖ + 1) →
        dist (condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x) (condCov H C S x) < δ := by
      intro ε hε hre
      have hSε := add_pos_smul_one_isPositive hS hε.le
      have hleD : condCov H C S ≤ condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) := by
        refine condCov_mono hC hS le_rfl ?_
        rw [ContinuousLinearMap.le_def]
        simpa using ContinuousLinearMap.isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hε.le)
      have hdiff_pos : (condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) - condCov H C S).IsPositive :=
        ContinuousLinearMap.le_def.mp hleD
      have hdiff_le : condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) - condCov H C S ≤ C := by
        have h1 : condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) - condCov H C S ≤
            condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) := by
          rw [ContinuousLinearMap.le_def]; simpa using condCov_isPositive hC hS
        exact h1.trans (condCov_le_prior hC hSε)
      have hsq := norm_apply_sq_le_of_le hdiff_pos hdiff_le x
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub,
        inner_re_symm (𝕜 := 𝕜) _ x, inner_re_symm (𝕜 := 𝕜) _ x] at hsq
      have hnn : 0 ≤ RCLike.re ⟪x, condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x⟫ -
          RCLike.re ⟪x, condCov H C S x⟫ := by
        have h := (le_iff_re_inner_le (condCov_isSelfAdjoint hC hS)
          (condCov_isSelfAdjoint hC hSε)).mp hleD x
        linarith
      have hsq_lt : ‖condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x - condCov H C S x‖ ^ 2 < δ ^ 2 := by
        calc ‖condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x - condCov H C S x‖ ^ 2
            ≤ ‖C‖ * (RCLike.re ⟪x, condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x⟫ -
                RCLike.re ⟪x, condCov H C S x⟫) := hsq
          _ ≤ (‖C‖ + 1) * (RCLike.re ⟪x, condCov H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x⟫ -
                RCLike.re ⟪x, condCov H C S x⟫) := by nlinarith
          _ < (‖C‖ + 1) * (δ ^ 2 / (‖C‖ + 1)) := mul_lt_mul_of_pos_left hre (by positivity)
          _ = δ ^ 2 := by field_simp [(by positivity : ‖C‖ + 1 ≠ 0)]
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq_lt
    set η : ℝ := δ ^ 2 / (‖C‖ + 1)
    have hη : 0 < η := by positivity
    have hinf_lt : ⨅ v : F, condCovQuadForm H C S x v < (⨅ v : F, condCovQuadForm H C S x v) + η / 2 := by
      linarith
    obtain ⟨v₀, hv₀⟩ := exists_lt_of_ciInf_lt hinf_lt
    let ε₀ : ℝ := (η / 2) / (‖v₀‖ ^ 2 + 1)
    have hε₀ : 0 < ε₀ := by positivity
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    apply hre_le ε hε.1
    have hSε := add_pos_smul_one_isPositive hS hε.1.le
    rw [condCov_re_inner_eq_iInf hC hSε x, condCov_re_inner_eq_iInf hC hS x]
    have hle_v0 : ⨅ v : F, condCovQuadForm H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x v ≤
        condCovQuadForm H C S x v₀ + ε * ‖v₀‖ ^ 2 := by
      have h := ciInf_le (condCovQuadForm_bddBelow H hC hSε x) v₀
      have heq : condCovQuadForm H C (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x v₀ =
          condCovQuadForm H C S x v₀ + ε * ‖v₀‖ ^ 2 := by
        simp only [condCovQuadForm, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
          inner_smul_right, map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, add_assoc]
      linarith
    have hεv : ε * ‖v₀‖ ^ 2 < η / 2 := by
      calc ε * ‖v₀‖ ^ 2 ≤ ε * (‖v₀‖ ^ 2 + 1) := by nlinarith [hε.1]
        _ < ε₀ * (‖v₀‖ ^ 2 + 1) := mul_lt_mul_of_pos_right hε.2 (by positivity)
        _ = η / 2 := by dsimp [ε₀]; field_simp [(by positivity : ‖v₀‖ ^ 2 + 1 ≠ 0)]
    linarith

/-- Two-sided regularization `condCov H (C + ε I) (S + ε I)` is monotone in `ε > 0` and converges
strongly to `condCov H C S` as `ε → 0⁺`. -/
theorem tendsto_condCov_twoSided {H : E →L[𝕜] F} {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) :
    (∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ ≤ ε₂ →
      condCov H (C + (ε₁ : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε₁ : 𝕜) • (1 : F →L[𝕜] F)) ≤
        condCov H (C + (ε₂ : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε₂ : 𝕜) • (1 : F →L[𝕜] F))) ∧
    (∀ x : E, Tendsto
      (fun ε : ℝ => condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (condCov H C S x))) := by
  constructor
  · intro ε₁ ε₂ hε₁ hle
    refine condCov_mono (add_pos_smul_one_isPositive hC hε₁)
      (add_pos_smul_one_isPositive hS hε₁) ?_ ?_
    · rw [ContinuousLinearMap.le_def]
      have hsub : C + (ε₂ : 𝕜) • (1 : E →L[𝕜] E) - (C + (ε₁ : 𝕜) • (1 : E →L[𝕜] E)) =
          ((ε₂ - ε₁ : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by simp [sub_smul]
      rw [hsub]
      exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hle))
    · rw [ContinuousLinearMap.le_def]
      have hsub : S + (ε₂ : 𝕜) • (1 : F →L[𝕜] F) - (S + (ε₁ : 𝕜) • (1 : F →L[𝕜] F)) =
          ((ε₂ - ε₁ : ℝ) : 𝕜) • (1 : F →L[𝕜] F) := by simp [sub_smul]
      rw [hsub]
      exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hle))
  · intro x
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let K : ℝ := ‖C + (1 : E →L[𝕜] E)‖ + 1
    have hK : 0 < K := by positivity
    set η : ℝ := δ ^ 2 / K
    have hη : 0 < η := by positivity
    have hinf_lt : ⨅ v : F, condCovQuadForm H C S x v < (⨅ v : F, condCovQuadForm H C S x v) + η / 2 := by
      linarith
    obtain ⟨v₀, hv₀⟩ := exists_lt_of_ciInf_lt hinf_lt
    let ε₀ : ℝ := min 1 ((η / 2) / (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2 + 1))
    have hε₀ : 0 < ε₀ := lt_min one_pos (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hε_le1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
    have hCε := add_pos_smul_one_isPositive hC hε.1.le
    have hSε := add_pos_smul_one_isPositive hS hε.1.le
    have hleD : condCov H C S ≤
        condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) := by
      refine condCov_mono hC hS ?_ ?_
      · rw [ContinuousLinearMap.le_def]
        simpa using ContinuousLinearMap.isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hε.1.le)
      · rw [ContinuousLinearMap.le_def]
        simpa using ContinuousLinearMap.isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hε.1.le)
    have hdiff_pos :
        (condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) -
          condCov H C S).IsPositive := ContinuousLinearMap.le_def.mp hleD
    have hdiff_le :
        condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) -
          condCov H C S ≤ C + (1 : E →L[𝕜] E) := by
      have h1 : condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) -
          condCov H C S ≤
          condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) := by
        rw [ContinuousLinearMap.le_def]; simpa using condCov_isPositive hC hS
      have h2 := condCov_le_prior (H := H) hCε hSε
      have h3 : C + (ε : 𝕜) • (1 : E →L[𝕜] E) ≤ C + (1 : E →L[𝕜] E) := by
        rw [ContinuousLinearMap.le_def]
        have hsub : C + (1 : E →L[𝕜] E) - (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) =
            ((1 - ε : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by
          simp [sub_smul]
        rw [hsub]
        exact ContinuousLinearMap.isPositive_one.smul_of_nonneg
          (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hε_le1))
      exact (h1.trans h2).trans h3
    have hsq := norm_apply_sq_le_of_le hdiff_pos hdiff_le x
    rw [sub_apply, inner_sub_left, map_sub,
      inner_re_symm (𝕜 := 𝕜) _ x, inner_re_symm (𝕜 := 𝕜) _ x] at hsq
    have hre_lt : RCLike.re ⟪x, condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E))
          (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x⟫ - RCLike.re ⟪x, condCov H C S x⟫ < η := by
      rw [condCov_re_inner_eq_iInf hCε hSε x, condCov_re_inner_eq_iInf hC hS x]
      have hle_v0 : ⨅ v : F, condCovQuadForm H (C + (ε : 𝕜) • (1 : E →L[𝕜] E))
            (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x v ≤
          condCovQuadForm H C S x v₀ + ε * (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
        have h := ciInf_le (condCovQuadForm_bddBelow H hCε hSε x) v₀
        have heq : condCovQuadForm H (C + (ε : 𝕜) • (1 : E →L[𝕜] E))
              (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x v₀ =
            condCovQuadForm H C S x v₀ + ε * (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
          simp only [condCovQuadForm, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
            inner_smul_right, map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
          ring
        linarith
      have hε_lt : ε < (η / 2) / (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2 + 1) :=
        lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hεv : ε * (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2) < η / 2 := by
        calc ε * (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2)
            ≤ ε * (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2 + 1) := by nlinarith [hε.1]
          _ < ((η / 2) / (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2 + 1)) *
                (‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2 + 1) :=
              mul_lt_mul_of_pos_right hε_lt (by positivity)
          _ = η / 2 := by
              field_simp [(by positivity : ‖x - (H†) v₀‖ ^ 2 + ‖v₀‖ ^ 2 + 1 ≠ 0)]
      linarith
    have hnn : 0 ≤ RCLike.re ⟪x, condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E))
          (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x⟫ - RCLike.re ⟪x, condCov H C S x⟫ := by
      have h := (le_iff_re_inner_le (condCov_isSelfAdjoint hC hS)
        (condCov_isSelfAdjoint hCε hSε)).mp hleD x
      linarith
    have hsq_lt :
        ‖condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x -
          condCov H C S x‖ ^ 2 < δ ^ 2 := by
      calc ‖condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E)) (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x -
              condCov H C S x‖ ^ 2
          ≤ ‖C + (1 : E →L[𝕜] E)‖ * (RCLike.re ⟪x, condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E))
              (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x⟫ - RCLike.re ⟪x, condCov H C S x⟫) := hsq
        _ ≤ K * (RCLike.re ⟪x, condCov H (C + (ε : 𝕜) • (1 : E →L[𝕜] E))
              (S + (ε : 𝕜) • (1 : F →L[𝕜] F)) x⟫ - RCLike.re ⟪x, condCov H C S x⟫) := by
            dsimp [K]; nlinarith
        _ < K * η := mul_lt_mul_of_pos_left hre_lt hK
        _ = δ ^ 2 := by dsimp [η]; field_simp [hK.ne']
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq_lt

end CoreProperties

section SequentialAndTransform

variable {𝕜 E E' F F' F₁ F₂ : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
variable [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
variable [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Direct-sum observation operator `(H₁, H₂) : E →L[𝕜] WithLp 2 (F₁ × F₂)`. -/
def prodObs (H₁ : E →L[𝕜] F₁) (H₂ : E →L[𝕜] F₂) : E →L[𝕜] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂).symm.toContinuousLinearMap ∘L H₁.prod H₂

@[simp]
lemma prodObs_apply (H₁ : E →L[𝕜] F₁) (H₂ : E →L[𝕜] F₂) (x : E) :
    prodObs H₁ H₂ x = WithLp.toLp 2 (H₁ x, H₂ x) := rfl

lemma prodObs_adjoint_apply (H₁ : E →L[𝕜] F₁) (H₂ : E →L[𝕜] F₂) (v : WithLp 2 (F₁ × F₂)) :
    ((prodObs H₁ H₂)†) v = (H₁†) (WithLp.ofLp v).1 + (H₂†) (WithLp.ofLp v).2 := by
  apply ext_inner_right 𝕜
  intro x
  rw [adjoint_inner_left, prodObs_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    inner_add_left, adjoint_inner_left, adjoint_inner_left]

/-- Block-diagonal noise operator `S₁ ⊕ S₂` on `WithLp 2 (F₁ × F₂)`. -/
def prodNoise (S₁ : F₁ →L[𝕜] F₁) (S₂ : F₂ →L[𝕜] F₂) :
    WithLp 2 (F₁ × F₂) →L[𝕜] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂).symm.toContinuousLinearMap ∘L
    ((S₁ ∘L WithLp.fstL 2 𝕜 F₁ F₂).prod (S₂ ∘L WithLp.sndL 2 𝕜 F₁ F₂))

@[simp]
lemma prodNoise_apply (S₁ : F₁ →L[𝕜] F₁) (S₂ : F₂ →L[𝕜] F₂) (v : WithLp 2 (F₁ × F₂)) :
    prodNoise S₁ S₂ v = WithLp.toLp 2 (S₁ (WithLp.ofLp v).1, S₂ (WithLp.ofLp v).2) := rfl

lemma prodNoise_isPositive {S₁ : F₁ →L[𝕜] F₁} {S₂ : F₂ →L[𝕜] F₂}
    (hS₁ : S₁.IsPositive) (hS₂ : S₂.IsPositive) :
    (prodNoise S₁ S₂).IsPositive := by
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, WithLp.prod_inner_apply, prodNoise_apply,
      WithLp.ofLp_toLp, hS₁.inner_left_eq_inner_right, hS₂.inner_left_eq_inner_right]
  · change 0 ≤ RCLike.re ⟪prodNoise S₁ S₂ v, v⟫
    simp only [WithLp.prod_inner_apply, prodNoise_apply, WithLp.ofLp_toLp, map_add]
    exact add_nonneg (hS₁.re_inner_nonneg_left _) (hS₂.re_inner_nonneg_left _)

/-- Sequential update equals direct-sum batch update under block-diagonal noise:
`condCov H₂ (condCov H₁ C S₁) S₂ = condCov (prodObs H₁ H₂) C (prodNoise S₁ S₂)`. -/
theorem condCov_seq_eq_prod {H₁ : E →L[𝕜] F₁} {H₂ : E →L[𝕜] F₂}
    {C : E →L[𝕜] E} {S₁ : F₁ →L[𝕜] F₁} {S₂ : F₂ →L[𝕜] F₂}
    (hC : C.IsPositive) (hS₁ : S₁.IsPositive) (hS₂ : S₂.IsPositive) :
    condCov H₂ (condCov H₁ C S₁) S₂ = condCov (prodObs H₁ H₂) C (prodNoise S₁ S₂) := by
  have hD₁ : (condCov H₁ C S₁).IsPositive := condCov_isPositive hC hS₁
  have hS12 : (prodNoise S₁ S₂).IsPositive := prodNoise_isPositive hS₁ hS₂
  refine condCov_unique hC hS12 (condCov_isSelfAdjoint hD₁ hS₂) fun x => ?_
  rw [condCov_re_inner_eq_iInf hD₁ hS₂ x]
  have hquad_split : ∀ (v₁ : F₁) (v₂ : F₂),
      condCovQuadForm (prodObs H₁ H₂) C (prodNoise S₁ S₂) x (WithLp.toLp 2 (v₁, v₂)) =
        condCovQuadForm H₁ C S₁ (x - (H₂†) v₂) v₁ + RCLike.re ⟪v₂, S₂ v₂⟫ := by
    intro v₁ v₂
    unfold condCovQuadForm
    rw [prodObs_adjoint_apply, prodNoise_apply]
    simp only [WithLp.ofLp_toLp, WithLp.prod_inner_apply, map_add]
    have hsub : x - ((H₁†) v₁ + (H₂†) v₂) = x - (H₂†) v₂ - (H₁†) v₁ := by abel
    rw [hsub]
    ring
  apply le_antisymm
  · refine le_ciInf fun v => ?_
    have hv : v = WithLp.toLp 2 ((WithLp.ofLp v).1, (WithLp.ofLp v).2) := rfl
    rw [hv, hquad_split]
    have h1 := ciInf_le (condCovQuadForm_bddBelow H₂ hD₁ hS₂ x) (WithLp.ofLp v).2
    refine h1.trans ?_
    have h2 := ciInf_le (condCovQuadForm_bddBelow H₁ hC hS₁ (x - (H₂†) (WithLp.ofLp v).2))
      (WithLp.ofLp v).1
    have h3 : condCovQuadForm H₂ (condCov H₁ C S₁) S₂ x (WithLp.ofLp v).2 =
        (⨅ v₁ : F₁, condCovQuadForm H₁ C S₁ (x - (H₂†) (WithLp.ofLp v).2) v₁) +
          RCLike.re ⟪(WithLp.ofLp v).2, S₂ (WithLp.ofLp v).2⟫ := by
      conv_lhs => unfold condCovQuadForm
      rw [condCov_re_inner_eq_iInf hC hS₁ (x - (H₂†) (WithLp.ofLp v).2)]
    linarith
  · refine le_ciInf fun v₂ => ?_
    unfold condCovQuadForm
    rw [condCov_re_inner_eq_iInf hC hS₁ (x - (H₂†) v₂)]
    have hadd_inf : (⨅ v₁ : F₁, condCovQuadForm H₁ C S₁ (x - (H₂†) v₂) v₁) + RCLike.re ⟪v₂, S₂ v₂⟫ =
        ⨅ v₁ : F₁, (condCovQuadForm H₁ C S₁ (x - (H₂†) v₂) v₁ + RCLike.re ⟪v₂, S₂ v₂⟫) := by
      have hbdd1 := condCovQuadForm_bddBelow H₁ hC hS₁ (x - (H₂†) v₂)
      have hbdd2 : BddBelow (Set.range fun v₁ : F₁ =>
          condCovQuadForm H₁ C S₁ (x - (H₂†) v₂) v₁ + RCLike.re ⟪v₂, S₂ v₂⟫) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨v₁, rfl⟩
        exact add_nonneg (condCovQuadForm_nonneg H₁ hC hS₁ _ v₁) (hS₂.re_inner_nonneg_right v₂)
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun v₁ => ?_
        linarith [ciInf_le hbdd1 v₁]
      · have h' : (⨅ v₁ : F₁, (condCovQuadForm H₁ C S₁ (x - (H₂†) v₂) v₁ + RCLike.re ⟪v₂, S₂ v₂⟫)) -
            RCLike.re ⟪v₂, S₂ v₂⟫ ≤ ⨅ v₁ : F₁, condCovQuadForm H₁ C S₁ (x - (H₂†) v₂) v₁ := by
          refine le_ciInf fun v₁ => ?_
          linarith [ciInf_le hbdd2 v₁]
        linarith
    rw [hadd_inf]
    refine le_ciInf fun v₁ => ?_
    rw [← hquad_split v₁ v₂]
    exact ciInf_le (condCovQuadForm_bddBelow (prodObs H₁ H₂) hC hS12 x) (WithLp.toLp 2 (v₁, v₂))

/-- Order independence of sequential updates under block-diagonal noise:
`condCov H₂ (condCov H₁ C S₁) S₂ = condCov H₁ (condCov H₂ C S₂) S₁`. -/
theorem condCov_seq_comm {H₁ : E →L[𝕜] F₁} {H₂ : E →L[𝕜] F₂}
    {C : E →L[𝕜] E} {S₁ : F₁ →L[𝕜] F₁} {S₂ : F₂ →L[𝕜] F₂}
    (hC : C.IsPositive) (hS₁ : S₁.IsPositive) (hS₂ : S₂.IsPositive) :
    condCov H₂ (condCov H₁ C S₁) S₂ = condCov H₁ (condCov H₂ C S₂) S₁ := by
  rw [condCov_seq_eq_prod hC hS₁ hS₂, condCov_seq_eq_prod hC hS₂ hS₁]
  have hS12 := prodNoise_isPositive hS₁ hS₂
  have hS21 := prodNoise_isPositive hS₂ hS₁
  refine condCov_unique hC hS21 (condCov_isSelfAdjoint hC hS12) fun x => ?_
  rw [condCov_re_inner_eq_iInf hC hS12 x]
  have hswap : ∀ v : WithLp 2 (F₁ × F₂),
      condCovQuadForm (prodObs H₁ H₂) C (prodNoise S₁ S₂) x v =
      condCovQuadForm (prodObs H₂ H₁) C (prodNoise S₂ S₁) x
        (WithLp.toLp 2 ((WithLp.ofLp v).2, (WithLp.ofLp v).1)) := by
    intro v
    unfold condCovQuadForm
    rw [prodObs_adjoint_apply, prodObs_adjoint_apply, prodNoise_apply, prodNoise_apply]
    simp only [WithLp.ofLp_toLp, WithLp.prod_inner_apply, map_add]
    have hadd : (H₁†) (WithLp.ofLp v).1 + (H₂†) (WithLp.ofLp v).2 =
        (H₂†) (WithLp.ofLp v).2 + (H₁†) (WithLp.ofLp v).1 := add_comm _ _
    rw [hadd]
    ring
  apply le_antisymm
  · refine le_ciInf fun w => ?_
    let v : WithLp 2 (F₁ × F₂) := WithLp.toLp 2 ((WithLp.ofLp w).2, (WithLp.ofLp w).1)
    have h := ciInf_le (condCovQuadForm_bddBelow (prodObs H₁ H₂) hC hS12 x) v
    rw [hswap v] at h
    exact h
  · refine le_ciInf fun v => ?_
    rw [hswap v]
    exact ciInf_le (condCovQuadForm_bddBelow (prodObs H₂ H₁) hC hS21 x) _

/-- Coordinate transformation equivariance under bounded isomorphisms `T : E ≃L[𝕜] E'`
and `U : F ≃L[𝕜] F'`:
`condCov (U H T⁻¹) (T C T†) (U S U†) = T (condCov H C S) T†`. -/
theorem condCov_coord_transform (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive)
    (T : E ≃L[𝕜] E') (U : F ≃L[𝕜] F') :
    condCov (U.toContinuousLinearMap ∘L H ∘L T.symm.toContinuousLinearMap)
      (T.toContinuousLinearMap ∘L C ∘L T.toContinuousLinearMap†)
      (U.toContinuousLinearMap ∘L S ∘L U.toContinuousLinearMap†) =
    T.toContinuousLinearMap ∘L condCov H C S ∘L T.toContinuousLinearMap† := by
  have hC' : (T.toContinuousLinearMap ∘L C ∘L T.toContinuousLinearMap†).IsPositive :=
    hC.conj_adjoint T.toContinuousLinearMap
  have hS' : (U.toContinuousLinearMap ∘L S ∘L U.toContinuousLinearMap†).IsPositive :=
    hS.conj_adjoint U.toContinuousLinearMap
  have hD' : (T.toContinuousLinearMap ∘L condCov H C S ∘L T.toContinuousLinearMap†).IsPositive :=
    (condCov_isPositive hC hS).conj_adjoint T.toContinuousLinearMap
  symm
  refine condCov_unique hC' hS' hD'.isSelfAdjoint fun x' => ?_
  have hTT : T.toContinuousLinearMap† ∘L T.symm.toContinuousLinearMap† = 1 := by
    have h1 : T.symm.toContinuousLinearMap ∘L T.toContinuousLinearMap =
        ContinuousLinearMap.id 𝕜 E := by ext x; simp
    rw [← ContinuousLinearMap.adjoint_comp, h1, ContinuousLinearMap.adjoint_id,
      ← ContinuousLinearMap.one_def]
  have hU_surj : Function.Surjective (U.toContinuousLinearMap†) := by
    intro v
    refine ⟨(U.symm.toContinuousLinearMap†) v, ?_⟩
    have hUU : U.toContinuousLinearMap† ∘L U.symm.toContinuousLinearMap† = 1 := by
      have h1 : U.symm.toContinuousLinearMap ∘L U.toContinuousLinearMap =
          ContinuousLinearMap.id 𝕜 F := by ext x; simp
      rw [← ContinuousLinearMap.adjoint_comp, h1, ContinuousLinearMap.adjoint_id,
        ← ContinuousLinearMap.one_def]
    change (U.toContinuousLinearMap† ∘L U.symm.toContinuousLinearMap†) v = v
    rw [hUU]; rfl
  have hquad : ∀ v' : F',
      condCovQuadForm (U.toContinuousLinearMap ∘L H ∘L T.symm.toContinuousLinearMap)
        (T.toContinuousLinearMap ∘L C ∘L T.toContinuousLinearMap†)
        (U.toContinuousLinearMap ∘L S ∘L U.toContinuousLinearMap†) x' v' =
      condCovQuadForm H C S ((T.toContinuousLinearMap†) x') ((U.toContinuousLinearMap†) v') := by
    intro v'
    unfold condCovQuadForm
    have hadj : (U.toContinuousLinearMap ∘L H ∘L T.symm.toContinuousLinearMap)† =
        T.symm.toContinuousLinearMap† ∘L H† ∘L U.toContinuousLinearMap† := by
      simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
    rw [hadj]
    have hleft : (T.toContinuousLinearMap†)
        (x' - (T.symm.toContinuousLinearMap†) ((H†) ((U.toContinuousLinearMap†) v'))) =
        (T.toContinuousLinearMap†) x' - (H†) ((U.toContinuousLinearMap†) v') := by
      rw [map_sub]
      congr 1
      change (T.toContinuousLinearMap† ∘L T.symm.toContinuousLinearMap†)
          ((H†) ((U.toContinuousLinearMap†) v')) = _
      rw [hTT]; rfl
    simp only [ContinuousLinearMap.comp_apply]
    rw [← adjoint_inner_left T.toContinuousLinearMap,
      ← adjoint_inner_left U.toContinuousLinearMap, hleft]
  simp_rw [hquad]
  have h_lhs : RCLike.re ⟪x', (T.toContinuousLinearMap ∘L condCov H C S ∘L
      T.toContinuousLinearMap†) x'⟫ =
      RCLike.re ⟪(T.toContinuousLinearMap†) x', condCov H C S ((T.toContinuousLinearMap†) x')⟫ := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← adjoint_inner_left T.toContinuousLinearMap]
  rw [h_lhs, condCov_re_inner_eq_iInf hC hS ((T.toContinuousLinearMap†) x')]
  exact (hU_surj.iInf_comp (condCovQuadForm H C S ((T.toContinuousLinearMap†) x'))).symm

/-- Observation compression does not decrease conditional covariance:
for any bounded `U : F →L[𝕜] F'`, `condCov H C S ≤ condCov (U ∘L H) C (U ∘L S ∘L U†)`. -/
theorem condCov_le_compress (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) (U : F →L[𝕜] F') :
    condCov H C S ≤ condCov (U ∘L H) C (U ∘L S ∘L U†) := by
  have hS' : (U ∘L S ∘L U†).IsPositive := hS.conj_adjoint U
  rw [le_iff_re_inner_le (condCov_isSelfAdjoint hC hS) (condCov_isSelfAdjoint hC hS')]
  intro x
  rw [condCov_re_inner_eq_iInf hC hS x, condCov_re_inner_eq_iInf hC hS' x]
  refine le_ciInf fun v' => ?_
  have hq : condCovQuadForm (U ∘L H) C (U ∘L S ∘L U†) x v' =
      condCovQuadForm H C S x ((U†) v') := by
    unfold condCovQuadForm
    rw [ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← adjoint_inner_left U]
  rw [hq]
  exact ciInf_le (condCovQuadForm_bddBelow H hC hS x) ((U†) v')

/-- Observation compression preserves conditional covariance when `ran(U†)` is dense in `F`:
if `DenseRange (U†)`, then `condCov (U ∘L H) C (U ∘L S ∘L U†) = condCov H C S`. -/
theorem condCov_compress_eq_of_denseRange (H : E →L[𝕜] F) {C : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hC : C.IsPositive) (hS : S.IsPositive) (U : F →L[𝕜] F')
    (hdense : DenseRange (U†)) :
    condCov (U ∘L H) C (U ∘L S ∘L U†) = condCov H C S := by
  have hS' : (U ∘L S ∘L U†).IsPositive := hS.conj_adjoint U
  apply le_antisymm _ (condCov_le_compress H hC hS U)
  rw [le_iff_re_inner_le (condCov_isSelfAdjoint hC hS') (condCov_isSelfAdjoint hC hS)]
  intro x
  rw [condCov_re_inner_eq_iInf hC hS' x, condCov_re_inner_eq_iInf hC hS x]
  have hq : ∀ v' : F', condCovQuadForm (U ∘L H) C (U ∘L S ∘L U†) x v' =
      condCovQuadForm H C S x ((U†) v') := by
    intro v'
    unfold condCovQuadForm
    rw [ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← adjoint_inner_left U]
  simp_rw [hq]
  have hcont : Continuous (fun v : F => condCovQuadForm H C S x v) := by
    unfold condCovQuadForm
    have h1 : Continuous (fun v : F => x - (H†) v) :=
      continuous_const.sub (H†).continuous
    have h2 : Continuous (fun v : F => RCLike.re ⟪x - (H†) v, C (x - (H†) v)⟫) :=
      RCLike.continuous_re.comp (h1.inner (C.continuous.comp h1))
    have h3 : Continuous (fun v : F => RCLike.re ⟪v, S v⟫) :=
      RCLike.continuous_re.comp (continuous_id.inner S.continuous)
    exact h2.add h3
  have hbdd' : BddBelow (Set.range fun v' : F' => condCovQuadForm H C S x ((U†) v')) :=
    ⟨0, by rintro _ ⟨v', rfl⟩; exact condCovQuadForm_nonneg H hC hS x ((U†) v')⟩
  refine le_ciInf fun v => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hopen : IsOpen {w : F | condCovQuadForm H C S x w < condCovQuadForm H C S x v + ε} :=
    isOpen_lt hcont continuous_const
  have hmem : v ∈ {w : F | condCovQuadForm H C S x w < condCovQuadForm H C S x v + ε} := by
    simp [hε]
  obtain ⟨v', hv'⟩ := hdense.exists_mem_open hopen ⟨v, hmem⟩
  exact (ciInf_le hbdd' v').trans hv'.le

end SequentialAndTransform

section NonTrivialExample

/-!
### Non-trivial 3D Singular Observation Example

State space `E = ℝ³` (`EuclideanSpace ℝ (Fin 3)`), prior `C = I₃`:
* Sensor 1 (`H₁ : ℝ³ → ℝ²`): repeated noiseless observation `x ↦ (x₀, x₀)` with `S₁ = 0`.
  Its innovation operator `M₁ = H₁ I₃ H₁† + 0` has rank 1 and is not invertible (`¬ IsUnit M₁`).
* Sensor 2 (`H₂ : ℝ³ → ℝ`): noisy observation `x ↦ x₀ + x₁` with `S₂ = 1`.
* Result: `D = condCov (prodObs H₁ H₂) 1 (prodNoise 0 1) = diag(0, 1/2, 1)`, with `D ≠ 0` and `D ≠ 1`.
-/

/-- Repeated noiseless sensor `x ↦ (x 0, x 0)` on `ℝ³`. -/
def exSensor1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 0, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

/-- Noisy sum sensor `x ↦ x 0 + x 1` on `ℝ³`. -/
def exSensor2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x 0 + x 1
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp; ring }

/-- Target diagonal operator `diag(0, 1/2, 1)` on `ℝ³`. -/
def exDiagOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![0, (1 / 2 : ℝ) * x 1, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma exSensor1_adjoint_apply (v : EuclideanSpace ℝ (Fin 2)) :
    (exSensor1†) v = WithLp.toLp 2 ![v 0 + v 1, 0, 0] := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, exSensor1,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

lemma exSensor2_adjoint_apply (c : ℝ) :
    (exSensor2†) c = WithLp.toLp 2 ![c, c, 0] := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, exSensor2,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

lemma exDiagOp_isSelfAdjoint : IsSelfAdjoint exDiagOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, Fin.sum_univ_three, exDiagOp,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

lemma exSensor1_innovation_not_isUnit :
    ¬ IsUnit (innovationOp exSensor1 (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0) := by
  intro hu
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hw0 : innovationOp exSensor1 1 0 w = 0 := by
    ext i
    simp only [innovationOp, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, exSensor1_adjoint_apply]
    fin_cases i <;> simp [exSensor1, w]
  have hw_eq : w = 0 := by
    calc w = invOfIsUnit hu (innovationOp exSensor1 1 0 w) := (invOfIsUnit_apply_apply hu w).symm
      _ = 0 := by rw [hw0, map_zero]
  have h0 : w 0 = 0 := by rw [hw_eq]; rfl
  simp [w] at h0

lemma exCombined_condCov_eq_diag :
    condCov (prodObs exSensor1 exSensor2)
      (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (prodNoise (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1 : ℝ →L[ℝ] ℝ)) =
    exDiagOp := by
  have hC : (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).IsPositive :=
    ContinuousLinearMap.isPositive_one
  have hS : (prodNoise (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (1 : ℝ →L[ℝ] ℝ)).IsPositive :=
    prodNoise_isPositive ContinuousLinearMap.isPositive_zero ContinuousLinearMap.isPositive_one
  symm
  refine condCov_unique hC hS exDiagOp_isSelfAdjoint fun x => ?_
  have hdiag_val : RCLike.re (inner ℝ x (exDiagOp x)) = (1 / 2 : ℝ) * (x 1) ^ 2 + (x 2) ^ 2 := by
    simp only [RCLike.re_to_real, PiLp.inner_apply, Fin.sum_univ_three, exDiagOp,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
    ring
  have hquad_val : ∀ v : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ),
      condCovQuadForm (prodObs exSensor1 exSensor2) 1 (prodNoise 0 1) x v =
        (x 0 - (WithLp.ofLp v).1 0 - (WithLp.ofLp v).1 1 - (WithLp.ofLp v).2) ^ 2 +
        (x 1 - (WithLp.ofLp v).2) ^ 2 + (x 2) ^ 2 + ((WithLp.ofLp v).2) ^ 2 := by
    intro v
    unfold condCovQuadForm
    rw [prodObs_adjoint_apply, prodNoise_apply, exSensor1_adjoint_apply, exSensor2_adjoint_apply]
    simp only [RCLike.re_to_real, one_apply_eq_self, ContinuousLinearMap.zero_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_toLp, PiLp.inner_apply, Fin.sum_univ_three,
      PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inner_zero_right, zero_add,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [hdiag_val]
  apply le_antisymm
  · refine le_ciInf fun v => ?_
    rw [hquad_val v]
    have hsq1 : 0 ≤ (x 0 - (WithLp.ofLp v).1 0 - (WithLp.ofLp v).1 1 - (WithLp.ofLp v).2) ^ 2 :=
      sq_nonneg _
    have hsq2 : 0 ≤ 2 * ((WithLp.ofLp v).2 - x 1 / 2) ^ 2 := by positivity
    linarith
  · let v₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 ![x 0 - x 1 / 2, 0], x 1 / 2)
    calc ⨅ v, condCovQuadForm (prodObs exSensor1 exSensor2) 1 (prodNoise 0 1) x v
        ≤ condCovQuadForm (prodObs exSensor1 exSensor2) 1 (prodNoise 0 1) x v₀ :=
          ciInf_le (condCovQuadForm_bddBelow (prodObs exSensor1 exSensor2) hC hS x) v₀
      _ = (1 / 2 : ℝ) * (x 1) ^ 2 + (x 2) ^ 2 := by
          rw [hquad_val v₀]
          simp only [v₀, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring

/-- Existence and non-triviality example:
`C = I₃`, repeated noiseless sensor 1 (`¬ IsUnit M₁`), noisy sensor 2, yielding
`D = diag(0, 1/2, 1)` with `D ≠ 0` and `D ≠ I₃`. -/
example :
    let D := condCov (prodObs exSensor1 exSensor2)
      (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (prodNoise (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1 : ℝ →L[ℝ] ℝ))
    ¬ IsUnit (innovationOp exSensor1 (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0) ∧
    D = exDiagOp ∧
    D ≠ 0 ∧
    D ≠ (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨exSensor1_innovation_not_isUnit, exCombined_condCov_eq_diag, ?_, ?_⟩
  · intro h0
    rw [exCombined_condCov_eq_diag] at h0
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      (f (WithLp.toLp 2 ![0, 0, 1])) 2) h0
    simp [exDiagOp] at h
  · intro h1
    rw [exCombined_condCov_eq_diag] at h1
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      (f (WithLp.toLp 2 ![1, 0, 0])) 0) h1
    simp [exDiagOp] at h

end NonTrivialExample

end PullbackParallelSumCondCov
