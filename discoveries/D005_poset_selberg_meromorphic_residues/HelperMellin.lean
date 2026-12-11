import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Set BigOperators Filter Topology
open scoped Classical

namespace PosetSelbergMellin

section OneDimMellin

/-- Helper: `(x : ℂ) ^ s` is integrable on `Ioo (0 : ℝ) 1` whenever `-1 < s.re`. -/
lemma integrableOn_cpow_Ioo {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ s) (Ioo (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ s) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ isOpen_Ioo.measurableSet
    refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx ↦ ?_
    exact Or.inl (by exact_mod_cast hx.1)
  have hnorm : IntegrableOn (fun x : ℝ ↦ x ^ s.re) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.intervalIntegrable_rpow' hs).1.mono_set Ioo_subset_Ioc_self
  refine (integrable_norm_iff hmeas).mp ?_
  refine hnorm.congr_fun (fun x hx ↦ ?_) isOpen_Ioo.measurableSet
  exact (Complex.norm_cpow_eq_rpow_re_of_pos hx.1 s).symm

/-- Helper: `|Real.log x| * x ^ r` is integrable on `Ioo (0 : ℝ) 1` whenever `-1 < r`. -/
lemma integrableOn_abs_log_mul_rpow_Ioo {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ ↦ |Real.log x| * x ^ r) (Ioo (0 : ℝ) 1) := by
  set δ : ℝ := (r + 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdom : IntegrableOn (fun x : ℝ ↦ δ⁻¹ * x ^ (r - δ)) (Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (r - δ)) (Ioo (0 : ℝ) 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by dsimp [δ]; linarith : -1 < r - δ)).1.mono_set
        Ioo_subset_Ioc_self
    exact h1.const_mul δ⁻¹
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |Real.log x| * x ^ r)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ isOpen_Ioo.measurableSet
    refine ContinuousOn.mul ?_ ?_
    · exact (Real.continuousOn_log.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').abs
    · exact ContinuousOn.rpow_const continuousOn_id fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne'
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx.1.le _))]
  have hlog : |Real.log x| ≤ δ⁻¹ * x ^ (-δ) := by
    rw [abs_of_neg (Real.log_neg hx.1 hx.2)]
    have hpow : 0 < x ^ (-δ) := Real.rpow_pos_of_pos hx.1 (-δ)
    have h1 : Real.log (x ^ (-δ)) ≤ x ^ (-δ) - 1 := Real.log_le_sub_one_of_pos hpow
    rw [Real.log_rpow hx.1] at h1
    have h2 : δ * (-Real.log x) ≤ x ^ (-δ) := by linarith
    calc -Real.log x = δ⁻¹ * (δ * (-Real.log x)) := by field_simp
      _ ≤ δ⁻¹ * x ^ (-δ) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)
  calc |Real.log x| * x ^ r ≤ (δ⁻¹ * x ^ (-δ)) * x ^ r :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx.1.le _)
    _ = δ⁻¹ * (x ^ (-δ) * x ^ r) := by ring
    _ = δ⁻¹ * x ^ (r - δ) := by rw [← Real.rpow_add hx.1]; ring_nf

/-- Derivative of `x ↦ (x : ℂ) ^ s` on `(0, ∞)` is `s * (x : ℂ) ^ (s - 1)`. -/
private lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ s) (s * (x : ℂ) ^ (s - 1)) (x : ℂ) := by
    simpa [mul_comm] using (hasDerivAt_id (x : ℂ)).cpow_const (c := s) (Or.inl (by exact_mod_cast hx))
  simpa using h1.comp_ofReal

/-- One step of 1D Gamma-regularized Mellin integration by parts:
for `s.re > 0` and `φ` smooth on an open `W ⊇ [0, 1]`,
`(Γ s)⁻¹ ∫_0^1 x^{s-1} φ(x) dx = (Γ (s+1))⁻¹ φ(1) - (Γ (s+1))⁻¹ ∫_0^1 x^s φ'(x) dx`. -/
lemma oneDim_mellin_ibp_step {s : ℂ} (hs : 0 < s.re) {W : Set ℝ} (hW : IsOpen W)
    (hIcc : Icc (0 : ℝ) 1 ⊆ W) {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 1 φ W) :
    (Complex.Gamma s)⁻¹ * ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * φ x =
      (Complex.Gamma (s + 1))⁻¹ * φ 1 -
      (Complex.Gamma (s + 1))⁻¹ * ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ s * deriv φ x := by
  have hs_ne : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl _ hs
  -- Rewrite `(Γ s)⁻¹ = s * (Γ (s + 1))⁻¹` and pull out `(Γ (s + 1))⁻¹`.
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s, mul_comm s, mul_assoc,
    ← mul_sub]
  congr 1
  -- We must prove: `s * ∫ x in Ioo 0 1, x^{s-1} φ(x) = φ(1) - ∫ x in Ioo 0 1, x^s φ'(x)`.
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := hφ.continuousOn.mono hIcc
  have hφ'_cont : ContinuousOn (deriv φ) (Icc (0 : ℝ) 1) := by
    have hd : ContinuousOn (deriv φ) W := by
      have := hφ.continuousOn_deriv_of_isOpen hW le_rfl
      exact this
    exact hd.mono hIcc
  -- Integrability on `Ioo 0 1` of `x^{s-1} φ(x)` and `x^s φ'(x)`.
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'_cont
  have hint0 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * φ x) (Ioo (0 : ℝ) 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ ‖(x : ℂ) ^ (s - 1)‖ * M₀) (Ioo (0 : ℝ) 1) :=
      (integrableOn_cpow_Ioo (s := s - 1) (by simpa using hs)).norm.mul_const M₀
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * φ x)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ isOpen_Ioo.measurableSet
      refine ContinuousOn.mul ?_ (hφ_cont.mono Ioo_subset_Icc_self)
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx ↦
        Or.inl (by exact_mod_cast hx.1)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM₀ x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  have hint1 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ s * deriv φ x) (Ioo (0 : ℝ) 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ ‖(x : ℂ) ^ s‖ * M₁) (Ioo (0 : ℝ) 1) :=
      (integrableOn_cpow_Ioo (s := s) (by linarith)).norm.mul_const M₁
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ s * deriv φ x)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ isOpen_Ioo.measurableSet
      refine ContinuousOn.mul ?_ (hφ'_cont.mono Ioo_subset_Icc_self)
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx ↦
        Or.inl (by exact_mod_cast hx.1)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM₁ x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  -- For any `ε ∈ (0, 1)`, IBP on `[ε, 1]`.
  have hibp : ∀ ε ∈ Ioo (0 : ℝ) 1,
      s * (∫ x in ε..1, (x : ℂ) ^ (s - 1) * φ x) =
        φ 1 - (ε : ℂ) ^ s * φ ε - ∫ x in ε..1, (x : ℂ) ^ s * deriv φ x := by
    intro ε hε
    have hu : ∀ x ∈ uIcc ε 1, HasDerivAt φ (deriv φ x) x := fun x hx ↦ by
      rw [uIcc_of_le hε.2.le] at hx
      have hxW : x ∈ W := hIcc ⟨hε.1.le.trans hx.1, hx.2⟩
      exact (hφ.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hxW) |>.hasDerivAt
    have hv : ∀ x ∈ uIcc ε 1, HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x :=
      fun x hx ↦ by
        rw [uIcc_of_le hε.2.le] at hx
        exact hasDerivAt_ofReal_cpow (hε.1.trans_le hx.1) s
    have hu' : IntervalIntegrable (deriv φ) volume ε 1 :=
      (hφ'_cont.mono (Icc_subset_Icc hε.1.le le_rfl)).intervalIntegrable_of_Icc hε.2.le
    have hv' : IntervalIntegrable (fun x : ℝ ↦ s * (x : ℂ) ^ (s - 1)) volume ε 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc hε.2.le ?_
      refine ContinuousOn.mul continuousOn_const ?_
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx ↦
        Or.inl (by exact_mod_cast hε.1.trans_le hx.1)
    have hEq := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at hEq
    have hL : ∫ x in ε..1, φ x * (s * (x : ℂ) ^ (s - 1)) =
        s * ∫ x in ε..1, (x : ℂ) ^ (s - 1) * φ x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    have hR : ∫ x in ε..1, deriv φ x * (x : ℂ) ^ s =
        ∫ x in ε..1, (x : ℂ) ^ s * deriv φ x :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hL, hR] at hEq
    simpa [mul_comm] using hEq
  -- Take limit as `ε → 0⁺` along `𝓝[>] (0 : ℝ)`.
  have hI0_int : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * φ x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hint0
  have hI1_int : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ s * deriv φ x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hint1
  have hnhds_sub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
    nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact Ioo_subset_Icc_self hx)
  have hlim_L : Tendsto (fun ε : ℝ ↦ s * ∫ x in ε..1, (x : ℂ) ^ (s - 1) * φ x)
      (𝓝[>] 0) (𝓝 (s * ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * φ x)) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ x in ε..1, (x : ℂ) ^ (s - 1) * φ x) (Icc 0 1) := by
      have hint0' : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * φ x) (uIcc (1 : ℝ) 0) volume := by
        rw [uIcc_of_ge zero_le_one]
        exact hint0.congr_set_ae Ioo_ae_eq_Icc.symm
      have hsymm : ContinuousOn (fun ε : ℝ ↦ ∫ x in (1 : ℝ)..ε, (x : ℂ) ^ (s - 1) * φ x) (Icc 0 1) := by
        simpa [uIcc_of_ge zero_le_one] using
          intervalIntegral.continuousOn_primitive_interval hint0'
      have hneg : (fun ε : ℝ ↦ ∫ x in ε..1, (x : ℂ) ^ (s - 1) * φ x) =
          fun ε : ℝ ↦ -(∫ x in (1 : ℝ)..ε, (x : ℂ) ^ (s - 1) * φ x) := by
        ext ε; exact intervalIntegral.integral_symm 1 ε
      rw [hneg]
      exact hsymm.neg
    have ht : Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, (x : ℂ) ^ (s - 1) * φ x) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * φ x)) :=
      (hcont 0 (left_mem_Icc.mpr zero_le_one)).mono_left hnhds_sub
    exact tendsto_const_nhds.mul ht
  have hlim_R1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ s * φ ε) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun ε : ℝ ↦ ‖(ε : ℂ) ^ s‖) (𝓝[>] 0) (𝓝 0) := by
      have hr : Tendsto (fun ε : ℝ ↦ ε ^ s.re) (𝓝[>] 0) (𝓝 (0 ^ s.re)) :=
        (Real.continuousAt_rpow_const 0 s.re (Or.inr hs.le)).tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow hs.ne'] at hr
      refine hr.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (Complex.norm_cpow_eq_rpow_re_of_pos hε s).symm
    have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
      (hφ_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left hnhds_sub
    have hpow0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hpow
    simpa using hpow0.mul hφ0
  have hlim_R2 : Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, (x : ℂ) ^ s * deriv φ x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, (x : ℂ) ^ s * deriv φ x)) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ x in ε..1, (x : ℂ) ^ s * deriv φ x) (Icc 0 1) := by
      have hint1' : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ s * deriv φ x) (uIcc (1 : ℝ) 0) volume := by
        rw [uIcc_of_ge zero_le_one]
        exact hint1.congr_set_ae Ioo_ae_eq_Icc.symm
      have hsymm : ContinuousOn (fun ε : ℝ ↦ ∫ x in (1 : ℝ)..ε, (x : ℂ) ^ s * deriv φ x) (Icc 0 1) := by
        simpa [uIcc_of_ge zero_le_one] using
          intervalIntegral.continuousOn_primitive_interval hint1'
      have hneg : (fun ε : ℝ ↦ ∫ x in ε..1, (x : ℂ) ^ s * deriv φ x) =
          fun ε : ℝ ↦ -(∫ x in (1 : ℝ)..ε, (x : ℂ) ^ s * deriv φ x) := by
        ext ε; exact intervalIntegral.integral_symm 1 ε
      rw [hneg]
      exact hsymm.neg
    exact (hcont 0 (left_mem_Icc.mpr zero_le_one)).mono_left hnhds_sub
  have hlim_R : Tendsto (fun ε : ℝ ↦ φ 1 - (ε : ℂ) ^ s * φ ε - ∫ x in ε..1, (x : ℂ) ^ s * deriv φ x)
      (𝓝[>] 0) (𝓝 (φ 1 - ∫ x in (0 : ℝ)..1, (x : ℂ) ^ s * deriv φ x)) := by
    simpa using (tendsto_const_nhds.sub hlim_R1).sub hlim_R2
  have hlim_L' : Tendsto (fun ε : ℝ ↦ φ 1 - (ε : ℂ) ^ s * φ ε - ∫ x in ε..1, (x : ℂ) ^ s * deriv φ x)
      (𝓝[>] 0) (𝓝 (s * ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * φ x)) := by
    refine hlim_L.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact hibp ε hε
  have hfinal := tendsto_nhds_unique hlim_L' hlim_R
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hfinal
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hfinal
  exact hfinal

/-- `N`-fold 1D Gamma-regularized Mellin IBP identity for `s.re > 0`. -/
lemma oneDim_mellin_ibp (N : ℕ) {s : ℂ} (hs : 0 < s.re) {W : Set ℝ} (hW : IsOpen W)
    (hIcc : Icc (0 : ℝ) 1 ⊆ W) {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ ⊤ φ W) :
    (Complex.Gamma s)⁻¹ * ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * φ x =
      (∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * (Complex.Gamma (s + k + 1))⁻¹ * iteratedDeriv k φ 1) +
      (-1 : ℂ) ^ N * (Complex.Gamma (s + N))⁻¹ *
        ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s + N - 1) * iteratedDeriv N φ x := by
  induction N generalizing s φ with
  | zero =>
    simp
  | succ N ih =>
    have hstep := oneDim_mellin_ibp_step hs hW hIcc (hφ.of_le le_top)
    have hφ' : ContDiffOn ℝ ⊤ (deriv φ) W := by
      have := hφ.deriv_of_isOpen (m := ⊤) hW le_top
      simpa using this
    have hs1 : 0 < (s + 1).re := by simp; linarith
    have hrec := ih hs1 hφ'
    rw [hstep]
    have hsub : (Complex.Gamma (s + 1))⁻¹ * ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ s * deriv φ x =
        (Complex.Gamma (s + 1))⁻¹ * ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ ((s + 1) - 1) * deriv φ x := by
      rw [add_sub_cancel_right]
    rw [hsub, hrec]
    rw [Finset.sum_range_succ']
    have hsum : ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ (k + 1) * (Complex.Gamma (s + ↑(k + 1) + 1))⁻¹ * iteratedDeriv (k + 1) φ 1 =
        - ∑ k ∈ Finset.range N,
          (-1 : ℂ) ^ k * (Complex.Gamma ((s + 1) + ↑k + 1))⁻¹ * iteratedDeriv k (deriv φ) 1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_succ', pow_succ]
      have : s + ↑(k + 1) + 1 = (s + 1) + ↑k + 1 := by push_cast; ring
      rw [this]; ring
    have htail : (-1 : ℂ) ^ (N + 1) * (Complex.Gamma (s + ↑(N + 1)))⁻¹ *
          ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s + ↑(N + 1) - 1) * iteratedDeriv (N + 1) φ x =
        - ((-1 : ℂ) ^ N * (Complex.Gamma ((s + 1) + ↑N))⁻¹ *
          ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ ((s + 1) + ↑N - 1) * iteratedDeriv N (deriv φ) x) := by
      have h1 : s + ↑(N + 1) = (s + 1) + ↑N := by push_cast; ring
      rw [h1, pow_succ]
      have h3 : (fun x : ℝ ↦ (x : ℂ) ^ ((s + 1) + ↑N - 1) * iteratedDeriv (N + 1) φ x) =
          (fun x : ℝ ↦ (x : ℂ) ^ ((s + 1) + ↑N - 1) * iteratedDeriv N (deriv φ) x) := by
        ext x; rw [iteratedDeriv_succ']
      rw [h3]; ring
    rw [hsum, htail]
    simp only [pow_zero, Nat.cast_zero, add_zero, one_mul, iteratedDeriv_zero]
    ring

end OneDimMellin

section MultiDimMellin

/-- Recursive sequential partial derivative in the `m` real coordinates `u : Fin m → ℝ`. -/
noncomputable def iterPartialSeq : ∀ {m : ℕ}, (Fin m → ℕ) → ((Fin m → ℝ) → ℂ) → (Fin m → ℝ) → ℂ
  | 0, _, f, u => f u
  | _ + 1, α, f, u =>
    iterPartialSeq (Fin.tail α)
      (fun y ↦ iteratedDeriv (α 0) (fun t ↦ f (Fin.cons t y)) (u 0))
      (Fin.tail u)

/-- Recursive `m`-dimensional Gamma-regularized Mellin operator of order `N`. -/
noncomputable def mellinReg {E : Type*} :
    ∀ (m : ℕ) (_N : ℕ) (_lam : Fin m → E → ℂ) (_Φ : E → (Fin m → ℝ) → ℂ), E → ℂ
  | 0, _, _, Φ, p => Φ p Fin.elim0
  | m + 1, N, lam, Φ, p =>
    (∑ k ∈ Finset.range N,
      (-1 : ℂ) ^ k * (Complex.Gamma (lam 0 p + k + 1))⁻¹ *
        mellinReg m N (lam ∘ Fin.succ)
          (fun q y ↦ iteratedDeriv k (fun t ↦ Φ q (Fin.cons t y)) 1) p) +
    (-1 : ℂ) ^ N * (Complex.Gamma (lam 0 p + N))⁻¹ *
      ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
        mellinReg m N (lam ∘ Fin.succ)
          (fun q y ↦ iteratedDeriv N (fun t ↦ Φ q (Fin.cons t y)) x) p

/-- A family `Φ : K → E → (Fin m → ℝ) → ℂ` indexed by a compact space `K` is `MellinGood` if
every sequential real partial derivative `iterPartialSeq α` is jointly continuous on `K × E × [0,1]^m`,
holomorphic in `p ∈ E`, with jointly continuous complex Fréchet derivative in `p`. -/
structure MellinGood (K E : Type*) [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) (Φ : K → E → (Fin m → ℝ) → ℂ) : Prop where
  cont : ∀ α : Fin m → ℕ,
    ContinuousOn (fun z : K × E × (Fin m → ℝ) ↦ iterPartialSeq α (Φ z.1 z.2.1) z.2.2)
      (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)))
  diff : ∀ (α : Fin m → ℕ) (k : K) (u : Fin m → ℝ),
    u ∈ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1) →
    Differentiable ℂ (fun p : E ↦ iterPartialSeq α (Φ k p) u)
  fderiv_cont : ∀ α : Fin m → ℕ,
    ContinuousOn
      (fun z : K × E × (Fin m → ℝ) ↦ fderiv ℂ (fun p : E ↦ iterPartialSeq α (Φ z.1 p) z.2.2) z.2.1)
      (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)))

private lemma continuous_fin_cons {m : ℕ} :
    Continuous (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  continuous_pi fun i ↦ by
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd

private lemma iterPartialSeq_cons {m : ℕ} (r : ℕ) (α : Fin m → ℕ)
    (f : (Fin (m + 1) → ℝ) → ℂ) (t : ℝ) (y : Fin m → ℝ) :
    iterPartialSeq (Fin.cons r α) f (Fin.cons (α := fun _ ↦ ℝ) t y) =
      iterPartialSeq α (fun y' ↦ iteratedDeriv r (fun s ↦ f (Fin.cons s y')) t) y := by
  simp [iterPartialSeq]

/-- Passing from `m + 1` to `m` by fixing `u_0 = 1` preserves `MellinGood`. -/
lemma MellinGood.slice_one {K E : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    {Φ : K → E → (Fin (m + 1) → ℝ) → ℂ} (hΦ : MellinGood K E (m + 1) Φ) (r : ℕ) :
    MellinGood K E m (fun k p y ↦ iteratedDeriv r (fun t ↦ Φ k p (Fin.cons t y)) 1) where
  cont α := by
    have hmap : Continuous (fun z : K × E × (Fin m → ℝ) ↦
        (z.1, z.2.1, Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) z.2.2)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fin_cons.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
    have hmem : MapsTo (fun z : K × E × (Fin m → ℝ) ↦
          (z.1, z.2.1, Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) z.2.2))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1))) := by
      rintro ⟨k, p, y⟩ ⟨_, _, hy⟩
      refine ⟨trivial, trivial, fun i _ ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ hy j trivial) i
      exact right_mem_Icc.mpr zero_le_one
    have hc := (hΦ.cont (Fin.cons r α)).comp hmap.continuousOn hmem
    refine hc.congr fun z _ ↦ ?_
    exact (iterPartialSeq_cons r α (Φ z.1 z.2.1) 1 z.2.2).symm
  diff α k y hy := by
    have hy' : Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) y ∈
        Set.univ.pi (fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1) :=
      fun i _ ↦ Fin.cases (right_mem_Icc.mpr zero_le_one) (fun j ↦ hy j trivial) i
    have hd := hΦ.diff (Fin.cons r α) k (Fin.cons (α := fun _ ↦ ℝ) 1 y) hy'
    have hEq : (fun p : E ↦ iterPartialSeq α
        (fun y' ↦ iteratedDeriv r (fun t ↦ Φ k p (Fin.cons t y')) 1) y) =
        fun p : E ↦ iterPartialSeq (Fin.cons r α) (Φ k p) (Fin.cons (α := fun _ ↦ ℝ) 1 y) := by
      ext p; exact (iterPartialSeq_cons r α (Φ k p) 1 y).symm
    rw [hEq]; exact hd
  fderiv_cont α := by
    have hmap : Continuous (fun z : K × E × (Fin m → ℝ) ↦
        (z.1, z.2.1, Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) z.2.2)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fin_cons.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
    have hmem : MapsTo (fun z : K × E × (Fin m → ℝ) ↦
          (z.1, z.2.1, Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) z.2.2))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1))) := by
      rintro ⟨k, p, y⟩ ⟨_, _, hy⟩
      refine ⟨trivial, trivial, fun i _ ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ hy j trivial) i
      exact right_mem_Icc.mpr zero_le_one
    have hfc := (hΦ.fderiv_cont (Fin.cons r α)).comp hmap.continuousOn hmem
    refine hfc.congr fun z _ ↦ ?_
    have hEq : (fun p : E ↦ iterPartialSeq α
        (fun y' ↦ iteratedDeriv r (fun t ↦ Φ z.1 p (Fin.cons t y')) 1) z.2.2) =
        fun p : E ↦ iterPartialSeq (Fin.cons r α) (Φ z.1 p)
          (Fin.cons (α := fun _ ↦ ℝ) 1 z.2.2) := by
      ext p; exact (iterPartialSeq_cons r α (Φ z.1 p) 1 z.2.2).symm
    exact congrArg (fun f ↦ fderiv ℂ f z.2.1) hEq

/-- Passing from `m + 1` to `m` by promoting `u_0 ∈ [0, 1]` into the compact parameter space
`K × Icc 0 1` preserves `MellinGood`. -/
lemma MellinGood.slice_Icc {K E : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    {Φ : K → E → (Fin (m + 1) → ℝ) → ℂ} (hΦ : MellinGood K E (m + 1) Φ) (r : ℕ) :
    MellinGood (K × Set.Icc (0 : ℝ) 1) E m
      (fun kx p y ↦ iteratedDeriv r (fun t ↦ Φ kx.1 p (Fin.cons t y)) kx.2.1) where
  cont α := by
    have hmap : Continuous (fun z : (K × Set.Icc (0 : ℝ) 1) × E × (Fin m → ℝ) ↦
        (z.1.1, z.2.1, Fin.cons (α := fun _ ↦ ℝ) z.1.2.1 z.2.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fin_cons.comp
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_snd))))
    have hmem : MapsTo (fun z : (K × Set.Icc (0 : ℝ) 1) × E × (Fin m → ℝ) ↦
          (z.1.1, z.2.1, Fin.cons (α := fun _ ↦ ℝ) z.1.2.1 z.2.2))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1))) := by
      rintro ⟨⟨k, x⟩, p, y⟩ ⟨_, _, hy⟩
      refine ⟨trivial, trivial, fun i _ ↦ ?_⟩
      exact Fin.cases x.2 (fun j ↦ hy j trivial) i
    have hc := (hΦ.cont (Fin.cons r α)).comp hmap.continuousOn hmem
    refine hc.congr fun z _ ↦ ?_
    exact (iterPartialSeq_cons r α (Φ z.1.1 z.2.1) z.1.2.1 z.2.2).symm
  diff α kx y hy := by
    have hy' : Fin.cons (α := fun _ ↦ ℝ) kx.2.1 y ∈
        Set.univ.pi (fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1) :=
      fun i _ ↦ Fin.cases kx.2.2 (fun j ↦ hy j trivial) i
    have hd := hΦ.diff (Fin.cons r α) kx.1 (Fin.cons (α := fun _ ↦ ℝ) kx.2.1 y) hy'
    have hEq : (fun p : E ↦ iterPartialSeq α
        (fun y' ↦ iteratedDeriv r (fun t ↦ Φ kx.1 p (Fin.cons t y')) kx.2.1) y) =
        fun p : E ↦ iterPartialSeq (Fin.cons r α) (Φ kx.1 p)
          (Fin.cons (α := fun _ ↦ ℝ) kx.2.1 y) := by
      ext p; exact (iterPartialSeq_cons r α (Φ kx.1 p) kx.2.1 y).symm
    rw [hEq]; exact hd
  fderiv_cont α := by
    have hmap : Continuous (fun z : (K × Set.Icc (0 : ℝ) 1) × E × (Fin m → ℝ) ↦
        (z.1.1, z.2.1, Fin.cons (α := fun _ ↦ ℝ) z.1.2.1 z.2.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fin_cons.comp
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_snd))))
    have hmem : MapsTo (fun z : (K × Set.Icc (0 : ℝ) 1) × E × (Fin m → ℝ) ↦
          (z.1.1, z.2.1, Fin.cons (α := fun _ ↦ ℝ) z.1.2.1 z.2.2))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1))) := by
      rintro ⟨⟨k, x⟩, p, y⟩ ⟨_, _, hy⟩
      refine ⟨trivial, trivial, fun i _ ↦ ?_⟩
      exact Fin.cases x.2 (fun j ↦ hy j trivial) i
    have hfc := (hΦ.fderiv_cont (Fin.cons r α)).comp hmap.continuousOn hmem
    refine hfc.congr fun z _ ↦ ?_
    have hEq : (fun p : E ↦ iterPartialSeq α
        (fun y' ↦ iteratedDeriv r (fun t ↦ Φ z.1.1 p (Fin.cons t y')) z.1.2.1) z.2.2) =
        fun p : E ↦ iterPartialSeq (Fin.cons r α) (Φ z.1.1 p)
          (Fin.cons (α := fun _ ↦ ℝ) z.1.2.1 z.2.2) := by
      ext p; exact (iterPartialSeq_cons r α (Φ z.1.1 p) z.1.2.1 z.2.2).symm
    exact congrArg (fun f ↦ fderiv ℂ f z.2.1) hEq

/-- The open domain `{p : E | ∀ i, -(N : ℝ) < (lam i p).re}`. -/
def mellinDomain {E : Type*} {m : ℕ} (N : ℕ) (lam : Fin m → E → ℂ) : Set E :=
  {p : E | ∀ i : Fin m, -(N : ℝ) < (lam i p).re}

lemma isOpen_mellinDomain {E : Type*} [TopologicalSpace E] {m : ℕ} (N : ℕ)
    {lam : Fin m → E → ℂ} (hlam : ∀ i, Continuous (lam i)) :
    IsOpen (mellinDomain N lam) := by
  have heq : mellinDomain N lam = ⋂ i : Fin m, {p : E | -(N : ℝ) < (lam i p).re} := by
    ext p; simp [mellinDomain]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (Complex.continuous_re.comp (hlam i))

/-- Helper: multiplying a holomorphic-with-continuous-fderiv scalar function `c : E → ℂ`
by a `K`-parameterized holomorphic-with-continuous-fderiv family `H : K → E → ℂ`. -/
private lemma mul_holomorphic_and_cont {K E : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U)
    {c : E → ℂ} (hc_diff : DifferentiableOn ℂ c U)
    (hc_fcont : ContinuousOn (fderiv ℂ c) U)
    {H : K → E → ℂ} (hH_diff : ∀ k, DifferentiableOn ℂ (H k) U)
    (hH_cont : ContinuousOn (fun kp : K × E ↦ H kp.1 kp.2) (Set.univ ×ˢ U))
    (hH_fcont : ContinuousOn (fun kp : K × E ↦ fderiv ℂ (H kp.1) kp.2) (Set.univ ×ˢ U)) :
    (∀ k, DifferentiableOn ℂ (fun p ↦ c p * H k p) U) ∧
    ContinuousOn (fun kp : K × E ↦ c kp.2 * H kp.1 kp.2) (Set.univ ×ˢ U) ∧
    ContinuousOn (fun kp : K × E ↦ fderiv ℂ (fun p ↦ c p * H kp.1 p) kp.2) (Set.univ ×ˢ U) := by
  have hsnd : ContinuousOn (fun kp : K × E ↦ kp.2) (Set.univ ×ˢ U) := continuous_snd.continuousOn
  refine ⟨fun k ↦ hc_diff.mul (hH_diff k), ?_, ?_⟩
  · exact (hc_diff.continuousOn.comp hsnd (fun _ h ↦ h.2)).mul hH_cont
  · have hEq : Set.EqOn
        (fun kp : K × E ↦ fderiv ℂ (fun p ↦ c p * H kp.1 p) kp.2)
        (fun kp : K × E ↦ c kp.2 • fderiv ℂ (H kp.1) kp.2 + H kp.1 kp.2 • fderiv ℂ c kp.2)
        (Set.univ ×ˢ U) := by
      rintro ⟨k, p⟩ ⟨_, hp⟩
      have hd1 : DifferentiableAt ℂ c p := hc_diff.differentiableAt (hU.mem_nhds hp)
      have hd2 : DifferentiableAt ℂ (H k) p := (hH_diff k).differentiableAt (hU.mem_nhds hp)
      exact (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv
    refine ContinuousOn.congr ?_ hEq
    refine ContinuousOn.add ?_ ?_
    · exact (hc_diff.continuousOn.comp hsnd (fun _ h ↦ h.2)).smul hH_fcont
    · exact hH_cont.smul (hc_fcont.comp hsnd (fun _ h ↦ h.2))

/-- Helper: `p ↦ c₀ * (Complex.Gamma (lam p + a))⁻¹` is entire with continuous `fderiv ℂ`. -/
private lemma one_div_Gamma_comp_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → ℂ} (hlam : Differentiable ℂ lam) (hlam' : Continuous (fderiv ℂ lam))
    (c₀ a : ℂ) :
    Differentiable ℂ (fun p ↦ c₀ * (Complex.Gamma (lam p + a))⁻¹) ∧
    Continuous (fderiv ℂ (fun p ↦ c₀ * (Complex.Gamma (lam p + a))⁻¹)) := by
  let g : ℂ → ℂ := fun z ↦ c₀ * (Complex.Gamma (z + a))⁻¹
  have hg_diff : Differentiable ℂ g := fun z ↦
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const a) z).const_mul c₀
  have hg_cont_deriv : Continuous (deriv g) :=
    (hg_diff.contDiff (n := 2)).continuous_deriv (by decide)
  have hcomp_diff : Differentiable ℂ (fun p ↦ g (lam p)) := hg_diff.comp hlam
  refine ⟨hcomp_diff, ?_⟩
  have hfeq : fderiv ℂ (fun p ↦ g (lam p)) = fun p ↦ deriv g (lam p) • fderiv ℂ lam p := by
    ext p v
    have hhd : HasFDerivAt (fun p ↦ g (lam p)) (deriv g (lam p) • fderiv ℂ lam p) p :=
      (hg_diff (lam p)).hasDerivAt.comp_hasFDerivAt p (hlam p).hasFDerivAt
    rw [hhd.fderiv]
  rw [hfeq]
  exact (hg_cont_deriv.comp hlam.continuous).smul hlam'

/-- Standalone parametric Mellin integral step: given an abstract family `g : K × Icc 0 1 → E → ℂ`
that is holomorphic on an open set `V` with jointly continuous value and `fderiv ℂ`, the integral
`J k p = ∫ x in Ioo 0 1, x^(lam0 p + N - 1) * g (k, clamp x) p` is holomorphic on
`U = V ∩ {p | -(N : ℝ) < (lam0 p).re}` with jointly continuous value and `fderiv ℂ`. -/
private lemma mellin_integral_step {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [FirstCountableTopology K] [Nonempty K]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) {lam0 : E → ℂ} (hlam0 : Differentiable ℂ lam0) (hlam0' : Continuous (fderiv ℂ lam0))
    {V : Set E} (hV : IsOpen V)
    (g : K × Set.Icc (0 : ℝ) 1 → E → ℂ)
    (hg_diff : ∀ kx, DifferentiableOn ℂ (g kx) V)
    (hg_cont : ContinuousOn (fun z : (K × Set.Icc (0 : ℝ) 1) × E ↦ g z.1 z.2) (Set.univ ×ˢ V))
    (hgf_cont : ContinuousOn (fun z : (K × Set.Icc (0 : ℝ) 1) × E ↦ fderiv ℂ (g z.1) z.2)
      (Set.univ ×ˢ V)) :
    let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let U : Set E := V ∩ {p : E | -(N : ℝ) < (lam0 p).re}
    let J : K → E → ℂ := fun k p ↦
      ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam0 p + N - 1) * g (k, clamp x) p
    (∀ k : K, DifferentiableOn ℂ (J k) U) ∧
    ContinuousOn (fun kp : K × E ↦ J kp.1 kp.2) (Set.univ ×ˢ U) ∧
    ContinuousOn (fun kp : K × E ↦ fderiv ℂ (J kp.1) kp.2) (Set.univ ×ˢ U) := by
  intro clamp U J
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hU_open : IsOpen U :=
    hV.inter (isOpen_lt continuous_const (Complex.continuous_re.comp hlam0.continuous))
  have hlocal : ∀ p₀ ∈ U,
      ∃ δ > 0, Metric.ball p₀ δ ⊆ U ∧
        (∀ k : K, ∀ p ∈ Metric.ball p₀ δ, DifferentiableAt ℂ (J k) p) ∧
        ContinuousOn (fun kp : K × E ↦ J kp.1 kp.2) (Set.univ ×ˢ Metric.ball p₀ δ) ∧
        ContinuousOn (fun kp : K × E ↦ fderiv ℂ (J kp.1) kp.2) (Set.univ ×ˢ Metric.ball p₀ δ) := by
    intro p₀ hp₀
    have hpos : 0 < (lam0 p₀).re + N := by
      have hp2 : -(N : ℝ) < (lam0 p₀).re := hp₀.2
      linarith
    set ε : ℝ := ((lam0 p₀).re + N) / 2
    have hε : 0 < ε := by positivity
    have hopen_sub : IsOpen (U ∩ {p : E | ε < (lam0 p).re + N}) :=
      hU_open.inter (isOpen_lt continuous_const
        ((Complex.continuous_re.comp hlam0.continuous).add continuous_const))
    have hp₀_mem : p₀ ∈ U ∩ {p : E | ε < (lam0 p).re + N} :=
      ⟨hp₀, by dsimp [ε]; linarith⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_sub p₀ hp₀_mem
    have h1 : ∀ kx : K × Set.Icc (0 : ℝ) 1,
        ∃ W ∈ 𝓝 kx, ∃ r₁ > 0, ∃ C₀ C₁ : ℝ,
          0 ≤ C₀ ∧ 0 ≤ C₁ ∧
          ∀ kx' ∈ W, ∀ p ∈ Metric.ball p₀ r₁, ‖g kx' p‖ ≤ C₀ ∧ ‖fderiv ℂ (g kx') p‖ ≤ C₁ := by
      intro kx
      have hmem_dom : (kx, p₀) ∈ (Set.univ : Set (K × Set.Icc (0 : ℝ) 1)) ×ˢ V := ⟨trivial, hp₀.1⟩
      have hc1 : ContinuousAt (fun z : (K × Set.Icc (0 : ℝ) 1) × E ↦ g z.1 z.2) (kx, p₀) :=
        hg_cont.continuousAt ((isOpen_univ.prod hV).mem_nhds hmem_dom)
      have hc2 : ContinuousAt (fun z : (K × Set.Icc (0 : ℝ) 1) × E ↦ fderiv ℂ (g z.1) z.2) (kx, p₀) :=
        hgf_cont.continuousAt ((isOpen_univ.prod hV).mem_nhds hmem_dom)
      have hnb1 : ∀ᶠ z in 𝓝 (kx, p₀), ‖g z.1 z.2‖ ≤ ‖g kx p₀‖ + 1 :=
        (continuous_norm.continuousAt.comp hc1).eventually (ge_mem_nhds (lt_add_one _))
      have hnb2 : ∀ᶠ z in 𝓝 (kx, p₀), ‖fderiv ℂ (g z.1) z.2‖ ≤ ‖fderiv ℂ (g kx) p₀‖ + 1 :=
        (continuous_norm.continuousAt.comp hc2).eventually (ge_mem_nhds (lt_add_one _))
      rw [nhds_prod_eq] at hnb1 hnb2
      obtain ⟨W, hW, V₁, hV₁, hWV⟩ := Filter.eventually_prod_iff.mp (hnb1.and hnb2)
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hV₁
      exact ⟨{kx' | W kx'}, hW, r₁, hr₁, ‖g kx p₀‖ + 1, ‖fderiv ℂ (g kx) p₀‖ + 1,
        by positivity, by positivity, fun kx' hkx' p hp ↦ hWV hkx' (hr₁_sub hp)⟩
    choose W hW r₁ hr₁ C₀ C₁ hC₀_nn hC₁_nn hC using h1
    have hcov : (Set.univ : Set (K × Set.Icc (0 : ℝ) 1)) ⊆ ⋃ kx, interior (W kx) :=
      fun kx _ ↦ Set.mem_iUnion.mpr ⟨kx, mem_interior_iff_mem_nhds.mpr (hW kx)⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun kx ↦ interior (W kx))
      (fun _ ↦ isOpen_interior) hcov
    have hs_ne : s.Nonempty := by
      obtain ⟨k₀⟩ := ‹Nonempty K›
      have hmem : (k₀, (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) ∈
          ⋃ kx ∈ s, interior (W kx) := hs trivial
      obtain ⟨kx, hkx, _⟩ := Set.mem_iUnion₂.mp hmem
      exact ⟨kx, hkx⟩
    have hlam_nb : ∃ r₂ > 0, ∀ p ∈ Metric.ball p₀ r₂,
        ‖fderiv ℂ lam0 p‖ ≤ ‖fderiv ℂ lam0 p₀‖ + 1 := by
      have hnb : ∀ᶠ p in 𝓝 p₀, ‖fderiv ℂ lam0 p‖ ≤ ‖fderiv ℂ lam0 p₀‖ + 1 :=
        (continuous_norm.continuousAt.comp hlam0'.continuousAt).eventually
          (ge_mem_nhds (lt_add_one _))
      exact Metric.mem_nhds_iff.mp hnb
    obtain ⟨r₂, hr₂, hr₂_bd⟩ := hlam_nb
    set δ : ℝ := min r₀ (min r₂ (s.inf' hs_ne r₁))
    have hδ_pos : 0 < δ :=
      lt_min hr₀_pos (lt_min hr₂ ((Finset.lt_inf'_iff hs_ne).mpr fun kx _ ↦ hr₁ kx))
    set M₀ : ℝ := s.sup' hs_ne C₀
    set M₁ : ℝ := s.sup' hs_ne C₁
    set M₂ : ℝ := ‖fderiv ℂ lam0 p₀‖ + 1
    have hM₀_nn : 0 ≤ M₀ := by
      obtain ⟨kx, hkx⟩ := hs_ne
      exact (hC₀_nn kx).trans (Finset.le_sup' C₀ hkx)
    have hball_sub : Metric.ball p₀ δ ⊆ U :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans (hr₀_sub.trans Set.inter_subset_left)
    have hball_eps : ∀ p ∈ Metric.ball p₀ δ, ε ≤ (lam0 p).re + N := fun p hp ↦
      (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hp)).2.le
    have hball_g : ∀ kx : K × Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.ball p₀ δ,
        ‖g kx p‖ ≤ M₀ ∧ ‖fderiv ℂ (g kx) p‖ ≤ M₁ := fun kx p hp ↦ by
      obtain ⟨kx₀, hkx₀s, hkx_in⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ kx))
      have hp1 : p ∈ Metric.ball p₀ (r₁ kx₀) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
          (Finset.inf'_le r₁ hkx₀s))) hp
      have hbd := hC kx₀ kx (interior_subset hkx_in) p hp1
      exact ⟨hbd.1.trans (Finset.le_sup' C₀ hkx₀s), hbd.2.trans (Finset.le_sup' C₁ hkx₀s)⟩
    have hball_lam : ∀ p ∈ Metric.ball p₀ δ, ‖fderiv ℂ lam0 p‖ ≤ M₂ := fun p hp ↦
      hr₂_bd p (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp)
    let F : K → E → ℝ → ℂ := fun k p x ↦ (x : ℂ) ^ (lam0 p + N - 1) * g (k, clamp x) p
    let F' : K → E → ℝ → (E →L[ℂ] ℂ) := fun k p x ↦
      ((x : ℂ) ^ (lam0 p + N - 1)) •
        (((Real.log x : ℂ) * g (k, clamp x) p) • fderiv ℂ lam0 p +
          fderiv ℂ (g (k, clamp x)) p)
    have hF_bound : ∀ k : K, ∀ p ∈ Metric.ball p₀ δ, ∀ x ∈ Ioo (0 : ℝ) 1,
        ‖F k p x‖ ≤ x ^ (ε - 1) * M₀ := fun k p hp x hx ↦ by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      have hre : ε - 1 ≤ (lam0 p + ↑N - 1).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith [hball_eps p hp]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hre)
        (hball_g (k, clamp x) p hp).1 (norm_nonneg _) (Real.rpow_nonneg hx.1.le _)
    have hF'_bound : ∀ k : K, ∀ p ∈ Metric.ball p₀ δ, ∀ x ∈ Ioo (0 : ℝ) 1,
        ‖F' k p x‖ ≤ x ^ (ε - 1) * (|Real.log x| * M₀ * M₂ + M₁) := fun k p hp x hx ↦ by
      dsimp only [F']
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      have hre : ε - 1 ≤ (lam0 p + ↑N - 1).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith [hball_eps p hp]
      refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hre) ?_
        (norm_nonneg _) (Real.rpow_nonneg hx.1.le _)
      refine (norm_add_le _ _).trans (add_le_add ?_ (hball_g (k, clamp x) p hp).2)
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hball_g (k, clamp x) p hp).1 (abs_nonneg _))
        (hball_lam p hp) (norm_nonneg _) (mul_nonneg (abs_nonneg _) hM₀_nn)
    have hint_b0 : IntegrableOn (fun x : ℝ ↦ x ^ (ε - 1) * M₀) (Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1)).1.mono_set
        Ioo_subset_Ioc_self).mul_const M₀
    have hint_b1 : IntegrableOn (fun x : ℝ ↦ x ^ (ε - 1) * (|Real.log x| * M₀ * M₂ + M₁))
        (Ioo (0 : ℝ) 1) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ (|Real.log x| * x ^ (ε - 1)) * (M₀ * M₂))
          (Ioo (0 : ℝ) 1) :=
        (integrableOn_abs_log_mul_rpow_Ioo (by linarith : -1 < ε - 1)).mul_const (M₀ * M₂)
      have h2 : IntegrableOn (fun x : ℝ ↦ x ^ (ε - 1) * M₁) (Ioo (0 : ℝ) 1) :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1)).1.mono_set
          Ioo_subset_Ioc_self).mul_const M₁
      exact (h1.add h2).congr_fun (fun x _ ↦ by simp only [Pi.add_apply]; ring) isOpen_Ioo.measurableSet
    have hF_meas : ∀ k : K, ∀ p ∈ Metric.ball p₀ δ,
        AEStronglyMeasurable (F k p) (volume.restrict (Ioo (0 : ℝ) 1)) := fun k p hp ↦ by
      refine ContinuousOn.aestronglyMeasurable ?_ isOpen_Ioo.measurableSet
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx ↦
          Or.inl (by exact_mod_cast hx.1)
      · have hmap : Continuous (fun x : ℝ ↦ ((k, clamp x), p)) :=
          (continuous_const.prodMk hclamp_cont).prodMk continuous_const
        exact hg_cont.comp hmap.continuousOn fun x _ ↦ ⟨trivial, (hball_sub hp).1⟩
    have hF'_meas : ∀ k : K, ∀ p ∈ Metric.ball p₀ δ,
        AEStronglyMeasurable (F' k p) (volume.restrict (Ioo (0 : ℝ) 1)) := fun k p hp ↦ by
      refine ContinuousOn.aestronglyMeasurable ?_ isOpen_Ioo.measurableSet
      have hpow : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (lam0 p + N - 1)) (Ioo (0 : ℝ) 1) :=
        ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx ↦
          Or.inl (by exact_mod_cast hx.1)
      have hmap : Continuous (fun x : ℝ ↦ ((k, clamp x), p)) :=
        (continuous_const.prodMk hclamp_cont).prodMk continuous_const
      have hgc : ContinuousOn (fun x : ℝ ↦ g (k, clamp x) p) (Ioo (0 : ℝ) 1) :=
        hg_cont.comp hmap.continuousOn fun x _ ↦ ⟨trivial, (hball_sub hp).1⟩
      have hgfc : ContinuousOn (fun x : ℝ ↦ fderiv ℂ (g (k, clamp x)) p) (Ioo (0 : ℝ) 1) :=
        hgf_cont.comp hmap.continuousOn fun x _ ↦ ⟨trivial, (hball_sub hp).1⟩
      have hlogc : ContinuousOn (fun x : ℝ ↦ (Real.log x : ℂ)) (Ioo (0 : ℝ) 1) :=
        Complex.continuous_ofReal.continuousOn.comp
          (Real.continuousOn_log.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne')
          (fun _ _ ↦ Set.mem_univ _)
      exact hpow.smul (((hlogc.mul hgc).smul continuousOn_const).add hgfc)
    have hF_deriv : ∀ k : K, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Metric.ball p₀ δ,
        HasFDerivAt (fun q ↦ F k q x) (F' k p x) p := fun k x hx p hp ↦ by
      have hpow_eq : (fun q ↦ (x : ℂ) ^ (lam0 q + N - 1)) =
          fun q ↦ Complex.exp ((lam0 q + N - 1) * (Real.log x : ℂ)) := by
        ext q
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.1.ne'),
          ← Complex.ofReal_log hx.1.le, mul_comm]
      have hpow_d : HasFDerivAt (fun q ↦ (x : ℂ) ^ (lam0 q + N - 1))
          (((x : ℂ) ^ (lam0 p + N - 1) * (Real.log x : ℂ)) • fderiv ℂ lam0 p) p := by
        rw [hpow_eq]
        have h1 : HasFDerivAt (fun q ↦ (lam0 q + ↑N - 1) * (Real.log x : ℂ))
            ((Real.log x : ℂ) • fderiv ℂ lam0 p) p := by
          have hl := ((hlam0 p).hasFDerivAt.add_const (↑N : ℂ)).sub_const (1 : ℂ)
          simpa [mul_comm] using hl.const_mul (Real.log x : ℂ)
        have h2 := h1.cexp
        rw [← congrFun hpow_eq p] at h2
        simpa [smul_smul] using h2
      have hg_d : HasFDerivAt (g (k, clamp x)) (fderiv ℂ (g (k, clamp x)) p) p :=
        ((hg_diff (k, clamp x)).differentiableAt (hV.mem_nhds (hball_sub hp).1)).hasFDerivAt
      have hmul := hpow_d.mul hg_d
      convert hmul using 1
      ext v
      simp only [F', smul_apply, add_apply, smul_eq_mul]
      ring
    have hJ_hasFDeriv : ∀ k : K, ∀ p ∈ Metric.ball p₀ δ,
        HasFDerivAt (J k) (∫ x in Ioo (0 : ℝ) 1, F' k p x) p := fun k p hp ↦ by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (Metric.isOpen_ball.mem_nhds hp)
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ hF_meas k q hq)
        ?_ (hF'_meas k p hp) ?_ hint_b1 ?_
      · refine hint_b0.mono' (hF_meas k p hp) ?_
        filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
        exact hF_bound k p hp x hx
      · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx q hq
        exact hF'_bound k q hq x hx
      · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx q hq
        exact hF_deriv k x hx q hq
    have hJ_cont_loc : ContinuousOn (fun kp : K × E ↦ J kp.1 kp.2)
        (Set.univ ×ˢ Metric.ball p₀ δ) := by
      refine continuousOn_of_dominated
        (fun kp hkp ↦ hF_meas kp.1 kp.2 hkp.2)
        (fun kp hkp ↦ by
          filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
          exact hF_bound kp.1 kp.2 hkp.2 x hx)
        hint_b0 ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      have hpow : ContinuousOn (fun kp : K × E ↦ (x : ℂ) ^ (lam0 kp.2 + N - 1))
          (Set.univ ×ˢ Metric.ball p₀ δ) := by
        have h1 : Continuous (fun kp : K × E ↦ lam0 kp.2 + N - 1) :=
          ((hlam0.continuous.comp continuous_snd).add continuous_const).sub continuous_const
        exact ContinuousOn.cpow continuousOn_const h1.continuousOn fun _ _ ↦
          Or.inl (by exact_mod_cast hx.1)
      have hmap : Continuous (fun kp : K × E ↦ ((kp.1, clamp x), kp.2)) :=
        (continuous_fst.prodMk continuous_const).prodMk continuous_snd
      have hgc : ContinuousOn (fun kp : K × E ↦ g (kp.1, clamp x) kp.2)
          (Set.univ ×ˢ Metric.ball p₀ δ) :=
        hg_cont.comp hmap.continuousOn fun kp hkp ↦ ⟨trivial, (hball_sub hkp.2).1⟩
      exact hpow.mul hgc
    have hJf_cont_loc : ContinuousOn (fun kp : K × E ↦ fderiv ℂ (J kp.1) kp.2)
        (Set.univ ×ˢ Metric.ball p₀ δ) := by
      have hEq : Set.EqOn (fun kp : K × E ↦ fderiv ℂ (J kp.1) kp.2)
          (fun kp : K × E ↦ ∫ x in Ioo (0 : ℝ) 1, F' kp.1 kp.2 x)
          (Set.univ ×ˢ Metric.ball p₀ δ) := fun kp hkp ↦ (hJ_hasFDeriv kp.1 kp.2 hkp.2).fderiv
      refine ContinuousOn.congr ?_ hEq
      refine continuousOn_of_dominated
        (fun kp hkp ↦ hF'_meas kp.1 kp.2 hkp.2)
        (fun kp hkp ↦ by
          filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
          exact hF'_bound kp.1 kp.2 hkp.2 x hx)
        hint_b1 ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      have hpow : ContinuousOn (fun kp : K × E ↦ (x : ℂ) ^ (lam0 kp.2 + N - 1))
          (Set.univ ×ˢ Metric.ball p₀ δ) := by
        have h1 : Continuous (fun kp : K × E ↦ lam0 kp.2 + N - 1) :=
          ((hlam0.continuous.comp continuous_snd).add continuous_const).sub continuous_const
        exact ContinuousOn.cpow continuousOn_const h1.continuousOn fun _ _ ↦
          Or.inl (by exact_mod_cast hx.1)
      have hmap : Continuous (fun kp : K × E ↦ ((kp.1, clamp x), kp.2)) :=
        (continuous_fst.prodMk continuous_const).prodMk continuous_snd
      have hgc : ContinuousOn (fun kp : K × E ↦ g (kp.1, clamp x) kp.2)
          (Set.univ ×ˢ Metric.ball p₀ δ) :=
        hg_cont.comp hmap.continuousOn fun kp hkp ↦ ⟨trivial, (hball_sub hkp.2).1⟩
      have hgfc : ContinuousOn (fun kp : K × E ↦ fderiv ℂ (g (kp.1, clamp x)) kp.2)
          (Set.univ ×ˢ Metric.ball p₀ δ) :=
        hgf_cont.comp hmap.continuousOn fun kp hkp ↦ ⟨trivial, (hball_sub hkp.2).1⟩
      have hlamc : ContinuousOn (fun kp : K × E ↦ fderiv ℂ lam0 kp.2)
          (Set.univ ×ˢ Metric.ball p₀ δ) :=
        (hlam0'.comp continuous_snd).continuousOn
      exact hpow.smul (((continuousOn_const.mul hgc).smul hlamc).add hgfc)
    exact ⟨δ, hδ_pos, hball_sub, fun k p hp ↦ (hJ_hasFDeriv k p hp).differentiableAt,
      hJ_cont_loc, hJf_cont_loc⟩
  refine ⟨fun k p hp ↦ ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, _, hdiff, _, _⟩ := hlocal p hp
    exact (hdiff k p (Metric.mem_ball_self hδ)).differentiableWithinAt
  · intro kp hkp
    obtain ⟨δ, hδ, _, _, hcont, _⟩ := hlocal kp.2 hkp.2
    exact (hcont.continuousAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
      ⟨trivial, Metric.mem_ball_self hδ⟩)).continuousWithinAt
  · intro kp hkp
    obtain ⟨δ, hδ, _, _, _, hfcont⟩ := hlocal kp.2 hkp.2
    exact (hfcont.continuousAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
      ⟨trivial, Metric.mem_ball_self hδ⟩)).continuousWithinAt

private lemma continuousOn_finset_sum' {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Core induction: for any `MellinGood` family with compact parameter `K`,
`mellinReg m N lam (Φ k)` is holomorphic on `mellinDomain N lam`, and both the function and its
complex Fréchet derivative are jointly continuous on `K × mellinDomain N lam`. -/
theorem mellinReg_holomorphic_and_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m N : ℕ) :
    ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
      (lam : Fin m → E → ℂ) (_hlam : ∀ i, Differentiable ℂ (lam i))
      (_hlam' : ∀ i, Continuous (fderiv ℂ (lam i)))
      (Φ : K → E → (Fin m → ℝ) → ℂ) (_hΦ : MellinGood K E m Φ),
      (∀ k : K, DifferentiableOn ℂ (fun p ↦ mellinReg m N lam (Φ k) p) (mellinDomain N lam)) ∧
      ContinuousOn (fun kp : K × E ↦ mellinReg m N lam (Φ kp.1) kp.2)
        (Set.univ ×ˢ mellinDomain N lam) ∧
      ContinuousOn (fun kp : K × E ↦ fderiv ℂ (fun p ↦ mellinReg m N lam (Φ kp.1) p) kp.2)
        (Set.univ ×ˢ mellinDomain N lam) := by
  induction m with
  | zero =>
    intro K _ _ _ lam _ _ Φ hΦ
    have h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ Set.univ.pi (fun _ : Fin 0 ↦ Icc (0 : ℝ) 1) :=
      fun i _ ↦ i.elim0
    refine ⟨fun k ↦ (hΦ.diff Fin.elim0 k Fin.elim0 h0).differentiableOn, ?_, ?_⟩
    · have hmap : Continuous (fun kp : K × E ↦ (kp.1, kp.2, (Fin.elim0 : Fin 0 → ℝ))) :=
        continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      have hmem : MapsTo (fun kp : K × E ↦ (kp.1, kp.2, (Fin.elim0 : Fin 0 → ℝ)))
          (Set.univ ×ˢ mellinDomain N lam)
          (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin 0 ↦ Icc (0 : ℝ) 1))) :=
        fun _ _ ↦ ⟨trivial, trivial, h0⟩
      exact (hΦ.cont Fin.elim0).comp hmap.continuousOn hmem
    · have hmap : Continuous (fun kp : K × E ↦ (kp.1, kp.2, (Fin.elim0 : Fin 0 → ℝ))) :=
        continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      have hmem : MapsTo (fun kp : K × E ↦ (kp.1, kp.2, (Fin.elim0 : Fin 0 → ℝ)))
          (Set.univ ×ˢ mellinDomain N lam)
          (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin 0 ↦ Icc (0 : ℝ) 1))) :=
        fun _ _ ↦ ⟨trivial, trivial, h0⟩
      exact (hΦ.fderiv_cont Fin.elim0).comp hmap.continuousOn hmem
  | succ m ih =>
    intro K _ _ _ lam hlam hlam' Φ hΦ
    by_cases hK_ne : Nonempty K
    swap
    · have : IsEmpty K := not_nonempty_iff.mp hK_ne
      exact ⟨fun k ↦ isEmptyElim k,
        fun kp ↦ isEmptyElim kp.1,
        fun kp ↦ isEmptyElim kp.1⟩
    have hlam_succ : ∀ i, Differentiable ℂ ((lam ∘ Fin.succ) i) := fun i ↦ hlam i.succ
    have hlam'_succ : ∀ i, Continuous (fderiv ℂ ((lam ∘ Fin.succ) i)) := fun i ↦ hlam' i.succ
    have hdom_open : IsOpen (mellinDomain N lam) :=
      isOpen_mellinDomain N fun i ↦ (hlam i).continuous
    have hdom_succ_open : IsOpen (mellinDomain N (lam ∘ Fin.succ)) :=
      isOpen_mellinDomain N fun i ↦ (hlam i.succ).continuous
    have hdom_eq : mellinDomain N lam =
        mellinDomain N (lam ∘ Fin.succ) ∩ {p : E | -(N : ℝ) < (lam 0 p).re} := by
      ext p
      simp only [mellinDomain, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.comp_apply]
      constructor
      · intro hp; exact ⟨fun i ↦ hp i.succ, hp 0⟩
      · rintro ⟨h1, h0⟩ i; exact Fin.cases h0 h1 i
    have hdom_sub : mellinDomain N lam ⊆ mellinDomain N (lam ∘ Fin.succ) := by
      rw [hdom_eq]; exact Set.inter_subset_left
    have hbdry : ∀ r : ℕ,
        (∀ k : K, DifferentiableOn ℂ
          (fun p ↦ mellinReg m N (lam ∘ Fin.succ)
            (fun q y ↦ iteratedDeriv r (fun t ↦ Φ k q (Fin.cons t y)) 1) p)
          (mellinDomain N lam)) ∧
        ContinuousOn
          (fun kp : K × E ↦ mellinReg m N (lam ∘ Fin.succ)
            (fun q y ↦ iteratedDeriv r (fun t ↦ Φ kp.1 q (Fin.cons t y)) 1) kp.2)
          (Set.univ ×ˢ mellinDomain N lam) ∧
        ContinuousOn
          (fun kp : K × E ↦ fderiv ℂ (fun p ↦ mellinReg m N (lam ∘ Fin.succ)
            (fun q y ↦ iteratedDeriv r (fun t ↦ Φ kp.1 q (Fin.cons t y)) 1) p) kp.2)
          (Set.univ ×ˢ mellinDomain N lam) := fun r ↦ by
      obtain ⟨hd, hc, hfc⟩ := ih (lam ∘ Fin.succ) hlam_succ hlam'_succ _ (hΦ.slice_one r)
      exact ⟨fun k ↦ (hd k).mono hdom_sub,
             hc.mono (Set.prod_mono Subset.rfl hdom_sub),
             hfc.mono (Set.prod_mono Subset.rfl hdom_sub)⟩
    obtain ⟨hg_diff, hg_cont, hgf_cont⟩ :=
      ih (lam ∘ Fin.succ) hlam_succ hlam'_succ _ (hΦ.slice_Icc N)
    obtain ⟨hJ_d, hJ_c, hJ_fc⟩ :=
      mellin_integral_step N (hlam 0) (hlam' 0) hdom_succ_open _ hg_diff hg_cont hgf_cont
    rw [← hdom_eq] at hJ_d hJ_c hJ_fc
    let J : K → E → ℂ := fun k p ↦
      ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
        mellinReg m N (lam ∘ Fin.succ)
          (fun q y ↦ iteratedDeriv N (fun t ↦ Φ k q (Fin.cons t y)) x) p
    have hJ_congr : ∀ k p,
        (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
          mellinReg m N (lam ∘ Fin.succ)
            (fun q y ↦ iteratedDeriv N (fun t ↦ Φ k q (Fin.cons t y))
              (max 0 (min 1 x))) p) = J k p := fun k p ↦ by
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x hx ↦ ?_
      simp [min_eq_right hx.2.le, max_eq_right hx.1.le]
    have hJ_eq_k : ∀ k, (fun p ↦ ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
        mellinReg m N (lam ∘ Fin.succ)
          (fun q y ↦ iteratedDeriv N (fun t ↦ Φ k q (Fin.cons t y))
            (max 0 (min 1 x))) p) = J k := fun k ↦ funext (hJ_congr k)
    have hJ : (∀ k : K, DifferentiableOn ℂ (J k) (mellinDomain N lam)) ∧
        ContinuousOn (fun kp : K × E ↦ J kp.1 kp.2) (Set.univ ×ˢ mellinDomain N lam) ∧
        ContinuousOn (fun kp : K × E ↦ fderiv ℂ (J kp.1) kp.2) (Set.univ ×ˢ mellinDomain N lam) := by
      refine ⟨fun k ↦ by simpa only [hJ_eq_k k] using hJ_d k,
              by simpa only [hJ_congr] using hJ_c,
              by simpa only [hJ_eq_k] using hJ_fc⟩
    have hterm : ∀ r : ℕ,
        let T : K → E → ℂ := fun k p ↦
          (-1 : ℂ) ^ r * (Complex.Gamma (lam 0 p + r + 1))⁻¹ *
            mellinReg m N (lam ∘ Fin.succ)
              (fun q y ↦ iteratedDeriv r (fun t ↦ Φ k q (Fin.cons t y)) 1) p
        (∀ k : K, DifferentiableOn ℂ (T k) (mellinDomain N lam)) ∧
        ContinuousOn (fun kp : K × E ↦ T kp.1 kp.2) (Set.univ ×ˢ mellinDomain N lam) ∧
        ContinuousOn (fun kp : K × E ↦ fderiv ℂ (T kp.1) kp.2) (Set.univ ×ˢ mellinDomain N lam) := fun r ↦ by
      obtain ⟨hc_d, hc_fc⟩ := one_div_Gamma_comp_holo (hlam 0) (hlam' 0) ((-1 : ℂ) ^ r) ((r : ℂ) + 1)
      simpa only [← add_assoc] using
        mul_holomorphic_and_cont hdom_open hc_d.differentiableOn hc_fc.continuousOn
          (hbdry r).1 (hbdry r).2.1 (hbdry r).2.2
    have hsum :
        let S : K → E → ℂ := fun k p ↦
          ∑ r ∈ Finset.range N,
            (-1 : ℂ) ^ r * (Complex.Gamma (lam 0 p + r + 1))⁻¹ *
              mellinReg m N (lam ∘ Fin.succ)
                (fun q y ↦ iteratedDeriv r (fun t ↦ Φ k q (Fin.cons t y)) 1) p
        (∀ k : K, DifferentiableOn ℂ (S k) (mellinDomain N lam)) ∧
        ContinuousOn (fun kp : K × E ↦ S kp.1 kp.2) (Set.univ ×ˢ mellinDomain N lam) ∧
        ContinuousOn (fun kp : K × E ↦ fderiv ℂ (S kp.1) kp.2) (Set.univ ×ˢ mellinDomain N lam) := by
      refine ⟨fun k ↦ DifferentiableOn.fun_sum fun r _ ↦ (hterm r).1 k,
              continuousOn_finset_sum' (Finset.range N) fun r _ ↦ (hterm r).2.1, ?_⟩
      have hEq : Set.EqOn
          (fun kp : K × E ↦ fderiv ℂ (fun p ↦ ∑ r ∈ Finset.range N,
            (-1 : ℂ) ^ r * (Complex.Gamma (lam 0 p + r + 1))⁻¹ *
              mellinReg m N (lam ∘ Fin.succ)
                (fun q y ↦ iteratedDeriv r (fun t ↦ Φ kp.1 q (Fin.cons t y)) 1) p) kp.2)
          (fun kp : K × E ↦ ∑ r ∈ Finset.range N, fderiv ℂ (fun p ↦
            (-1 : ℂ) ^ r * (Complex.Gamma (lam 0 p + r + 1))⁻¹ *
              mellinReg m N (lam ∘ Fin.succ)
                (fun q y ↦ iteratedDeriv r (fun t ↦ Φ kp.1 q (Fin.cons t y)) 1) p) kp.2)
          (Set.univ ×ˢ mellinDomain N lam) := by
        rintro ⟨k, p⟩ ⟨_, hp⟩
        exact (HasFDerivAt.fun_sum fun r _ ↦
          (((hterm r).1 k).differentiableAt (hdom_open.mem_nhds hp)).hasFDerivAt).fderiv
      exact ContinuousOn.congr (continuousOn_finset_sum' (Finset.range N) fun r _ ↦ (hterm r).2.2) hEq
    have htail :
        let R : K → E → ℂ := fun k p ↦ (-1 : ℂ) ^ N * (Complex.Gamma (lam 0 p + N))⁻¹ * J k p
        (∀ k : K, DifferentiableOn ℂ (R k) (mellinDomain N lam)) ∧
        ContinuousOn (fun kp : K × E ↦ R kp.1 kp.2) (Set.univ ×ˢ mellinDomain N lam) ∧
        ContinuousOn (fun kp : K × E ↦ fderiv ℂ (R kp.1) kp.2) (Set.univ ×ˢ mellinDomain N lam) := by
      obtain ⟨hc_d, hc_fc⟩ := one_div_Gamma_comp_holo (hlam 0) (hlam' 0) ((-1 : ℂ) ^ N) (N : ℂ)
      exact mul_holomorphic_and_cont hdom_open hc_d.differentiableOn hc_fc.continuousOn
        hJ.1 hJ.2.1 hJ.2.2
    refine ⟨fun k ↦ (hsum.1 k).add (htail.1 k), hsum.2.1.add htail.2.1, ?_⟩
    have hEq : Set.EqOn
        (fun kp : K × E ↦ fderiv ℂ (fun p ↦ mellinReg (m + 1) N lam (Φ kp.1) p) kp.2)
        (fun kp : K × E ↦
          fderiv ℂ (fun p ↦ ∑ r ∈ Finset.range N,
            (-1 : ℂ) ^ r * (Complex.Gamma (lam 0 p + r + 1))⁻¹ *
              mellinReg m N (lam ∘ Fin.succ)
                (fun q y ↦ iteratedDeriv r (fun t ↦ Φ kp.1 q (Fin.cons t y)) 1) p) kp.2 +
          fderiv ℂ (fun p ↦ (-1 : ℂ) ^ N * (Complex.Gamma (lam 0 p + N))⁻¹ * J kp.1 p) kp.2)
        (Set.univ ×ˢ mellinDomain N lam) := by
      rintro ⟨k, p⟩ ⟨_, hp⟩
      have hd1 := (hsum.1 k).differentiableAt (hdom_open.mem_nhds hp)
      have hd2 := (htail.1 k).differentiableAt (hdom_open.mem_nhds hp)
      exact (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
    exact ContinuousOn.congr (hsum.2.2.add htail.2.2) hEq

/-! ### Part 3: Agreement with the Mellin integral on `Re(lam_i) > 0` -/

/-- Open box `(-δ, 1 + δ)^m ⊆ ℝ^m` containing `[0, 1]^m`. -/
def mellinBox (m : ℕ) (δ : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ : Fin m ↦ Ioo (-δ) (1 + δ)

lemma isOpen_mellinBox (m : ℕ) (δ : ℝ) : IsOpen (mellinBox m δ) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

lemma Icc_pi_subset_mellinBox (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1) ⊆ mellinBox m δ :=
  fun _ hu i _ ↦ ⟨by linarith [(hu i trivial).1], by linarith [(hu i trivial).2]⟩

lemma Ioo_pi_subset_mellinBox (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1) ⊆ mellinBox m δ :=
  (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self).trans (Icc_pi_subset_mellinBox m hδ)

private lemma continuousOn_finset_prod' {α β ι : Type*} [TopologicalSpace α]
    [CommSemiring β] [TopologicalSpace β] [ContinuousMul β]
    (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 : ContinuousOn (f a) t := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ ↦ by simp [Finset.prod_insert ha]

private lemma integrable_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma contDiffOn_cons_slice {m : ℕ} {δ : ℝ} {φ : (Fin (m + 1) → ℝ) → ℂ}
    (hφ : ContDiffOn ℝ ⊤ φ (mellinBox (m + 1) δ)) {y : Fin m → ℝ} (hy : y ∈ mellinBox m δ) :
    ContDiffOn ℝ ⊤ (fun t : ℝ ↦ φ (Fin.cons (α := fun _ ↦ ℝ) t y)) (Ioo (-δ) (1 + δ)) := by
  have hL : ContDiff ℝ ⊤ (fun t : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t y) := by
    rw [contDiff_pi]
    intro i
    cases i using Fin.cases with
    | zero => exact contDiff_id
    | succ j => exact contDiff_const
  refine hφ.comp hL.contDiffOn fun t ht i _ ↦ ?_
  cases i using Fin.cases with
  | zero => exact ht
  | succ j => exact hy j trivial

private lemma contDiffOn_iteratedDeriv_zero {m : ℕ} {δ : ℝ} :
    ∀ (k : ℕ) {φ : (Fin (m + 1) → ℝ) → ℂ},
      ContDiffOn ℝ ⊤ φ (mellinBox (m + 1) δ) →
      ContDiffOn ℝ ⊤
        (fun u : Fin (m + 1) → ℝ ↦
          iteratedDeriv k (fun t : ℝ ↦ φ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.tail u))) (u 0))
        (mellinBox (m + 1) δ)
  | 0, φ, hφ => by
    refine hφ.congr fun u _ ↦ ?_
    simp [iteratedDeriv_zero, Fin.cons_self_tail]
  | k + 1, φ, hφ => by
    have hstep : ContDiffOn ℝ ⊤
        (fun u : Fin (m + 1) → ℝ ↦
          deriv (fun t : ℝ ↦ φ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.tail u))) (u 0))
        (mellinBox (m + 1) δ) := by
      have hfd : ContDiffOn ℝ ⊤ (fun u : Fin (m + 1) → ℝ ↦ fderiv ℝ φ u (Pi.single 0 1))
          (mellinBox (m + 1) δ) := by
        have h1 : ContDiffOn ℝ ⊤ (fderiv ℝ φ) (mellinBox (m + 1) δ) := by
          simpa using hφ.fderiv_of_isOpen (m := ⊤) (isOpen_mellinBox (m + 1) δ) le_top
        exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single (0 : Fin (m + 1)) (1 : ℝ))).contDiff.comp_contDiffOn h1
      refine hfd.congr fun u hu ↦ ?_
      have hL : HasDerivAt (fun t : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t (Fin.tail u))
          (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) (u 0) := by
        rw [hasDerivAt_pi]
        intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Pi.single_eq_same]
          exact hasDerivAt_id (u 0)
        | succ j =>
          simp only [Fin.cons_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
          exact hasDerivAt_const (u 0) (Fin.tail u j)
      have hφ_d : DifferentiableAt ℝ φ u :=
        (hφ.differentiableOn (by simp)).differentiableAt ((isOpen_mellinBox (m + 1) δ).mem_nhds hu)
      have hcomp : HasDerivAt (fun t : ℝ ↦ φ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.tail u)))
          (fderiv ℝ φ u (Pi.single 0 1)) (u 0) := by
        have h1 : HasFDerivAt φ (fderiv ℝ φ u) (Fin.cons (α := fun _ ↦ ℝ) (u 0) (Fin.tail u)) := by
          rw [Fin.cons_self_tail]; exact hφ_d.hasFDerivAt
        exact h1.comp_hasDerivAt (u 0) hL
      exact hcomp.deriv
    have ih := contDiffOn_iteratedDeriv_zero k hstep
    refine ih.congr fun u _ ↦ ?_
    rw [iteratedDeriv_succ']
    rfl

private lemma contDiffOn_iteratedDeriv_fix_x {m : ℕ} {δ : ℝ} (k : ℕ)
    {φ : (Fin (m + 1) → ℝ) → ℂ} (hφ : ContDiffOn ℝ ⊤ φ (mellinBox (m + 1) δ))
    {x : ℝ} (hx : x ∈ Ioo (-δ) (1 + δ)) :
    ContDiffOn ℝ ⊤
      (fun y : Fin m → ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ φ (Fin.cons (α := fun _ ↦ ℝ) t y)) x)
      (mellinBox m δ) := by
  have h1 := contDiffOn_iteratedDeriv_zero k hφ
  have hL : ContDiff ℝ ⊤ (fun y : Fin m → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) x y) := by
    rw [contDiff_pi]
    intro i
    cases i using Fin.cases with
    | zero => exact contDiff_const
    | succ j => simpa using contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j
  have hcomp : ContDiffOn ℝ ⊤
      (fun y : Fin m → ℝ ↦
        iteratedDeriv k
          (fun t : ℝ ↦ φ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.tail (Fin.cons (α := fun _ ↦ ℝ) x y))))
          (Fin.cons (α := fun _ ↦ ℝ) x y 0))
      (mellinBox m δ) := by
    refine h1.comp hL.contDiffOn fun y hy i _ ↦ ?_
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact hy j trivial
  refine hcomp.congr fun y _ ↦ ?_
  simp [Fin.tail_cons]

private lemma integrableOn_mellin_prod_Ioo :
    ∀ {m : ℕ} {s : Fin m → ℂ}, (∀ i, 0 < (s i).re) →
    IntegrableOn (fun u : Fin m → ℝ ↦ ∏ i : Fin m, (u i : ℂ) ^ (s i - 1))
      (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) volume
  | 0, s, _ => by
    have hbox : (Set.univ.pi fun _ : Fin 0 ↦ Ioo (0 : ℝ) 1) = Set.univ := by ext u; simp
    rw [IntegrableOn, hbox, Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
      constructor
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ < ⊤
      simp
    exact integrable_const (1 : ℂ)
  | m + 1, s, hs => by
    have h0 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s 0 - 1)) (Ioo (0 : ℝ) 1) volume := by
      have hnorm : IntegrableOn (fun x : ℝ ↦ x ^ ((s 0).re - 1)) (Ioo (0 : ℝ) 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hs 0] : -1 < (s 0).re - 1)).1.mono_set
          Ioo_subset_Ioc_self
      refine hnorm.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ isOpen_Ioo.measurableSet
        exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx ↦
          Or.inl (by exact_mod_cast hx.1)
      · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]; simp
    have htail : IntegrableOn (fun y : Fin m → ℝ ↦ ∏ j : Fin m, (y j : ℂ) ^ (s j.succ - 1))
        (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) volume :=
      integrableOn_mellin_prod_Ioo fun j ↦ hs j.succ
    have hprod : IntegrableOn
        (fun xy : ℝ × (Fin m → ℝ) ↦
          (xy.1 : ℂ) ^ (s 0 - 1) * ∏ j : Fin m, (xy.2 j : ℂ) ^ (s j.succ - 1))
        (Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) volume := by
      have h1 := MeasureTheory.Integrable.mul_prod h0 htail
      rw [Measure.prod_restrict] at h1
      exact h1
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) ⁻¹'
          (Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) =
        Set.univ.pi fun _ : Fin (m + 1) ↦ Ioo (0 : ℝ) 1 := by
      ext u
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨h0u, htu⟩ i
        cases i using Fin.cases with
        | zero => exact h0u
        | succ j => exact htu j
      · intro hu; exact ⟨hu 0, fun j ↦ hu j.succ⟩
    have hcomp := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).measurableEmbedding
      (s := Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1)).mpr hprod
    rw [hpre] at hcomp
    refine hcomp.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
    rfl

/-- Agreement of `mellinReg m N` with the `m`-dimensional Gamma-regularized Mellin integral
whenever `Re(lam i p) > 0` for all `i`. -/
theorem mellinReg_eq_integral {E : Type*} (m N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (lam : Fin m → E → ℂ) (Φ : E → (Fin m → ℝ) → ℂ) (p : E)
    (hp : ∀ i : Fin m, 0 < (lam i p).re)
    (hΦ : ContDiffOn ℝ ⊤ (Φ p) (mellinBox m δ)) :
    mellinReg m N lam Φ p =
      (∏ i : Fin m, (Complex.Gamma (lam i p))⁻¹) *
        ∫ u in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
          (∏ i : Fin m, (u i : ℂ) ^ (lam i p - 1)) * Φ p u := by
  induction m with
  | zero =>
    simp only [mellinReg, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have hbox : (Set.univ.pi fun _ : Fin 0 ↦ Ioo (0 : ℝ) 1) = Set.univ := by
      ext u; simp
    rw [hbox, Measure.restrict_univ, integral_unique]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1
      simp
    rw [hvol, one_smul]
    congr 1
  | succ m ih =>
    have hlam_succ : ∀ j : Fin m, 0 < ((lam ∘ Fin.succ) j p).re := fun j ↦ hp j.succ
    have hIoo_sub : Ioo (0 : ℝ) 1 ⊆ Ioo (-δ) (1 + δ) := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1_mem : (1 : ℝ) ∈ Ioo (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
    have hbdry_eq : ∀ k : ℕ,
        mellinReg m N (lam ∘ Fin.succ)
          (fun q y ↦ iteratedDeriv k (fun t ↦ Φ q (Fin.cons t y)) 1) p =
        (∏ j : Fin m, (Complex.Gamma (lam j.succ p))⁻¹) *
          ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
            (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
              iteratedDeriv k (fun t ↦ Φ p (Fin.cons t y)) 1 := fun k ↦
      ih (lam ∘ Fin.succ) _ hlam_succ (contDiffOn_iteratedDeriv_fix_x k hΦ h1_mem)
    have htail_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
        mellinReg m N (lam ∘ Fin.succ)
          (fun q y ↦ iteratedDeriv N (fun t ↦ Φ q (Fin.cons t y)) x) p =
        (∏ j : Fin m, (Complex.Gamma (lam j.succ p))⁻¹) *
          ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
            (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
              iteratedDeriv N (fun t ↦ Φ p (Fin.cons t y)) x := fun x hx ↦
      ih (lam ∘ Fin.succ) _ hlam_succ (contDiffOn_iteratedDeriv_fix_x N hΦ (hIoo_sub hx))
    -- Compactness bound on `iteratedDeriv k` over `[0,1]^(m+1)` for integrability & Fubini
    have hderiv_bdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1),
          ‖iteratedDeriv k (fun t ↦ Φ p (Fin.cons t y)) x‖ ≤ M := fun k ↦ by
      have hc : ContinuousOn
          (fun u : Fin (m + 1) → ℝ ↦
            ‖iteratedDeriv k (fun t ↦ Φ p (Fin.cons (α := fun _ ↦ ℝ) t (Fin.tail u))) (u 0)‖)
          (Set.univ.pi fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1) :=
        ((contDiffOn_iteratedDeriv_zero k hΦ).continuousOn.mono
          (Icc_pi_subset_mellinBox (m + 1) hδ)).norm
      have hK : IsCompact (Set.univ.pi fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
      refine ⟨max M 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
      have hu : Fin.cons (α := fun _ ↦ ℝ) x y ∈ Set.univ.pi (fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1) :=
        fun i _ ↦ Fin.cases hx (fun j ↦ hy j trivial) i
      have hle := hM (Fin.cons (α := fun _ ↦ ℝ) x y) hu
      simp only [Fin.tail_cons, Fin.cons_zero, Real.norm_eq_abs, abs_norm] at hle
      exact hle.trans (le_max_left _ _)
    have hmeas_box_m : MeasurableSet (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ isOpen_Ioo.measurableSet
    have hmeas_box_m1 : MeasurableSet (Set.univ.pi fun _ : Fin (m + 1) ↦ Ioo (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ isOpen_Ioo.measurableSet
    have hint_y_pow : IntegrableOn (fun y : Fin m → ℝ ↦ ∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1))
        (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) volume :=
      integrableOn_mellin_prod_Ioo hlam_succ
    have hint_bdry : ∀ k : ℕ, IntegrableOn
        (fun y : Fin m → ℝ ↦
          (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
            iteratedDeriv k (fun t ↦ Φ p (Fin.cons t y)) 1)
        (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) volume := fun k ↦ by
      obtain ⟨M, _, hM⟩ := hderiv_bdd k
      refine (hint_y_pow.norm.mul_const M).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ hmeas_box_m
        refine ContinuousOn.mul ?_ ?_
        · refine continuousOn_finset_prod' Finset.univ fun j _ ↦ ?_
          exact ContinuousOn.cpow_const
            (Complex.continuous_ofReal.comp (continuous_apply j)).continuousOn
            fun y hy ↦ Or.inl (by exact_mod_cast (hy j trivial).1)
        · exact (contDiffOn_iteratedDeriv_fix_x k hΦ h1_mem).continuousOn.mono
            (Ioo_pi_subset_mellinBox m hδ)
      · filter_upwards [ae_restrict_mem hmeas_box_m] with y hy
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (hM 1 (right_mem_Icc.mpr zero_le_one) y fun j _ ↦ Ioo_subset_Icc_self (hy j trivial))
          (norm_nonneg _)
    -- Fubini for the remainder double integral
    have hint_rem_prod : Integrable
        (fun xy : ℝ × (Fin m → ℝ) ↦
          (xy.1 : ℂ) ^ (lam 0 p + N - 1) *
            ((∏ j : Fin m, (xy.2 j : ℂ) ^ (lam j.succ p - 1)) *
              iteratedDeriv N (fun t ↦ Φ p (Fin.cons t xy.2)) xy.1))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1))) := by
      obtain ⟨M, _, hM⟩ := hderiv_bdd N
      have hx_int : IntegrableOn (fun x : ℝ ↦ ‖(x : ℂ) ^ (lam 0 p + N - 1)‖) (Ioo (0 : ℝ) 1) volume := by
        have h1 : IntegrableOn (fun x : ℝ ↦ x ^ ((lam 0 p).re + N - 1)) (Ioo (0 : ℝ) 1) volume :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by linarith [hp 0, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] :
              -1 < (lam 0 p).re + N - 1)).1.mono_set Ioo_subset_Ioc_self
        refine h1.congr_fun (fun x hx ↦ ?_) isOpen_Ioo.measurableSet
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
        simp
      have hdom : Integrable
          (fun xy : ℝ × (Fin m → ℝ) ↦
            ‖(xy.1 : ℂ) ^ (lam 0 p + N - 1)‖ *
              (‖∏ j : Fin m, (xy.2 j : ℂ) ^ (lam j.succ p - 1)‖ * M))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod
            (volume.restrict (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1))) :=
        hx_int.mul_prod (hint_y_pow.norm.mul_const M)
      refine hdom.mono' ?_ ?_
      · have hprod_meas : MeasurableSet
            (Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) :=
          isOpen_Ioo.measurableSet.prod hmeas_box_m
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_ hprod_meas
        refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
        · exact ContinuousOn.cpow_const
            (Complex.continuous_ofReal.comp continuous_fst).continuousOn
            fun xy hxy ↦ Or.inl (by exact_mod_cast hxy.1.1)
        · refine continuousOn_finset_prod' Finset.univ fun j _ ↦ ?_
          exact ContinuousOn.cpow_const
            (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)).continuousOn
            fun xy hxy ↦ Or.inl (by exact_mod_cast (hxy.2 j trivial).1)
        · have hc0 := (contDiffOn_iteratedDeriv_zero N hΦ).continuousOn
          let Pset : Set (ℝ × (Fin m → ℝ)) := Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1
          have hcomp := hc0.comp continuous_fin_cons.continuousOn
            (fun (xy : ℝ × (Fin m → ℝ)) (hxy : xy ∈ Pset) i _ ↦ by
              cases i using Fin.cases with
              | zero => exact hIoo_sub hxy.1
              | succ j => exact Ioo_pi_subset_mellinBox m hδ hxy.2 j trivial)
          refine hcomp.congr fun xy _ ↦ ?_
          simp [Fin.tail_cons]
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod hmeas_box_m)] with xy hxy
        rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (hM xy.1 (Ioo_subset_Icc_self hxy.1) xy.2 fun j _ ↦ Ioo_subset_Icc_self (hxy.2 j trivial))
          (norm_nonneg _)
    -- Rewrite `mellinReg (m + 1)` using `hbdry_eq`, `htail_eq`, and Fubini
    have hstep1 : mellinReg (m + 1) N lam Φ p =
        (∏ j : Fin m, (Complex.Gamma (lam j.succ p))⁻¹) *
          ((∑ k ∈ Finset.range N,
            (-1 : ℂ) ^ k * (Complex.Gamma (lam 0 p + k + 1))⁻¹ *
              ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
                (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                  iteratedDeriv k (fun t ↦ Φ p (Fin.cons t y)) 1) +
          (-1 : ℂ) ^ N * (Complex.Gamma (lam 0 p + N))⁻¹ *
            ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
              (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
                  iteratedDeriv N (fun t ↦ Φ p (Fin.cons t y)) x) := by
      simp only [mellinReg]
      have h1 : (∑ k ∈ Finset.range N,
          (-1 : ℂ) ^ k * (Complex.Gamma (lam 0 p + k + 1))⁻¹ *
            mellinReg m N (lam ∘ Fin.succ)
              (fun q y ↦ iteratedDeriv k (fun t ↦ Φ q (Fin.cons t y)) 1) p) =
          (∏ j : Fin m, (Complex.Gamma (lam j.succ p))⁻¹) *
            ∑ k ∈ Finset.range N,
              (-1 : ℂ) ^ k * (Complex.Gamma (lam 0 p + k + 1))⁻¹ *
                ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
                  (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                    iteratedDeriv k (fun t ↦ Φ p (Fin.cons t y)) 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hbdry_eq k]; ring
      have h2 : ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
            mellinReg m N (lam ∘ Fin.succ)
              (fun q y ↦ iteratedDeriv N (fun t ↦ Φ q (Fin.cons t y)) x) p =
          (∏ j : Fin m, (Complex.Gamma (lam j.succ p))⁻¹) *
            ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
              (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
                  iteratedDeriv N (fun t ↦ Φ p (Fin.cons t y)) x := by
        have hcongr : ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
              mellinReg m N (lam ∘ Fin.succ)
                (fun q y ↦ iteratedDeriv N (fun t ↦ Φ q (Fin.cons t y)) x) p =
            (∏ j : Fin m, (Complex.Gamma (lam j.succ p))⁻¹) *
              ∫ x in Ioo (0 : ℝ) 1, ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
                (x : ℂ) ^ (lam 0 p + N - 1) *
                  ((∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                    iteratedDeriv N (fun t ↦ Φ p (Fin.cons t y)) x) := by
          rw [← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x hx ↦ ?_
          rw [htail_eq x hx, ← mul_assoc, mul_comm ((x : ℂ) ^ _), mul_assoc]
          congr 1
          rw [← MeasureTheory.integral_const_mul]
        rw [hcongr, MeasureTheory.integral_integral_swap hint_rem_prod]
        congr 1
        refine setIntegral_congr_fun hmeas_box_m fun y _ ↦ ?_
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ ↦ ?_
        ring
      rw [h1, h2]; ring
    -- Combine the sum and remainder inside `∫ y`, apply `oneDim_mellin_ibp` pointwise in `y`
    have hint_rem_y : IntegrableOn
        (fun y : Fin m → ℝ ↦
          (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
            ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
              iteratedDeriv N (fun t ↦ Φ p (Fin.cons t y)) x)
        (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) volume := by
      have hswap := hint_rem_prod.swap.integral_prod_left
      refine hswap.congr (ae_of_all _ fun y ↦ ?_)
      simp only [Function.comp_apply, Prod.swap_prod_mk]
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ ↦ ?_
      ring
    have hstep2 :
        (∑ k ∈ Finset.range N,
          (-1 : ℂ) ^ k * (Complex.Gamma (lam 0 p + k + 1))⁻¹ *
            ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
              (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                iteratedDeriv k (fun t ↦ Φ p (Fin.cons t y)) 1) +
        (-1 : ℂ) ^ N * (Complex.Gamma (lam 0 p + N))⁻¹ *
          ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
            (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
              ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p + N - 1) *
                iteratedDeriv N (fun t ↦ Φ p (Fin.cons t y)) x =
        (Complex.Gamma (lam 0 p))⁻¹ *
          ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
            ∫ x in Ioo (0 : ℝ) 1,
              (x : ℂ) ^ (lam 0 p - 1) * (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                Φ p (Fin.cons x y) := by
      have hsum_int :
          (∑ k ∈ Finset.range N,
            (-1 : ℂ) ^ k * (Complex.Gamma (lam 0 p + k + 1))⁻¹ *
              ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
                (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                  iteratedDeriv k (fun t ↦ Φ p (Fin.cons t y)) 1) =
          ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
            ∑ k ∈ Finset.range N,
              (-1 : ℂ) ^ k * (Complex.Gamma (lam 0 p + k + 1))⁻¹ *
                ((∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                  iteratedDeriv k (fun t ↦ Φ p (Fin.cons t y)) 1) := by
        rw [integral_finset_sum']
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [MeasureTheory.integral_const_mul]
        · intro k _; exact (hint_bdry k).const_mul _
      rw [hsum_int, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add,
        ← MeasureTheory.integral_const_mul]
      · refine setIntegral_congr_fun hmeas_box_m fun y hy ↦ ?_
        have h1d := oneDim_mellin_ibp N (hp 0) isOpen_Ioo
          (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (contDiffOn_cons_slice hΦ (Ioo_pi_subset_mellinBox m hδ hy))
        have hrhs : (Complex.Gamma (lam 0 p))⁻¹ *
            ∫ x in Ioo (0 : ℝ) 1,
              (x : ℂ) ^ (lam 0 p - 1) * (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
                Φ p (Fin.cons x y) =
            (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
              ((Complex.Gamma (lam 0 p))⁻¹ *
                ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (lam 0 p - 1) * Φ p (Fin.cons x y)) := by
          rw [← mul_assoc, mul_comm (∏ j : Fin m, _), mul_assoc]
          congr 1
          rw [← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ ↦ ?_
          ring
        rw [hrhs, h1d, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ by ring
        · ring
      · exact integrable_finset_sum' _ fun k _ ↦ (hint_bdry k).const_mul _
      · exact hint_rem_y.const_mul _
    -- Finally combine `∫ y ∫ x` into `∫ u in (0,1)^(m+1)` via `measurePreserving_piFinSuccAbove`
    have hfub : ∫ y in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
          ∫ x in Ioo (0 : ℝ) 1,
            (x : ℂ) ^ (lam 0 p - 1) * (∏ j : Fin m, (y j : ℂ) ^ (lam j.succ p - 1)) *
              Φ p (Fin.cons x y) =
        ∫ u in Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioo (0 : ℝ) 1),
          (∏ i : Fin (m + 1), (u i : ℂ) ^ (lam i p - 1)) * Φ p u := by
      have hint_u : IntegrableOn
          (fun u : Fin (m + 1) → ℝ ↦ (∏ i : Fin (m + 1), (u i : ℂ) ^ (lam i p - 1)) * Φ p u)
          (Set.univ.pi fun _ : Fin (m + 1) ↦ Ioo (0 : ℝ) 1) volume := by
        obtain ⟨M, _, hM⟩ := hderiv_bdd 0
        refine ((integrableOn_mellin_prod_Ioo hp).norm.mul_const M).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ hmeas_box_m1
          refine ContinuousOn.mul ?_ (hΦ.continuousOn.mono (Ioo_pi_subset_mellinBox (m + 1) hδ))
          refine continuousOn_finset_prod' Finset.univ fun i _ ↦ ?_
          exact ContinuousOn.cpow_const
            (Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn
            fun u hu ↦ Or.inl (by exact_mod_cast (hu i trivial).1)
        · filter_upwards [ae_restrict_mem hmeas_box_m1] with u hu
          rw [norm_mul]
          have hle := hM (u 0) (Ioo_subset_Icc_self (hu 0 trivial)) (Fin.tail u)
            (fun j _ ↦ Ioo_subset_Icc_self (hu j.succ trivial))
          simp only [iteratedDeriv_zero, Fin.cons_self_tail] at hle
          exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))
      have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) ⁻¹'
            (Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) =
          Set.univ.pi fun _ : Fin (m + 1) ↦ Ioo (0 : ℝ) 1 := by
        ext u
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
          MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · rintro ⟨h0, htail⟩ i
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact htail j
        · intro hu; exact ⟨hu 0, fun j ↦ hu j.succ⟩
      have hset := hmp.setIntegral_preimage_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).measurableEmbedding
        (fun xy : ℝ × (Fin m → ℝ) ↦
          (xy.1 : ℂ) ^ (lam 0 p - 1) * (∏ j : Fin m, (xy.2 j : ℂ) ^ (lam j.succ p - 1)) *
            Φ p (Fin.cons xy.1 xy.2))
        (Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1)
      rw [hpre] at hset
      have hL : ∫ u in Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioo (0 : ℝ) 1),
            (∏ i : Fin (m + 1), (u i : ℂ) ^ (lam i p - 1)) * Φ p u =
          ∫ xy in Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
            (xy.1 : ℂ) ^ (lam 0 p - 1) * (∏ j : Fin m, (xy.2 j : ℂ) ^ (lam j.succ p - 1)) *
              Φ p (Fin.cons xy.1 xy.2) := by
        rw [← hset]
        refine setIntegral_congr_fun hmeas_box_m1 fun u _ ↦ ?_
        have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 u).1 = u 0 := rfl
        have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 u).2 = Fin.tail u := rfl
        rw [h1, h2, Fin.cons_self_tail, Fin.prod_univ_succ]
        rfl
      rw [hL]
      change _ = ∫ xy, _ ∂((volume.prod volume).restrict _)
      rw [← Measure.prod_restrict]
      have hint_xy : Integrable
          (fun xy : ℝ × (Fin m → ℝ) ↦
            (xy.1 : ℂ) ^ (lam 0 p - 1) * (∏ j : Fin m, (xy.2 j : ℂ) ^ (lam j.succ p - 1)) *
              Φ p (Fin.cons xy.1 xy.2))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod
            (volume.restrict (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        refine (hmp.integrableOn_comp_preimage
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).measurableEmbedding
          (s := Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1)).mp ?_
        rw [hpre]
        refine hint_u.congr_fun (fun u _ ↦ ?_) hmeas_box_m1
        have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 u).1 = u 0 := rfl
        have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 u).2 = Fin.tail u := rfl
        simp only [Function.comp_apply, h1, h2, Fin.cons_self_tail, Fin.prod_univ_succ]
        rfl
      rw [MeasureTheory.integral_prod_symm
        (fun xy : ℝ × (Fin m → ℝ) ↦
          (xy.1 : ℂ) ^ (lam 0 p - 1) * (∏ j : Fin m, (xy.2 j : ℂ) ^ (lam j.succ p - 1)) *
            Φ p (Fin.cons xy.1 xy.2))
        hint_xy]
    rw [hstep1, hstep2, hfub, Fin.prod_univ_succ]
    ring

/-! ### Part 4: Global entire Mellin continuation -/

/-- Order choice `N(p)` ensuring `p ∈ mellinDomain (chooseMellinOrder m lam p) lam`. -/
noncomputable def chooseMellinOrder {E : Type*} (m : ℕ) (lam : Fin m → E → ℂ) (p : E) : ℕ :=
  (∑ i : Fin m, Nat.ceil (max (0 : ℝ) (-(lam i p).re))) + 1

lemma mem_mellinDomain_chooseMellinOrder {E : Type*} (m : ℕ) (lam : Fin m → E → ℂ) (p : E) :
    p ∈ mellinDomain (chooseMellinOrder m lam p) lam := by
  intro i
  have h1 : -(lam i p).re ≤ (Nat.ceil (max (0 : ℝ) (-(lam i p).re)) : ℝ) :=
    (le_max_right 0 _).trans (Nat.le_ceil _)
  have h2 : (Nat.ceil (max (0 : ℝ) (-(lam i p).re)) : ℝ) ≤
      ((∑ j : Fin m, Nat.ceil (max (0 : ℝ) (-(lam j p).re))) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := fun j ↦ Nat.ceil (max (0 : ℝ) (-(lam j p).re)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have h3 : ((chooseMellinOrder m lam p : ℕ) : ℝ) =
      ((∑ j : Fin m, Nat.ceil (max (0 : ℝ) (-(lam j p).re))) : ℝ) + 1 := by
    simp [chooseMellinOrder]
  linarith

/-- Global entire Mellin regularization obtained by patching `mellinReg m N` across all `N`. -/
noncomputable def entireMellin {E : Type*} (m : ℕ) (lam : Fin m → E → ℂ)
    (Φ : E → (Fin m → ℝ) → ℂ) (p : E) : ℂ :=
  mellinReg m (chooseMellinOrder m lam p) lam Φ p

/-- For complex-affine exponents `lam` with a nonempty positive cone, `mellinReg m N` and
`mellinReg m M` agree on `mellinDomain N lam` whenever `N ≤ M`. -/
theorem mellinReg_eq_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) {N M : ℕ} (hNM : N ≤ M) {δ : ℝ} (hδ : 0 < δ)
    (lam : Fin m → E → ℂ)
    (hlam_aff : ∀ i, ∃ (L : E →L[ℂ] ℂ) (c : ℂ), lam i = fun p ↦ L p + c)
    (hpos : ∃ p₀ : E, ∀ i : Fin m, 0 < (lam i p₀).re)
    (Φ : E → (Fin m → ℝ) → ℂ)
    (hΦ_good : MellinGood Unit E m (fun _ ↦ Φ))
    (hΦ_smooth : ∀ p : E, ContDiffOn ℝ ⊤ (Φ p) (mellinBox m δ))
    {p : E} (hp : p ∈ mellinDomain N lam) :
    mellinReg m N lam Φ p = mellinReg m M lam Φ p := by
  have hlam_diff : ∀ i, Differentiable ℂ (lam i) := fun i ↦ by
    obtain ⟨L, c, h⟩ := hlam_aff i
    rw [h]; exact L.differentiable.add (differentiable_const c)
  have hlam_fderiv : ∀ i, Continuous (fderiv ℂ (lam i)) := fun i ↦ by
    obtain ⟨L, c, h⟩ := hlam_aff i
    have hEq : fderiv ℂ (lam i) = fun _ ↦ L := by
      ext q v
      rw [h]
      have hd : HasFDerivAt (fun x ↦ L x + c) L q := by
        simpa only [add_zero] using L.hasFDerivAt.fun_add (hasFDerivAt_const c q)
      rw [hd.fderiv]
    rw [hEq]; exact continuous_const
  obtain ⟨p₀, hp₀⟩ := hpos
  let γ : ℂ → E := fun z ↦ p₀ + z • (p - p₀)
  have hγ_diff : Differentiable ℂ γ :=
    (differentiable_const p₀).add (differentiable_id.smul_const (p - p₀))
  let U : Set ℂ := γ ⁻¹' mellinDomain N lam
  have hU_open : IsOpen U :=
    (isOpen_mellinDomain N fun i ↦ (hlam_diff i).continuous).preimage hγ_diff.continuous
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
    obtain ⟨L, c, hL⟩ := hlam_aff i
    have hlin : ∀ z : ℂ, lam i (γ z) = (L p₀ + c) + z * L (p - p₀) := fun z ↦ by
      simp only [hL, γ, map_add, map_smul, smul_eq_mul]; ring
    have h1 : -(N : ℝ) < ((L p₀ + c) + z₁ * L (p - p₀)).re := by simpa [hlin z₁] using hz₁ i
    have h2 : -(N : ℝ) < ((L p₀ + c) + z₂ * L (p - p₀)).re := by simpa [hlin z₂] using hz₂ i
    rw [hlin (a • z₁ + b • z₂)]
    have hre : ((L p₀ + c) + (a • z₁ + b • z₂) * L (p - p₀)).re =
        a * ((L p₀ + c) + z₁ * L (p - p₀)).re + b * ((L p₀ + c) + z₂ * L (p - p₀)).re := by
      simp only [Complex.real_smul, add_mul, mul_assoc, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination ((L p₀).re + c.re) * hab.symm
    rw [hre]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have h0_mem : (0 : ℂ) ∈ U := fun i ↦ by
    simp only [γ, zero_smul, add_zero]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith [hp₀ i]
  have h1_mem : (1 : ℂ) ∈ U := fun i ↦ by
    simpa [γ] using hp i
  have hN_sub_M : mellinDomain N lam ⊆ mellinDomain M lam := fun q hq i ↦ by
    have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
    linarith [hq i]
  have hN_diff := (mellinReg_holomorphic_and_cont m N lam hlam_diff hlam_fderiv _ hΦ_good).1 ()
  have hM_diff := (mellinReg_holomorphic_and_cont m M lam hlam_diff hlam_fderiv _ hΦ_good).1 ()
  let g : ℂ → ℂ := fun z ↦ mellinReg m N lam Φ (γ z) - mellinReg m M lam Φ (γ z)
  have hg_diff : DifferentiableOn ℂ g U :=
    (hN_diff.comp hγ_diff.differentiableOn fun z hz ↦ hz).sub
      ((hM_diff.mono hN_sub_M).comp hγ_diff.differentiableOn fun z hz ↦ hz)
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have h0_pos : γ ⁻¹' mellinDomain 0 lam ∈ 𝓝 (0 : ℂ) := by
    refine ((isOpen_mellinDomain 0 fun i ↦ (hlam_diff i).continuous).preimage
      hγ_diff.continuous).mem_nhds ?_
    intro i; simpa [γ] using hp₀ i
  have hg_ev : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [h0_pos] with z hz
    have hpos_z : ∀ i, 0 < (lam i (γ z)).re := fun i ↦ by simpa [mellinDomain] using hz i
    simp only [g, Pi.zero_apply, sub_eq_zero]
    rw [mellinReg_eq_integral m N hδ lam Φ (γ z) hpos_z (hΦ_smooth (γ z)),
        mellinReg_eq_integral m M hδ lam Φ (γ z) hpos_z (hΦ_smooth (γ z))]
  have hzero := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conv.isPreconnected h0_mem hg_ev h1_mem
  have h1 : g 1 = 0 := hzero
  simp only [g, γ, one_smul, add_sub_cancel, sub_eq_zero] at h1
  exact h1

/-- `entireMellin` agrees with `mellinReg m N` on `mellinDomain N lam` for every `N`. -/
theorem entireMellin_eq_mellinReg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (lam : Fin m → E → ℂ)
    (hlam_aff : ∀ i, ∃ (L : E →L[ℂ] ℂ) (c : ℂ), lam i = fun p ↦ L p + c)
    (hpos : ∃ p₀ : E, ∀ i : Fin m, 0 < (lam i p₀).re)
    (Φ : E → (Fin m → ℝ) → ℂ)
    (hΦ_good : MellinGood Unit E m (fun _ ↦ Φ))
    (hΦ_smooth : ∀ p : E, ContDiffOn ℝ ⊤ (Φ p) (mellinBox m δ))
    {p : E} (hp : p ∈ mellinDomain N lam) :
    entireMellin m lam Φ p = mellinReg m N lam Φ p := by
  let M := max N (chooseMellinOrder m lam p)
  have h1 := mellinReg_eq_of_le m (le_max_right N (chooseMellinOrder m lam p)) hδ lam hlam_aff
    hpos Φ hΦ_good hΦ_smooth (mem_mellinDomain_chooseMellinOrder m lam p)
  have h2 := mellinReg_eq_of_le m (le_max_left N (chooseMellinOrder m lam p)) hδ lam hlam_aff
    hpos Φ hΦ_good hΦ_smooth hp
  exact h1.trans h2.symm

/-- `entireMellin` is globally holomorphic (entire) on `E`. -/
theorem differentiable_entireMellin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (lam : Fin m → E → ℂ)
    (hlam_aff : ∀ i, ∃ (L : E →L[ℂ] ℂ) (c : ℂ), lam i = fun p ↦ L p + c)
    (hpos : ∃ p₀ : E, ∀ i : Fin m, 0 < (lam i p₀).re)
    (Φ : E → (Fin m → ℝ) → ℂ)
    (hΦ_good : MellinGood Unit E m (fun _ ↦ Φ))
    (hΦ_smooth : ∀ p : E, ContDiffOn ℝ ⊤ (Φ p) (mellinBox m δ)) :
    Differentiable ℂ (entireMellin m lam Φ) := fun p₀ ↦ by
  have hlam_diff : ∀ i, Differentiable ℂ (lam i) := fun i ↦ by
    obtain ⟨L, c, h⟩ := hlam_aff i
    rw [h]; exact L.differentiable.add (differentiable_const c)
  have hlam_fderiv : ∀ i, Continuous (fderiv ℂ (lam i)) := fun i ↦ by
    obtain ⟨L, c, h⟩ := hlam_aff i
    have hEq : fderiv ℂ (lam i) = fun _ ↦ L := by
      ext q v
      rw [h]
      have hd : HasFDerivAt (fun x ↦ L x + c) L q := by
        simpa only [add_zero] using L.hasFDerivAt.fun_add (hasFDerivAt_const c q)
      rw [hd.fderiv]
    rw [hEq]; exact continuous_const
  let N₀ := chooseMellinOrder m lam p₀
  have hopen : IsOpen (mellinDomain N₀ lam) :=
    isOpen_mellinDomain N₀ fun i ↦ (hlam_diff i).continuous
  have hmem : p₀ ∈ mellinDomain N₀ lam := mem_mellinDomain_chooseMellinOrder m lam p₀
  have hdiff := ((mellinReg_holomorphic_and_cont m N₀ lam hlam_diff hlam_fderiv _ hΦ_good).1 ()).differentiableAt
    (hopen.mem_nhds hmem)
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact entireMellin_eq_mellinReg m N₀ hδ lam hlam_aff hpos Φ hΦ_good hΦ_smooth hp

/-- `entireMellin` agrees with the Gamma-regularized Mellin integral on `Re(lam_i) > 0`. -/
theorem entireMellin_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (lam : Fin m → E → ℂ)
    (hlam_aff : ∀ i, ∃ (L : E →L[ℂ] ℂ) (c : ℂ), lam i = fun p ↦ L p + c)
    (hpos : ∃ p₀ : E, ∀ i : Fin m, 0 < (lam i p₀).re)
    (Φ : E → (Fin m → ℝ) → ℂ)
    (hΦ_good : MellinGood Unit E m (fun _ ↦ Φ))
    (hΦ_smooth : ∀ p : E, ContDiffOn ℝ ⊤ (Φ p) (mellinBox m δ))
    {p : E} (hp : ∀ i : Fin m, 0 < (lam i p).re) :
    entireMellin m lam Φ p =
      (∏ i : Fin m, (Complex.Gamma (lam i p))⁻¹) *
        ∫ u in Set.univ.pi (fun _ : Fin m ↦ Ioo (0 : ℝ) 1),
          (∏ i : Fin m, (u i : ℂ) ^ (lam i p - 1)) * Φ p u := by
  have hp0 : p ∈ mellinDomain 0 lam := fun i ↦ by simpa using hp i
  rw [entireMellin_eq_mellinReg m 0 hδ lam hlam_aff hpos Φ hΦ_good hΦ_smooth hp0]
  exact mellinReg_eq_integral m 0 hδ lam Φ p hp (hΦ_smooth p)

/-! ### Part 5: `MellinGood` constructor for exponential-affine smooth integrands -/

/-- A function `Φ : E → (Fin m → ℝ) → ℂ` is in exponential-polynomial form on `mellinBox m δ`
if `Φ p u = exp(∑ j, a j p * f j u) * ∑ k, C k p * h k u`, with `a j, C k` holomorphic (`C^1`)
and `f j, h k` smooth (`ContDiffOn ℝ ⊤`) on `mellinBox m δ`. -/
def IsExpPolyForm {E : Type*} {ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (m : ℕ) (δ : ℝ) (a : ι → E → ℂ) (f : ι → (Fin m → ℝ) → ℝ)
    (Φ : E → (Fin m → ℝ) → ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (C : κ → E → ℂ) (h : κ → (Fin m → ℝ) → ℝ),
    (∀ k, Differentiable ℂ (C k) ∧ Continuous (fderiv ℂ (C k))) ∧
    (∀ k, ContDiffOn ℝ ⊤ (h k) (mellinBox m δ)) ∧
    ∀ p u, u ∈ mellinBox m δ →
      Φ p u = Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) * ∑ k : κ, C k p * (h k u : ℂ)

private lemma contDiffOn_partial_real {m : ℕ} {δ : ℝ} (i : Fin m) {h : (Fin m → ℝ) → ℝ}
    (hh : ContDiffOn ℝ ⊤ h (mellinBox m δ)) :
    ContDiffOn ℝ ⊤
      (fun u : Fin m → ℝ ↦ fderiv ℝ h u (Pi.single i 1)) (mellinBox m δ) := by
  have h1 : ContDiffOn ℝ ⊤ (fderiv ℝ h) (mellinBox m δ) := by
    simpa using hh.fderiv_of_isOpen (m := ⊤) (isOpen_mellinBox m δ) le_top
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn h1

private lemma hasDerivAt_update_real {m : ℕ} {δ : ℝ} (i : Fin m) {h : (Fin m → ℝ) → ℝ}
    (hh : ContDiffOn ℝ ⊤ h (mellinBox m δ))
    {u : Fin m → ℝ} (hu : u ∈ mellinBox m δ) :
    HasDerivAt (fun s : ℝ ↦ h (Function.update u i s))
      (fderiv ℝ h u (Pi.single i 1)) (u i) := by
  have hL : HasDerivAt (fun s : ℝ ↦ Function.update u i s) (Pi.single i (1 : ℝ)) (u i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hij : j = i
    · subst hij
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id (u j)
    · simpa [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using hasDerivAt_const (u i) (u j)
  have hd : DifferentiableAt ℝ h u :=
    (hh.differentiableOn (by simp)).differentiableAt ((isOpen_mellinBox m δ).mem_nhds hu)
  have h1 : HasFDerivAt h (fderiv ℝ h u) (Function.update u i (u i)) := by
    rw [Function.update_eq_self]; exact hd.hasFDerivAt
  exact h1.comp_hasDerivAt (u i) hL

private lemma isExpPolyForm_deriv_coord {E : Type*} {ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {m : ℕ} {δ : ℝ} (i : Fin m) {a : ι → E → ℂ} {f : ι → (Fin m → ℝ) → ℝ}
    (ha : ∀ j, Differentiable ℂ (a j) ∧ Continuous (fderiv ℂ (a j)))
    (hf : ∀ j, ContDiffOn ℝ ⊤ (f j) (mellinBox m δ))
    {Φ : E → (Fin m → ℝ) → ℂ}
    (hΦ : IsExpPolyForm m δ a f Φ) :
    IsExpPolyForm m δ a f
      (fun p u ↦ deriv (fun s : ℝ ↦ Φ p (Function.update u i s)) (u i)) := by
  obtain ⟨κ, hfin, C, h, hC, hh, hEq⟩ := hΦ
  let : Fintype κ := hfin
  refine ⟨κ ⊕ (κ × ι), inferInstance,
    Sum.elim C (fun kj p ↦ C kj.1 p * a kj.2 p),
    Sum.elim (fun k u ↦ fderiv ℝ (h k) u (Pi.single i 1))
      (fun kj u ↦ h kj.1 u * fderiv ℝ (f kj.2) u (Pi.single i 1)), ?_, ?_, ?_⟩
  · intro s
    cases s with
    | inl k => exact hC k
    | inr kj =>
      refine ⟨(hC kj.1).1.mul (ha kj.2).1, ?_⟩
      have hfd : fderiv ℂ (fun p ↦ C kj.1 p * a kj.2 p) =
          fun p ↦ C kj.1 p • fderiv ℂ (a kj.2) p + a kj.2 p • fderiv ℂ (C kj.1) p := by
        ext p v
        have h1 := ((hC kj.1).1 p).hasFDerivAt.fun_mul ((ha kj.2).1 p).hasFDerivAt
        rw [h1.fderiv]
      dsimp only [Sum.elim]
      rw [hfd]
      exact ((hC kj.1).1.continuous.smul (ha kj.2).2).add ((ha kj.2).1.continuous.smul (hC kj.1).2)
  · intro s
    cases s with
    | inl k => exact contDiffOn_partial_real i (hh k)
    | inr kj => exact (hh kj.1).mul (contDiffOn_partial_real i (hf kj.2))
  · intro p u hu
    have hi : u i ∈ Ioo (-δ) (1 + δ) := hu i trivial
    have hcongr : (fun s : ℝ ↦ Φ p (Function.update u i s)) =ᶠ[𝓝 (u i)]
        (fun s : ℝ ↦
          Complex.exp (∑ j : ι, a j p * (f j (Function.update u i s) : ℂ)) *
          ∑ k : κ, C k p * (h k (Function.update u i s) : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hi] with s hs
      refine hEq p (Function.update u i s) fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simpa using hs
      · simpa [Function.update_of_ne hji] using hu j trivial
    dsimp only
    rw [hcongr.deriv_eq]
    have hexp_d : HasDerivAt
        (fun s : ℝ ↦ Complex.exp (∑ j : ι, a j p * (f j (Function.update u i s) : ℂ)))
        (Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) *
          ∑ j : ι, a j p * (fderiv ℝ (f j) u (Pi.single i 1) : ℂ)) (u i) := by
      have hsum_d : HasDerivAt
          (fun s : ℝ ↦ ∑ j : ι, a j p * (f j (Function.update u i s) : ℂ))
          (∑ j : ι, a j p * (fderiv ℝ (f j) u (Pi.single i 1) : ℂ)) (u i) := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hdj := (hasDerivAt_update_real i (hf j) hu).ofReal_comp
        simpa using hdj.const_mul (a j p)
      have hcexp := hsum_d.cexp
      simpa [Function.update_eq_self] using hcexp
    have hpoly_d : HasDerivAt
        (fun s : ℝ ↦ ∑ k : κ, C k p * (h k (Function.update u i s) : ℂ))
        (∑ k : κ, C k p * (fderiv ℝ (h k) u (Pi.single i 1) : ℂ)) (u i) := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hdk := (hasDerivAt_update_real i (hh k) hu).ofReal_comp
      simpa using hdk.const_mul (C k p)
    have hmul := hexp_d.fun_mul hpoly_d
    rw [hmul.deriv]
    simp only [Function.update_eq_self, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, Complex.ofReal_mul]
    have hswap : (∑ x : κ, ∑ y : ι, C x p * a y p * ((h x u : ℂ) * (fderiv ℝ (f y) u (Pi.single i 1) : ℂ))) =
        (∑ y : ι, a y p * (fderiv ℝ (f y) u (Pi.single i 1) : ℂ)) * ∑ x : κ, C x p * (h x u : ℂ) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [mul_add, hswap]; ring

private noncomputable def coordDeriv {m : ℕ} (i : Fin m) (r : ℕ)
    (g : (Fin m → ℝ) → ℂ) (u : Fin m → ℝ) : ℂ :=
  iteratedDeriv r (fun s : ℝ ↦ g (Function.update u i s)) (u i)

private lemma isExpPolyForm_coordDeriv {E : Type*} {ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {m : ℕ} {δ : ℝ} (i : Fin m) {a : ι → E → ℂ} {f : ι → (Fin m → ℝ) → ℝ}
    (ha : ∀ j, Differentiable ℂ (a j) ∧ Continuous (fderiv ℂ (a j)))
    (hf : ∀ j, ContDiffOn ℝ ⊤ (f j) (mellinBox m δ)) :
    ∀ (r : ℕ) {Φ : E → (Fin m → ℝ) → ℂ},
      IsExpPolyForm m δ a f Φ →
      IsExpPolyForm m δ a f (fun p u ↦ coordDeriv i r (Φ p) u)
  | 0, Φ, hΦ => by
    obtain ⟨κ, hfin, C, h, hC, hh, hEq⟩ := hΦ
    exact ⟨κ, hfin, C, h, hC, hh, fun p u hu ↦ by
      simpa [coordDeriv, iteratedDeriv_zero, Function.update_eq_self] using hEq p u hu⟩
  | r + 1, Φ, hΦ => by
    have h1 := isExpPolyForm_deriv_coord i ha hf hΦ
    have h2 := isExpPolyForm_coordDeriv i ha hf r h1
    obtain ⟨κ, hfin, C, h, hC, hh, hEq⟩ := h2
    refine ⟨κ, hfin, C, h, hC, hh, fun p u hu ↦ ?_⟩
    simp only [coordDeriv, iteratedDeriv_succ']
    have hfn : (deriv fun s : ℝ ↦ Φ p (Function.update u i s)) =
        fun s : ℝ ↦ deriv (fun t : ℝ ↦ Φ p (Function.update (Function.update u i s) i t))
          (Function.update u i s i) := by
      ext s; simp [Function.update_idem]
    rw [hfn]
    exact hEq p u hu

private noncomputable def iterPartialList {m : ℕ} :
    List (Fin m × ℕ) → ((Fin m → ℝ) → ℂ) → (Fin m → ℝ) → ℂ
  | [], g, u => g u
  | (i, r) :: rest, g, u => iterPartialList rest (coordDeriv i r g) u

private lemma iterPartialList_map_succ {m : ℕ} (L : List (Fin m × ℕ))
    (g : (Fin (m + 1) → ℝ) → ℂ) (t : ℝ) (y : Fin m → ℝ) :
    iterPartialList (L.map fun p ↦ (p.1.succ, p.2)) g (Fin.cons (α := fun _ ↦ ℝ) t y) =
      iterPartialList L (fun y' ↦ g (Fin.cons (α := fun _ ↦ ℝ) t y')) y := by
  induction L generalizing g with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨j, r⟩
    simp only [List.map_cons, iterPartialList]
    rw [ih]
    congr 1
    ext y'
    simp only [coordDeriv, Fin.cons_succ]
    congr 1
    ext s
    congr 1
    ext i
    cases i using Fin.cases with
    | zero => simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
    | succ k =>
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj, Function.update_of_ne (Fin.succ_injective _ |>.ne hkj)]

private lemma iterPartialSeq_eq_iterPartialList :
    ∀ {m : ℕ} (α : Fin m → ℕ) (g : (Fin m → ℝ) → ℂ) (u : Fin m → ℝ),
      iterPartialSeq α g u = iterPartialList (List.ofFn fun i ↦ (i, α i)) g u
  | 0, _, _, _ => by simp [iterPartialSeq, iterPartialList]
  | m + 1, α, g, u => by
    rw [List.ofFn_succ]
    simp only [iterPartialSeq, iterPartialList]
    have hmap : (List.ofFn fun i : Fin m ↦ (i.succ, α i.succ)) =
        (List.ofFn fun i : Fin m ↦ (i, (Fin.tail α) i)).map (fun p ↦ (p.1.succ, p.2)) := by
      rw [List.map_ofFn]; rfl
    rw [hmap, ← Fin.cons_self_tail u, iterPartialList_map_succ]
    rw [iterPartialSeq_eq_iterPartialList (Fin.tail α)]
    congr 1
    ext y'
    simp only [coordDeriv, Fin.cons_zero]
    congr 1
    ext s
    congr 1
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

private lemma isExpPolyForm_iterPartialList {E : Type*} {ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {m : ℕ} {δ : ℝ} {a : ι → E → ℂ} {f : ι → (Fin m → ℝ) → ℝ}
    (ha : ∀ j, Differentiable ℂ (a j) ∧ Continuous (fderiv ℂ (a j)))
    (hf : ∀ j, ContDiffOn ℝ ⊤ (f j) (mellinBox m δ)) :
    ∀ (L : List (Fin m × ℕ)) {Φ : E → (Fin m → ℝ) → ℂ},
      IsExpPolyForm m δ a f Φ →
      IsExpPolyForm m δ a f (fun p u ↦ iterPartialList L (Φ p) u)
  | [], _, hΦ => hΦ
  | (i, r) :: rest, _Φ, hΦ =>
    isExpPolyForm_iterPartialList ha hf rest (isExpPolyForm_coordDeriv i ha hf r hΦ)

private lemma isExpPolyForm_iterPartialSeq {E : Type*} {ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {m : ℕ} {δ : ℝ} {a : ι → E → ℂ} {f : ι → (Fin m → ℝ) → ℝ}
    (ha : ∀ j, Differentiable ℂ (a j) ∧ Continuous (fderiv ℂ (a j)))
    (hf : ∀ j, ContDiffOn ℝ ⊤ (f j) (mellinBox m δ))
    (α : Fin m → ℕ) {Φ : E → (Fin m → ℝ) → ℂ}
    (hΦ : IsExpPolyForm m δ a f Φ) :
    IsExpPolyForm m δ a f (fun p u ↦ iterPartialSeq α (Φ p) u) := by
  have hL := isExpPolyForm_iterPartialList ha hf (List.ofFn fun i ↦ (i, α i)) hΦ
  obtain ⟨κ, hfin, C, h, hC, hh, hEq⟩ := hL
  exact ⟨κ, hfin, C, h, hC, hh, fun p u hu ↦ by
    dsimp only; rw [iterPartialSeq_eq_iterPartialList]; exact hEq p u hu⟩

/-- Any exponential-affine smooth integrand `Φ p u = exp(∑ j, a j p * f j u) * g u` on
`mellinBox m δ` (`δ > 0`) satisfies `MellinGood Unit E m (fun _ ↦ Φ)` and is `ContDiffOn ℝ ⊤`
in `u` for every `p`. -/
theorem mellinGood_of_expAffine {E : Type*} {ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : ι → E → ℂ) (f : ι → (Fin m → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ)
    (ha : ∀ j, Differentiable ℂ (a j) ∧ Continuous (fderiv ℂ (a j)))
    (hf : ∀ j, ContDiffOn ℝ ⊤ (f j) (mellinBox m δ))
    (hg : ContDiffOn ℝ ⊤ g (mellinBox m δ)) :
    MellinGood Unit E m
      (fun _ p u ↦ Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) * (g u : ℂ)) ∧
    ∀ p : E, ContDiffOn ℝ ⊤
      (fun u ↦ Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) * (g u : ℂ)) (mellinBox m δ) := by
  let Φ : E → (Fin m → ℝ) → ℂ := fun p u ↦
    Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) * (g u : ℂ)
  have hΦ_form : IsExpPolyForm m δ a f Φ := by
    refine ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ ↦ g,
      fun _ ↦ ⟨differentiable_const 1, by simp; exact continuous_const⟩,
      fun _ ↦ hg, fun p u _ ↦ by simp [Φ]⟩
  have hsmooth : ∀ p : E, ContDiffOn ℝ ⊤ (Φ p) (mellinBox m δ) := fun p ↦ by
    have hsum : ContDiffOn ℝ ⊤ (fun u ↦ ∑ j : ι, a j p * (f j u : ℂ)) (mellinBox m δ) :=
      ContDiffOn.sum fun j _ ↦
        contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hf j))
    exact hsum.cexp.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hg)
  refine ⟨?_, hsmooth⟩
  refine ⟨?_, ?_, ?_⟩
  · intro α
    obtain ⟨κ, hfin, C, h, hC, hh, hEq⟩ := isExpPolyForm_iterPartialSeq ha hf α hΦ_form
    let : Fintype κ := hfin
    have hsub : Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1) ⊆ mellinBox m δ :=
      Icc_pi_subset_mellinBox m hδ
    have hc_exp : ContinuousOn
        (fun z : Unit × E × (Fin m → ℝ) ↦ Complex.exp (∑ j : ι, a j z.2.1 * (f j z.2.2 : ℂ)))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1))) := by
      refine ContinuousOn.cexp (continuousOn_finset_sum' Finset.univ fun j _ ↦ ?_)
      refine ((ha j).1.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn.mul ?_
      exact Complex.continuous_ofReal.continuousOn.comp
        ((hf j).continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn
          fun z hz ↦ hsub hz.2.2) (fun _ _ ↦ Set.mem_univ _)
    have hc_sum : ContinuousOn
        (fun z : Unit × E × (Fin m → ℝ) ↦ ∑ k : κ, C k z.2.1 * (h k z.2.2 : ℂ))
        (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1))) := by
      refine continuousOn_finset_sum' Finset.univ fun k _ ↦ ?_
      refine ((hC k).1.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn.mul ?_
      exact Complex.continuous_ofReal.continuousOn.comp
        ((hh k).continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn
          fun z hz ↦ hsub hz.2.2) (fun _ _ ↦ Set.mem_univ _)
    exact (hc_exp.mul hc_sum).congr fun z hz ↦ hEq z.2.1 z.2.2 (hsub hz.2.2)
  · intro α _ u hu
    obtain ⟨κ, hfin, C, h, hC, _, hEq⟩ := isExpPolyForm_iterPartialSeq ha hf α hΦ_form
    let : Fintype κ := hfin
    have hu' : u ∈ mellinBox m δ := Icc_pi_subset_mellinBox m hδ hu
    have hfn : (fun p : E ↦ iterPartialSeq α (Φ p) u) =
        fun p : E ↦ Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) * ∑ k : κ, C k p * (h k u : ℂ) :=
      funext fun p ↦ hEq p u hu'
    rw [hfn]
    refine (Differentiable.cexp (Differentiable.fun_sum fun j _ ↦
      (ha j).1.mul (differentiable_const _))).mul ?_
    exact Differentiable.fun_sum fun k _ ↦ (hC k).1.mul (differentiable_const _)
  · intro α
    obtain ⟨κ, hfin, C, h, hC, hh, hEq⟩ := isExpPolyForm_iterPartialSeq ha hf α hΦ_form
    let : Fintype κ := hfin
    have hsub : Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1) ⊆ mellinBox m δ :=
      Icc_pi_subset_mellinBox m hδ
    let F_expr : E × (Fin m → ℝ) → E →L[ℂ] ℂ := fun pu ↦
      let p := pu.1; let u := pu.2
      let E_val := Complex.exp (∑ j : ι, a j p * (f j u : ℂ))
      let S_val := ∑ k : κ, C k p * (h k u : ℂ)
      let dE := E_val • ∑ j : ι, (f j u : ℂ) • fderiv ℂ (a j) p
      let dS := ∑ k : κ, (h k u : ℂ) • fderiv ℂ (C k) p
      E_val • dS + S_val • dE
    have hF_eq : ∀ z : Unit × E × (Fin m → ℝ),
        z ∈ Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)) →
        fderiv ℂ (fun p : E ↦ iterPartialSeq α (Φ p) z.2.2) z.2.1 = F_expr z.2 := by
      rintro ⟨_, p, u⟩ ⟨_, _, hu⟩
      have hu' : u ∈ mellinBox m δ := hsub hu
      have hfn : (fun q : E ↦ iterPartialSeq α (Φ q) u) =
          fun q : E ↦ Complex.exp (∑ j : ι, a j q * (f j u : ℂ)) * ∑ k : κ, C k q * (h k u : ℂ) :=
        funext fun q ↦ hEq q u hu'
      rw [hfn]
      have hd_exp : HasFDerivAt (fun q : E ↦ Complex.exp (∑ j : ι, a j q * (f j u : ℂ)))
          (Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) •
            ∑ j : ι, (f j u : ℂ) • fderiv ℂ (a j) p) p := by
        have hsum_d : HasFDerivAt (fun q : E ↦ ∑ j : ι, a j q * (f j u : ℂ))
            (∑ j : ι, (f j u : ℂ) • fderiv ℂ (a j) p) p := by
          refine HasFDerivAt.fun_sum fun j _ ↦ ?_
          simpa [mul_comm] using ((ha j).1 p).hasFDerivAt.const_mul (f j u : ℂ)
        exact hsum_d.cexp
      have hd_S : HasFDerivAt (fun q : E ↦ ∑ k : κ, C k q * (h k u : ℂ))
          (∑ k : κ, (h k u : ℂ) • fderiv ℂ (C k) p) p := by
        refine HasFDerivAt.fun_sum fun k _ ↦ ?_
        simpa [mul_comm] using ((hC k).1 p).hasFDerivAt.const_mul (h k u : ℂ)
      have hmul := hd_exp.fun_mul hd_S
      rw [hmul.fderiv]
    let S : Set (Unit × E × (Fin m → ℝ)) :=
      Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1))
    have hF_cont : ContinuousOn (fun z : Unit × E × (Fin m → ℝ) ↦ F_expr z.2) S := by
      have hc_E : ContinuousOn
          (fun z : Unit × E × (Fin m → ℝ) ↦ Complex.exp (∑ j : ι, a j z.2.1 * (f j z.2.2 : ℂ))) S := by
        refine ContinuousOn.cexp (continuousOn_finset_sum' Finset.univ fun j _ ↦ ?_)
        refine ((ha j).1.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn.mul ?_
        exact Complex.continuous_ofReal.continuousOn.comp
          ((hf j).continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn
            fun (z : Unit × E × (Fin m → ℝ)) (hz : z ∈ S) ↦ hsub hz.2.2) (fun _ _ ↦ Set.mem_univ _)
      have hc_S : ContinuousOn
          (fun z : Unit × E × (Fin m → ℝ) ↦ ∑ k : κ, C k z.2.1 * (h k z.2.2 : ℂ)) S := by
        refine continuousOn_finset_sum' Finset.univ fun k _ ↦ ?_
        refine ((hC k).1.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn.mul ?_
        exact Complex.continuous_ofReal.continuousOn.comp
          ((hh k).continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn
            fun (z : Unit × E × (Fin m → ℝ)) (hz : z ∈ S) ↦ hsub hz.2.2) (fun _ _ ↦ Set.mem_univ _)
      have hc_dE : ContinuousOn
          (fun z : Unit × E × (Fin m → ℝ) ↦
            Complex.exp (∑ j : ι, a j z.2.1 * (f j z.2.2 : ℂ)) •
              ∑ j : ι, (f j z.2.2 : ℂ) • fderiv ℂ (a j) z.2.1) S := by
        refine hc_E.smul (continuousOn_finset_sum' Finset.univ fun j _ ↦ ?_)
        refine (Complex.continuous_ofReal.continuousOn.comp
          ((hf j).continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn
            fun (z : Unit × E × (Fin m → ℝ)) (hz : z ∈ S) ↦ hsub hz.2.2) (fun _ _ ↦ Set.mem_univ _)).smul ?_
        exact ((ha j).2.comp (continuous_fst.comp continuous_snd)).continuousOn
      have hc_dS : ContinuousOn
          (fun z : Unit × E × (Fin m → ℝ) ↦ ∑ k : κ, (h k z.2.2 : ℂ) • fderiv ℂ (C k) z.2.1) S := by
        refine continuousOn_finset_sum' Finset.univ fun k _ ↦ ?_
        refine (Complex.continuous_ofReal.continuousOn.comp
          ((hh k).continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn
            fun (z : Unit × E × (Fin m → ℝ)) (hz : z ∈ S) ↦ hsub hz.2.2) (fun _ _ ↦ Set.mem_univ _)).smul ?_
        exact ((hC k).2.comp (continuous_fst.comp continuous_snd)).continuousOn
      exact (hc_E.smul hc_dS).add (hc_S.smul hc_dE)
    exact hF_cont.congr hF_eq

end MultiDimMellin

end PosetSelbergMellin
