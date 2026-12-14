import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

namespace HelperAngle

open scoped InnerProductSpace

private lemma inner_proj_sub_self_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : E →L[ℂ] E} (hP_sa : IsSelfAdjoint P) (hP_idem : P * P = P) (z : E) :
    ⟪P z, z - P z⟫_ℂ = 0 := by
  have h_adj : P.adjoint = P := by
    simpa [ContinuousLinearMap.star_eq_adjoint] using hP_sa.star_eq
  calc ⟪P z, z - P z⟫_ℂ
      = ⟪P.adjoint z, z - P z⟫_ℂ := by rw [h_adj]
    _ = ⟪z, P (z - P z)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left P (z - P z) z
    _ = ⟪z, P z - (P * P) z⟫_ℂ := by rw [map_sub]; rfl
    _ = ⟪z, 0⟫_ℂ := by rw [hP_idem, sub_self]
    _ = 0 := inner_zero_right z

private lemma proj_norm_sq_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : E →L[ℂ] E} (hP_sa : IsSelfAdjoint P) (hP_idem : P * P = P) (z : E) :
    ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖z - P z‖ ^ 2 := by
  have h_orth := inner_proj_sub_self_eq_zero hP_sa hP_idem z
  have h_sum : P z + (z - P z) = z := add_sub_cancel (P z) z
  calc ‖z‖ ^ 2
      = ‖P z + (z - P z)‖ ^ 2 := by rw [h_sum]
    _ = ‖P z‖ ^ 2 + ‖z - P z‖ ^ 2 := by
        simpa only [sq] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P z) (z - P z) h_orth

private lemma re_inner_self_proj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : E →L[ℂ] E} (hP_sa : IsSelfAdjoint P) (hP_idem : P * P = P) (z : E) :
    Complex.re ⟪z, P z⟫_ℂ = ‖P z‖ ^ 2 := by
  have h_orth := inner_proj_sub_self_eq_zero hP_sa hP_idem z
  have h_orth' : ⟪z - P z, P z⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h_orth, map_zero]
  have h_sum : P z + (z - P z) = z := add_sub_cancel (P z) z
  calc Complex.re ⟪z, P z⟫_ℂ
      = Complex.re ⟪P z + (z - P z), P z⟫_ℂ := by rw [h_sum]
    _ = Complex.re (⟪P z, P z⟫_ℂ + ⟪z - P z, P z⟫_ℂ) := by rw [inner_add_left]
    _ = Complex.re ⟪P z, P z⟫_ℂ := by rw [h_orth', add_zero]
    _ = ‖P z‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast

theorem angle_bound_of_projections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E}
    (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B)
    (hA_idem : A * A = A) (hB_idem : B * B = B)
    {ρ d : ℝ} (hAB : ‖A * B‖ ≤ ρ)
    {z : E} (hz : ‖z‖ = 1) (hzA : ‖z - A z‖ ≤ d) (hzB : ‖z - B z‖ ≤ d) :
    1 - ρ ≤ 2 * d ^ 2 := by
  set u : E := A z
  set v : E := B z
  set S : ℝ := ‖u‖ ^ 2 + ‖v‖ ^ 2
  have hρ : 0 ≤ ρ := (norm_nonneg (A * B)).trans hAB
  have hA_sq : 1 = ‖u‖ ^ 2 + ‖z - u‖ ^ 2 := by
    simpa [u, hz] using proj_norm_sq_eq hA_sa hA_idem z
  have hB_sq : 1 = ‖v‖ ^ 2 + ‖z - v‖ ^ 2 := by
    simpa [v, hz] using proj_norm_sq_eq hB_sa hB_idem z
  have h_errA : ‖z - u‖ ^ 2 ≤ d ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (z - u)]) hzA
  have h_errB : ‖z - v‖ ^ 2 ≤ d ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (z - v)]) hzB
  have hS_lower : 2 - 2 * d ^ 2 ≤ S := by
    dsimp [S]
    linarith
  have h_adjA : A.adjoint = A := by
    simpa [ContinuousLinearMap.star_eq_adjoint] using hA_sa.star_eq
  have hu_idem : A u = u := by
    change (A * A) z = A z
    rw [hA_idem]
  have hv_idem : B v = v := by
    change (B * B) z = B z
    rw [hB_idem]
  have h_inner_uv_bound : ‖⟪u, v⟫_ℂ‖ ≤ ρ * (‖u‖ * ‖v‖) := by
    have h1 : ⟪u, v⟫_ℂ = ⟪u, (A * B) v⟫_ℂ := by
      calc ⟪u, v⟫_ℂ
          = ⟪A u, B v⟫_ℂ := by rw [hu_idem, hv_idem]
        _ = ⟪A.adjoint u, B v⟫_ℂ := by rw [h_adjA]
        _ = ⟪u, A (B v)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left A (B v) u
        _ = ⟪u, (A * B) v⟫_ℂ := rfl
    calc ‖⟪u, v⟫_ℂ‖
        = ‖⟪u, (A * B) v⟫_ℂ‖ := by rw [h1]
      _ ≤ ‖u‖ * ‖(A * B) v‖ := norm_inner_le_norm u ((A * B) v)
      _ ≤ ‖u‖ * (‖A * B‖ * ‖v‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm (A * B) v
      _ ≤ ‖u‖ * (ρ * ‖v‖) := by gcongr
      _ = ρ * (‖u‖ * ‖v‖) := by ring
  have h_re_uv : 2 * Complex.re ⟪u, v⟫_ℂ ≤ ρ * S := by
    have h_re_le : Complex.re ⟪u, v⟫_ℂ ≤ ‖⟪u, v⟫_ℂ‖ := Complex.re_le_norm ⟪u, v⟫_ℂ
    have h_amgm : 2 * (‖u‖ * ‖v‖) ≤ S := by
      simpa [mul_assoc, S] using two_mul_le_add_sq ‖u‖ ‖v‖
    calc 2 * Complex.re ⟪u, v⟫_ℂ
        ≤ 2 * ‖⟪u, v⟫_ℂ‖ := by linarith
      _ ≤ 2 * (ρ * (‖u‖ * ‖v‖)) := by linarith
      _ = ρ * (2 * (‖u‖ * ‖v‖)) := by ring
      _ ≤ ρ * S := mul_le_mul_of_nonneg_left h_amgm hρ
  have hS_eq_re : S = Complex.re ⟪z, u + v⟫_ℂ := by
    rw [inner_add_right, Complex.add_re, re_inner_self_proj hA_sa hA_idem z,
      re_inner_self_proj hB_sa hB_idem z]
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    positivity
  have hS_le_norm : S ≤ ‖u + v‖ := by
    calc S = Complex.re ⟪z, u + v⟫_ℂ := hS_eq_re
      _ ≤ ‖⟪z, u + v⟫_ℂ‖ := Complex.re_le_norm ⟪z, u + v⟫_ℂ
      _ ≤ ‖z‖ * ‖u + v‖ := norm_inner_le_norm z (u + v)
      _ = ‖u + v‖ := by rw [hz, one_mul]
  have h_norm_sq : ‖u + v‖ ^ 2 ≤ (1 + ρ) * S := by
    rw [@norm_add_sq ℂ E _ _ _ u v]
    change ‖u‖ ^ 2 + 2 * Complex.re ⟪u, v⟫_ℂ + ‖v‖ ^ 2 ≤ (1 + ρ) * S
    dsimp [S]
    linarith
  have hS_sq : S ^ 2 ≤ (1 + ρ) * S := by
    calc S ^ 2 ≤ ‖u + v‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (u + v)]) hS_le_norm
      _ ≤ (1 + ρ) * S := h_norm_sq
  by_cases hS0 : S = 0
  · rw [hS0] at hS_lower
    linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hS_upper : S ≤ 1 + ρ := by
      have h_mul : S * S ≤ (1 + ρ) * S := by simpa [sq] using hS_sq
      exact le_of_mul_le_mul_right h_mul hS_pos
    linarith

end HelperAngle
