import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic

namespace HelperNorm

theorem norm_eq_of_isSelfAdjoint_sq_eq_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {H : E →L[ℂ] E} (hH_sa : IsSelfAdjoint H) (hH_ne : H ≠ 0)
    {c : ℝ} (hc : 0 < c) (hH_sq : H * H = c • H) :
    ‖H‖ = c := by
  have h1 : ‖H‖ * ‖H‖ = c * ‖H‖ := by
    calc ‖H‖ * ‖H‖
        = ‖H‖ ^ 2 := (sq ‖H‖).symm
      _ = ‖H * H‖ := hH_sa.norm_mul_self.symm
      _ = ‖c • H‖ := by rw [hH_sq]
      _ = ‖c‖ * ‖H‖ := norm_smul c H
      _ = c * ‖H‖ := by rw [Real.norm_of_nonneg hc.le]
  have hH_norm_ne : ‖H‖ ≠ 0 := norm_ne_zero_iff.mpr hH_ne
  exact mul_right_cancel₀ hH_norm_ne h1

theorem norm_mul_and_commutator_of_projections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E}
    (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B)
    (hA_idem : A * A = A) (hB_idem : B * B = B)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hT_ne : A * B * A ≠ 0)
    (hT_sq : (A * B * A) * (A * B * A) = t • (A * B * A)) :
    ‖A * B‖ = Real.sqrt t ∧ ‖A * B - B * A‖ = Real.sqrt (t * (1 - t)) := by
  set T : E →L[ℂ] E := A * B * A
  have hT_sa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, show T = A * B * A from rfl, star_mul, star_mul,
      hA_sa.star_eq, hB_sa.star_eq, ← mul_assoc]
  have hT_norm : ‖T‖ = t :=
    norm_eq_of_isSelfAdjoint_sq_eq_smul hT_sa hT_ne ht0 hT_sq
  have hAB_star : (A * B) * star (A * B) = T := by
    rw [star_mul, hA_sa.star_eq, hB_sa.star_eq]
    calc (A * B) * (B * A) = A * (B * B) * A := by simp only [mul_assoc]
      _ = A * B * A := by rw [hB_idem]
  have hAB_sq : ‖A * B‖ ^ 2 = t := by
    calc ‖A * B‖ ^ 2 = ‖A * B‖ * ‖A * B‖ := sq ‖A * B‖
      _ = ‖(A * B) * star (A * B)‖ := CStarRing.norm_self_mul_star.symm
      _ = ‖T‖ := by rw [hAB_star]
      _ = t := hT_norm
  have hAB_norm : ‖A * B‖ = Real.sqrt t := by
    rw [← Real.sqrt_sq (norm_nonneg (A * B)), hAB_sq]
  refine ⟨hAB_norm, ?_⟩
  set X : E →L[ℂ] E := A * B - T
  have hX_star : star X = B * A - T := by
    rw [show X = A * B - T from rfl, star_sub, star_mul,
      hA_sa.star_eq, hB_sa.star_eq, hT_sa.star_eq]
  have hK_eq : X - star X = A * B - B * A := by
    rw [hX_star, show X = A * B - T from rfl]
    noncomm_ring
  have hAB_T : (A * B) * T = T * T := by
    dsimp [T]
    calc (A * B) * (A * B * A)
        = A * B * (A * A) * B * A := by rw [hA_idem]; simp only [mul_assoc]
      _ = (A * B * A) * (A * B * A) := by simp only [mul_assoc]
  have hT_BA : T * (B * A) = T * T := by
    dsimp [T]
    calc (A * B * A) * (B * A)
        = A * B * (A * A) * B * A := by rw [hA_idem]; simp only [mul_assoc]
      _ = (A * B * A) * (A * B * A) := by simp only [mul_assoc]
  have hT_AB : T * (A * B) = A * B * A * B := by
    dsimp [T]
    calc (A * B * A) * (A * B)
        = A * B * (A * A) * B := by simp only [mul_assoc]
      _ = A * B * A * B := by rw [hA_idem]
  have hX_sq : X * X = 0 := by
    calc (A * B - T) * (A * B - T)
        = (A * B) * (A * B) - (A * B) * T - T * (A * B) + T * T := by noncomm_ring
      _ = A * B * A * B - T * T - A * B * A * B + T * T := by
          rw [hAB_T, hT_AB]; simp only [mul_assoc]
      _ = 0 := by noncomm_ring
  have hX_star_sq : star X * star X = 0 := by
    rw [← star_mul, hX_sq, star_zero]
  have hX_mul_star : X * star X = (1 - t) • T := by
    rw [hX_star]
    have hAB_BA : (A * B) * (B * A) = T := by
      calc (A * B) * (B * A) = A * (B * B) * A := by simp only [mul_assoc]
        _ = T := by rw [hB_idem]
    calc (A * B - T) * (B * A - T)
        = (A * B) * (B * A) - (A * B) * T - T * (B * A) + T * T := by noncomm_ring
      _ = T - T * T - T * T + T * T := by rw [hAB_BA, hAB_T, hT_BA]
      _ = T - T * T := by noncomm_ring
      _ = T - t • T := by rw [hT_sq]
      _ = (1 : ℝ) • T - t • T := by rw [one_smul]
      _ = (1 - t) • T := (sub_smul (1 : ℝ) t T).symm
  set S : E →L[ℂ] E := B * A * B
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, show S = B * A * B from rfl, star_mul, star_mul,
      hB_sa.star_eq, hA_sa.star_eq, ← mul_assoc]
  set D : E →L[ℂ] E := S * S - t • S
  have hD_sa : IsSelfAdjoint D := by
    simp [IsSelfAdjoint, D, hS_sa.star_eq]
  have hD_A : D * A = 0 := by
    have h1 : S * S * A = B * (T * T) := by
      dsimp [S, T]
      calc B * A * B * (B * A * B) * A
          = B * A * (B * B) * A * B * A := by simp only [mul_assoc]
        _ = B * A * B * (A * A) * B * A := by rw [hB_idem, hA_idem]
        _ = B * ((A * B * A) * (A * B * A)) := by simp only [mul_assoc]
    have h2 : S * A = B * T := by
      dsimp [S, T]; simp only [mul_assoc]
    rw [show D = S * S - t • S from rfl, sub_mul, smul_mul_assoc, h1, h2,
      hT_sq, mul_smul_comm, sub_self]
  have hS_B : S * B = S := by
    dsimp [S]
    rw [mul_assoc, hB_idem]
  have hD_B : D * B = D := by
    dsimp [D]
    rw [sub_mul, mul_assoc S S B, hS_B, smul_mul_assoc, hS_B]
  have hD_S : D * S = 0 := by
    calc D * S = D * (B * A * B) := rfl
      _ = (D * B) * A * B := by simp only [mul_assoc]
      _ = (D * A) * B := by rw [hD_B]
      _ = 0 := by rw [hD_A, zero_mul]
  have hD_sq : D * D = 0 := by
    calc D * (S * S - t • S)
        = (D * S) * S - t • (D * S) := by rw [mul_sub, mul_smul_comm, ← mul_assoc D S S]
      _ = 0 := by rw [hD_S, zero_mul, smul_zero, sub_zero]
  have hD_zero : D = 0 := by
    rw [← norm_eq_zero]
    have hnorm : ‖D‖ ^ 2 = 0 := by
      rw [← hD_sa.norm_mul_self, hD_sq, norm_zero]
    exact sq_eq_zero_iff.mp hnorm
  have hS_sq : S * S = t • S := sub_eq_zero.mp hD_zero
  have hX_star_mul_X : star X * X = S - B * T - T * B + t • T := by
    rw [hX_star]
    have h1 : (B * A) * (A * B) = S := by
      dsimp [S]
      calc B * A * (A * B) = B * (A * A) * B := by simp only [mul_assoc]
        _ = B * A * B := by rw [hA_idem]
    have h2 : (B * A) * T = B * T := by
      dsimp [T]
      calc B * A * (A * B * A) = B * (A * A) * B * A := by simp only [mul_assoc]
        _ = B * (A * B * A) := by rw [hA_idem]; simp only [mul_assoc]
    have h3 : T * (A * B) = T * B := by
      dsimp [T]
      calc A * B * A * (A * B) = A * B * (A * A) * B := by simp only [mul_assoc]
        _ = A * B * A * B := by rw [hA_idem]
    calc (B * A - T) * (A * B - T)
        = (B * A) * (A * B) - (B * A) * T - T * (A * B) + T * T := by noncomm_ring
      _ = S - B * T - T * B + t • T := by rw [h1, h2, h3, hT_sq]
  have hX_star_T_X : star X * T * X = t • (star X * X) := by
    rw [hX_star_mul_X, hX_star]
    have hBA_T : (B * A) * T = B * T := by
      dsimp [T]
      calc B * A * (A * B * A) = B * (A * A) * B * A := by simp only [mul_assoc]
        _ = B * (A * B * A) := by rw [hA_idem]; simp only [mul_assoc]
    have hBT_AB : (B * T) * (A * B) = S * S := by
      dsimp [T, S]
      calc B * (A * B * A) * (A * B)
          = B * A * B * (A * A) * B := by simp only [mul_assoc]
        _ = B * A * (B * B) * A * B := by rw [hA_idem, hB_idem]
        _ = (B * A * B) * (B * A * B) := by simp only [mul_assoc]
    have hBT_T : (B * T) * T = t • (B * T) := by
      rw [mul_assoc, hT_sq, mul_smul_comm]
    have hTT_AB : (T * T) * (A * B) = t • (T * B) := by
      have hT_AB' : T * (A * B) = T * B := by
        dsimp [T]
        calc A * B * A * (A * B) = A * B * (A * A) * B := by simp only [mul_assoc]
          _ = A * B * A * B := by rw [hA_idem]
      rw [hT_sq, smul_mul_assoc, hT_AB']
    have hTT_T : (T * T) * T = t • (t • T) := by
      rw [hT_sq, smul_mul_assoc, hT_sq]
    calc (B * A - T) * T * (A * B - T)
        = (B * T - T * T) * (A * B - T) := by rw [sub_mul, hBA_T]
      _ = (B * T) * (A * B) - (B * T) * T - (T * T) * (A * B) + (T * T) * T := by noncomm_ring
      _ = t • S - t • (B * T) - t • (T * B) + t • (t • T) := by
          rw [hBT_AB, hS_sq, hBT_T, hTT_AB, hTT_T]
      _ = t • (S - B * T - T * B + t • T) := by
          simp only [smul_add, smul_sub]
  set H : E →L[ℂ] E := (X - star X) * star (X - star X)
  have hH_eq : H = X * star X + star X * X := by
    have h_star_K : star (X - star X) = star X - X := by
      rw [sub_eq_add_neg, star_add, star_neg, star_star, ← sub_eq_add_neg]
    calc H = (X - star X) * star (X - star X) := rfl
      _ = (X - star X) * (star X - X) := by rw [h_star_K]
      _ = X * star X - X * X - star X * star X + star X * X := by noncomm_ring
      _ = X * star X + star X * X := by rw [hX_sq, hX_star_sq]; noncomm_ring
  have hH_sa : IsSelfAdjoint H := by
    rw [IsSelfAdjoint, show H = (X - star X) * star (X - star X) from rfl, star_mul, star_star]
  have hH_sq : H * H = (t * (1 - t)) • H := by
    have h1_sq : (X * star X) * (X * star X) = (t * (1 - t)) • (X * star X) := by
      rw [hX_mul_star, smul_mul_assoc, mul_smul_comm, hT_sq, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    have h2_sq : (star X * X) * (star X * X) = (t * (1 - t)) • (star X * X) := by
      calc (star X * X) * (star X * X)
          = star X * (X * star X) * X := by simp only [mul_assoc]
        _ = star X * ((1 - t) • T) * X := by rw [hX_mul_star]
        _ = (1 - t) • (star X * T * X) := by rw [mul_smul_comm, smul_mul_assoc]
        _ = (1 - t) • (t • (star X * X)) := by rw [hX_star_T_X]
        _ = (t * (1 - t)) • (star X * X) := by rw [smul_smul, mul_comm]
    have h12 : (X * star X) * (star X * X) = 0 := by
      calc (X * star X) * (star X * X)
          = X * (star X * star X) * X := by simp only [mul_assoc]
        _ = 0 := by rw [hX_star_sq, mul_zero, zero_mul]
    have h21 : (star X * X) * (X * star X) = 0 := by
      calc (star X * X) * (X * star X)
          = star X * (X * X) * star X := by simp only [mul_assoc]
        _ = 0 := by rw [hX_sq, mul_zero, zero_mul]
    calc H * H
        = (X * star X + star X * X) * (X * star X + star X * X) := by rw [hH_eq]
      _ = (X * star X) * (X * star X) + (X * star X) * (star X * X) +
          (star X * X) * (X * star X) + (star X * X) * (star X * X) := by noncomm_ring
      _ = (t * (1 - t)) • (X * star X) + 0 + 0 + (t * (1 - t)) • (star X * X) := by
          rw [h1_sq, h12, h21, h2_sq]
      _ = (t * (1 - t)) • (X * star X + star X * X) := by
          rw [add_zero, add_zero, ← smul_add]
      _ = (t * (1 - t)) • H := by rw [← hH_eq]
  have ht_pos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
  have hH_ne : H ≠ 0 := by
    have hX_T : X * T = 0 := by
      rw [show X = A * B - T from rfl, sub_mul, hAB_T, sub_self]
    have hT_X_star : T * star X = 0 := by
      have := congr_arg star hX_T
      simpa [star_mul, hT_sa.star_eq] using this
    have hTH : T * H = (t * (1 - t)) • T := by
      rw [hH_eq, mul_add, hX_mul_star, mul_smul_comm, hT_sq, smul_smul,
        ← mul_assoc, hT_X_star, zero_mul, add_zero, mul_comm (1 - t) t]
    intro h0
    rw [h0, mul_zero] at hTH
    exact hT_ne ((smul_eq_zero.mp hTH.symm).resolve_left ht_pos.ne')
  have hH_norm : ‖H‖ = t * (1 - t) :=
    norm_eq_of_isSelfAdjoint_sq_eq_smul hH_sa hH_ne ht_pos hH_sq
  have hK_sq : ‖A * B - B * A‖ ^ 2 = t * (1 - t) := by
    calc ‖A * B - B * A‖ ^ 2
        = ‖X - star X‖ ^ 2 := by rw [hK_eq]
      _ = ‖X - star X‖ * ‖X - star X‖ := sq _
      _ = ‖H‖ := CStarRing.norm_self_mul_star.symm
      _ = t * (1 - t) := hH_norm
  rw [← Real.sqrt_sq (norm_nonneg (A * B - B * A)), hK_sq]

end HelperNorm
