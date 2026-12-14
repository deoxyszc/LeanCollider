import HelperCommonDistance
import HelperFlat
import HelperUnitary

namespace HelperFixed

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperCommonDistance HelperFlat HelperGram HelperUnitary

private lemma card_idx_eq (q : ℕ) [Fact q.Prime] :
    Fintype.card (Idx q) = q ^ 3 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  simp only [Idx, Fintype.card_prod, ZMod.card]
  ring

private lemma norm_U_eq_mul_sq (q : ℕ) [Fact q.Prime] (i j : Idx q) :
    ‖U q i j‖ = (q : ℝ) * ‖U q i j‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hsq : ‖U q i j‖ ^ 2 = P q i j := norm_sq_U_eq_P q i j
  simp only [P] at hsq
  split_ifs at hsq with h
  · have hnorm : ‖U q i j‖ = 1 / (q : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, one_div, Real.sqrt_inv,
        Real.sqrt_sq hq_pos.le, one_div]
    rw [hsq, hnorm]
    field_simp [ne_of_gt hq_pos]
  · have hnorm : ‖U q i j‖ = 0 := by
      nlinarith [sq_nonneg ‖U q i j‖, hsq]
    rw [hsq, hnorm, mul_zero]

/-- Fixed-endpoint distance lower bound: for any prime `q` and unitary `C`,
if `pinchOp 1` and `pinchOp C` commute and `‖centered 1 * centered (U q)‖ ≤ 1 / √q`,
then `1 - 1 / q ≤ ‖pinchOp (U q) - pinchOp C‖ ^ 2`. -/
theorem commute_one_pinchOp_distance_bound
    (q : ℕ) [Fact q.Prime]
    (C : Matrix (Idx q) (Idx q) ℂ)
    (hC : Cᴴ * C = 1)
    (hcomm : Commute (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)) (pinchOp C))
    (hcorr : ‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q)‖ ≤
      1 / Real.sqrt (q : ℝ)) :
    1 - 1 / (q : ℝ) ≤ ‖pinchOp (U q) - pinchOp C‖ ^ 2 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have h1 : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
  rcases commute_pinchOp_flat_or_exists_common_traceless
      (1 : Matrix (Idx q) (Idx q) ℂ) C h1 hC hcomm with hflat | hcommon
  · have hC_flat : ∀ i j : Idx q, ‖C i j‖ = 1 / Real.sqrt ((q : ℝ) ^ 3) := by
      intro i j
      have h := hflat i j
      rw [Matrix.conjTranspose_one, Matrix.one_mul, card_idx_eq q] at h
      simpa using h
    have hU_col_sum : ∀ i : Idx q, ∑ k : Idx q, ‖U q k i‖ = (q : ℝ) := by
      intro i
      calc ∑ k : Idx q, ‖U q k i‖
          = ∑ k : Idx q, (q : ℝ) * ‖U q k i‖ ^ 2 :=
              Finset.sum_congr rfl fun k _ => norm_U_eq_mul_sq q k i
        _ = (q : ℝ) * ∑ k : Idx q, ‖U q k i‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = (q : ℝ) * 1 := by rw [unitary_col_norm_sq_sum hU i]
        _ = (q : ℝ) := mul_one _
    have hD_entry_sq : ∀ i j : Idx q, ‖((U q)ᴴ * C) i j‖ ^ 2 ≤ 1 / (q : ℝ) := by
      intro i j
      have htri : ‖((U q)ᴴ * C) i j‖ ≤ (q : ℝ) / Real.sqrt ((q : ℝ) ^ 3) := by
        calc ‖((U q)ᴴ * C) i j‖
            = ‖∑ k : Idx q, star (U q k i) * C k j‖ := by
                simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
          _ ≤ ∑ k : Idx q, ‖star (U q k i) * C k j‖ := norm_sum_le _ _
          _ = ∑ k : Idx q, ‖U q k i‖ * (1 / Real.sqrt ((q : ℝ) ^ 3)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [norm_mul, norm_star, hC_flat k j]
          _ = (∑ k : Idx q, ‖U q k i‖) * (1 / Real.sqrt ((q : ℝ) ^ 3)) := by
                rw [← Finset.sum_mul]
          _ = (q : ℝ) / Real.sqrt ((q : ℝ) ^ 3) := by
                rw [hU_col_sum i, mul_one_div]
      have hsq_le : ‖((U q)ᴴ * C) i j‖ ^ 2 ≤ ((q : ℝ) / Real.sqrt ((q : ℝ) ^ 3)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := pow_pos hq_pos 3
      have hrhs : ((q : ℝ) / Real.sqrt ((q : ℝ) ^ 3)) ^ 2 = 1 / (q : ℝ) := by
        rw [div_pow, Real.sq_sqrt hq3_pos.le]
        field_simp [ne_of_gt hq_pos]
      exact hsq_le.trans_eq hrhs
    have hD : ((U q)ᴴ * C)ᴴ * ((U q)ᴴ * C) = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Cᴴ * U q * ((U q)ᴴ * C)
          = Cᴴ * (U q * (U q)ᴴ) * C := by simp [Matrix.mul_assoc]
        _ = Cᴴ * C := by rw [unitary_mul_conjTranspose hU, Matrix.mul_one]
        _ = 1 := hC
    let i0 : Idx q := (0, 0, 0)
    have hi0 : ∑ j : Idx q, ‖((U q)ᴴ * C) i0 j‖ ^ 4 ≤ 1 / (q : ℝ) := by
      calc ∑ j : Idx q, ‖((U q)ᴴ * C) i0 j‖ ^ 4
          = ∑ j : Idx q, ‖((U q)ᴴ * C) i0 j‖ ^ 2 * ‖((U q)ᴴ * C) i0 j‖ ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : Idx q, (1 / (q : ℝ)) * ‖((U q)ᴴ * C) i0 j‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact mul_le_mul_of_nonneg_right (hD_entry_sq i0 j) (sq_nonneg _)
        _ = (1 / (q : ℝ)) * ∑ j : Idx q, ‖((U q)ᴴ * C) i0 j‖ ^ 2 := by
              rw [← Finset.mul_sum]
        _ = (1 / (q : ℝ)) * 1 := by rw [unitary_row_norm_sq_sum hD i0]
        _ = 1 / (q : ℝ) := mul_one _
    have hcol := collision_sum_ge_of_opNorm_le (U q) C hU hC
      (le_refl ‖pinchOp (U q) - pinchOp C‖) i0
    linarith
  · rcases hcommon with ⟨v, hv_ne, hv_tr, hv1, hvC⟩
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_norm_ne : ‖v‖ ≠ 0 := ne_of_gt hv_norm_pos
    let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
    let z : EuclideanSpace ℂ (Idx q × Idx q) := c • v
    have hz_norm : ‖z‖ = 1 := by
      change ‖c • v‖ = 1
      rw [norm_smul]
      have hc_norm : ‖c‖ = ‖v‖⁻¹ := by
        dsimp [c]
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le)]
      rw [hc_norm, inv_mul_cancel₀ hv_norm_ne]
    have hz_depol : depol z = 0 := by
      rw [depol_apply]
      have hz_tr : ⟪(idVec : EuclideanSpace ℂ (Idx q × Idx q)), z⟫_ℂ = 0 := by
        change ⟪(idVec : EuclideanSpace ℂ (Idx q × Idx q)), c • v⟫_ℂ = 0
        rw [inner_smul_right, hv_tr, mul_zero]
      rw [hz_tr, zero_div, zero_smul]
    have hz1 : pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) z = z := by
      change pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) (c • v) = c • v
      rw [map_smul, hv1]
    have hzC : pinchOp C z = z := by
      change pinchOp C (c • v) = c • v
      rw [map_smul, hvC]
    have hz_centered1 : centered (1 : Matrix (Idx q) (Idx q) ℂ) z = z := by
      rw [centered_apply, hz_depol, sub_zero, hz1]
    have hz_centeredU : centered (U q) z = pinchOp (U q) z := by
      rw [centered_apply, hz_depol, sub_zero]
    have h_op_norm_rev : ‖centered (U q) * centered (1 : Matrix (Idx q) (Idx q) ℂ)‖ ≤
        1 / Real.sqrt (q : ℝ) := by
      have hstar : star (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q)) =
          centered (U q) * centered (1 : Matrix (Idx q) (Idx q) ℂ) := by
        rw [star_mul, (centered_isSelfAdjoint (U q)).star_eq,
          (centered_isSelfAdjoint (1 : Matrix (Idx q) (Idx q) ℂ)).star_eq]
      rw [← hstar, ContinuousLinearMap.star_eq_adjoint,
        LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
      exact hcorr
    have hUz_le : ‖pinchOp (U q) z‖ ≤ 1 / Real.sqrt (q : ℝ) := by
      have h_eq : pinchOp (U q) z = (centered (U q) * centered (1 : Matrix (Idx q) (Idx q) ℂ)) z := by
        change pinchOp (U q) z = centered (U q) (centered (1 : Matrix (Idx q) (Idx q) ℂ) z)
        rw [hz_centered1, hz_centeredU]
      calc ‖pinchOp (U q) z‖
          = ‖(centered (U q) * centered (1 : Matrix (Idx q) (Idx q) ℂ)) z‖ := by rw [h_eq]
        _ ≤ ‖centered (U q) * centered (1 : Matrix (Idx q) (Idx q) ℂ)‖ * ‖z‖ :=
              ContinuousLinearMap.le_opNorm _ z
        _ = ‖centered (U q) * centered (1 : Matrix (Idx q) (Idx q) ℂ)‖ := by rw [hz_norm, mul_one]
        _ ≤ 1 / Real.sqrt (q : ℝ) := h_op_norm_rev
    have h_orth : ⟪pinchOp (U q) z, z - pinchOp (U q) z⟫_ℂ = 0 := by
      have h_adj : (pinchOp (U q)).adjoint = pinchOp (U q) := by
        simpa [ContinuousLinearMap.star_eq_adjoint] using (pinchOp_isSelfAdjoint (U q)).star_eq
      calc ⟪pinchOp (U q) z, z - pinchOp (U q) z⟫_ℂ
          = ⟪(pinchOp (U q)).adjoint z, z - pinchOp (U q) z⟫_ℂ := by rw [h_adj]
        _ = ⟪z, pinchOp (U q) (z - pinchOp (U q) z)⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_left (pinchOp (U q)) (z - pinchOp (U q) z) z
        _ = ⟪z, pinchOp (U q) z - pinchOp (U q) (pinchOp (U q) z)⟫_ℂ := by rw [map_sub]
        _ = ⟪z, 0⟫_ℂ := by rw [pinchOp_idem (U q) hU z, sub_self]
        _ = 0 := inner_zero_right z
    have h_pyth : ‖z‖ ^ 2 = ‖pinchOp (U q) z‖ ^ 2 + ‖z - pinchOp (U q) z‖ ^ 2 := by
      have h_sum : pinchOp (U q) z + (z - pinchOp (U q) z) = z := add_sub_cancel _ z
      calc ‖z‖ ^ 2
          = ‖pinchOp (U q) z + (z - pinchOp (U q) z)‖ ^ 2 := by rw [h_sum]
        _ = ‖pinchOp (U q) z‖ ^ 2 + ‖z - pinchOp (U q) z‖ ^ 2 := by
            simpa only [sq] using
              norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth
    have hUz_sq : ‖pinchOp (U q) z‖ ^ 2 ≤ 1 / (q : ℝ) := by
      have h1' := pow_le_pow_left₀ (norm_nonneg _) hUz_le 2
      have h2' : (1 / Real.sqrt (q : ℝ)) ^ 2 = 1 / (q : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
      exact h1'.trans_eq h2'
    have h_diff_le : ‖z - pinchOp (U q) z‖ ≤ ‖pinchOp (U q) - pinchOp C‖ := by
      have h_eq : z - pinchOp (U q) z = -(pinchOp (U q) - pinchOp C) z := by
        nth_rw 1 [← hzC]
        rw [sub_apply, neg_sub]
      calc ‖z - pinchOp (U q) z‖
          = ‖-(pinchOp (U q) - pinchOp C) z‖ := by rw [h_eq]
        _ = ‖(pinchOp (U q) - pinchOp C) z‖ := norm_neg _
        _ ≤ ‖pinchOp (U q) - pinchOp C‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
        _ = ‖pinchOp (U q) - pinchOp C‖ := by rw [hz_norm, mul_one]
    have h_diff_sq : ‖z - pinchOp (U q) z‖ ^ 2 ≤ ‖pinchOp (U q) - pinchOp C‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h_diff_le 2
    rw [hz_norm, one_pow] at h_pyth
    linarith

end HelperFixed
