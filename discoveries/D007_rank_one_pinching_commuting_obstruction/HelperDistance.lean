import HelperCommonDistance
import HelperFlat
import HelperUnitary

namespace HelperDistance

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

/-- Local bridge lower bound for commuting rank-one pinchings near `1` and `U q`:
if `B` and `C` are unitary matrices on `Idx q` whose pinching operators commute and lie
within operator-norm distance `d` of `pinchOp 1` and `pinchOp (U q)` respectively, and
`‖centered 1 * centered (U q)‖ ≤ 1 / √q`, then `1 - 1 / √q ≤ 2 * d ^ 2`. -/
theorem commute_pinchOp_distance_bound
    (q : ℕ) [Fact q.Prime]
    (B C : Matrix (Idx q) (Idx q) ℂ)
    (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (hcomm : Commute (pinchOp B) (pinchOp C))
    {d : ℝ}
    (hd1 : ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖ ≤ d)
    (hdU : ‖pinchOp (U q) - pinchOp C‖ ≤ d)
    (hcorr : ‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q)‖ ≤
      1 / Real.sqrt (q : ℝ)) :
    1 - 1 / Real.sqrt (q : ℝ) ≤ 2 * d ^ 2 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_lt.le
  have hsqq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  by_cases hd_ge : 1 ≤ 2 * d ^ 2
  · have hnonneg : 0 ≤ 1 / Real.sqrt (q : ℝ) := div_nonneg zero_le_one hsqq_pos.le
    linarith
  · have hd_lt : 2 * d ^ 2 < 1 := not_le.mp hd_ge
    have h1 : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
    have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
    rcases commute_pinchOp_flat_or_exists_common_traceless B C hB hC hcomm with hflat | hcommon
    · have hB_row4 : ∀ i : Idx q, 1 - d ^ 2 ≤ ∑ j : Idx q, ‖B i j‖ ^ 4 := by
        intro i
        have hcol := collision_sum_ge_of_opNorm_le
          (1 : Matrix (Idx q) (Idx q) ℂ) B h1 hB hd1 i
        simpa using hcol
      have hD_row4 : ∀ i : Idx q, 1 - d ^ 2 ≤ ∑ j : Idx q, ‖((U q)ᴴ * C) i j‖ ^ 4 :=
        fun i => collision_sum_ge_of_opNorm_le (U q) C hU hC hdU i
      have hobs := flat_bridge_obstruction (U q) B C d hU hB hC hflat hB_row4 hD_row4 hd_lt
      have hsum_U : ∑ i : Idx q, ∑ j : Idx q, ‖U q i j‖ =
          (q : ℝ) * (Fintype.card (Idx q) : ℝ) := by
        have h1_sum : ∀ i : Idx q, ∑ j : Idx q, ‖U q i j‖ = (q : ℝ) := by
          intro i
          calc ∑ j : Idx q, ‖U q i j‖
              = ∑ j : Idx q, (q : ℝ) * ‖U q i j‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun j _ => norm_U_eq_mul_sq q i j
            _ = (q : ℝ) * ∑ j : Idx q, ‖U q i j‖ ^ 2 := by rw [← Finset.mul_sum]
            _ = (q : ℝ) * 1 := by rw [unitary_row_norm_sq_sum hU i]
            _ = (q : ℝ) := mul_one _
        simp_rw [h1_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      rw [hsum_U] at hobs
      set N : ℝ := (Fintype.card (Idx q) : ℝ)
      have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      have hobs1 : Real.sqrt N * Real.sqrt (1 - 2 * d ^ 2) ≤ (q : ℝ) := by
        have hdiv := mul_le_mul_of_nonneg_left hobs (inv_nonneg.mpr hN_pos.le)
        have hN_ne : N ≠ 0 := ne_of_gt hN_pos
        calc Real.sqrt N * Real.sqrt (1 - 2 * d ^ 2)
            = N⁻¹ * (N * Real.sqrt N * Real.sqrt (1 - 2 * d ^ 2)) := by
                field_simp [hN_ne]
          _ ≤ N⁻¹ * ((q : ℝ) * N) := hdiv
          _ = (q : ℝ) := by field_simp [hN_ne]
      have hN_eq : N = (q : ℝ) ^ 3 := by
        simp only [N, card_idx_eq q]
        push_cast
        ring
      have hsqrtN : Real.sqrt N = (q : ℝ) * Real.sqrt (q : ℝ) := by
        rw [hN_eq, show (q : ℝ) ^ 3 = (q : ℝ) ^ 2 * (q : ℝ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_pos.le]
      rw [hsqrtN] at hobs1
      have hobs2 : Real.sqrt (q : ℝ) * Real.sqrt (1 - 2 * d ^ 2) ≤ 1 := by
        have hdiv := mul_le_mul_of_nonneg_left hobs1 (inv_nonneg.mpr hq_pos.le)
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        calc Real.sqrt (q : ℝ) * Real.sqrt (1 - 2 * d ^ 2)
            = (q : ℝ)⁻¹ * ((q : ℝ) * Real.sqrt (q : ℝ) * Real.sqrt (1 - 2 * d ^ 2)) := by
                field_simp [hq_ne]
          _ ≤ (q : ℝ)⁻¹ * (q : ℝ) := hdiv
          _ = 1 := inv_mul_cancel₀ hq_ne
      have hsq_le : (Real.sqrt (q : ℝ) * Real.sqrt (1 - 2 * d ^ 2)) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hsqq_pos.le (Real.sqrt_nonneg _)) hobs2 2
      have hq_mul : (q : ℝ) * (1 - 2 * d ^ 2) ≤ 1 := by
        have h1' : (Real.sqrt (q : ℝ) * Real.sqrt (1 - 2 * d ^ 2)) ^ 2 =
            (q : ℝ) * (1 - 2 * d ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hq_pos.le, Real.sq_sqrt (by linarith)]
        linarith
      have hstrong : 1 - 1 / (q : ℝ) ≤ 2 * d ^ 2 := by
        have hdiv := mul_le_mul_of_nonneg_left hq_mul (inv_nonneg.mpr hq_pos.le)
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        have hle : 1 - 2 * d ^ 2 ≤ 1 / (q : ℝ) := by
          calc 1 - 2 * d ^ 2
              = (q : ℝ)⁻¹ * ((q : ℝ) * (1 - 2 * d ^ 2)) := by field_simp [hq_ne]
            _ ≤ (q : ℝ)⁻¹ * 1 := hdiv
            _ = 1 / (q : ℝ) := by rw [mul_one, one_div]
        linarith
      have hsqq_le_q : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        nlinarith [Real.sq_sqrt hq_pos.le, hq_ge_one, hsqq_pos]
      have hinv_le : 1 / (q : ℝ) ≤ 1 / Real.sqrt (q : ℝ) :=
        one_div_le_one_div_of_le hsqq_pos hsqq_le_q
      linarith
    · rcases hcommon with ⟨v, hv_ne, hv_tr, hvB, hvC⟩
      exact common_traceless_distance_bound (1 : Matrix (Idx q) (Idx q) ℂ) (U q) B C
        h1 hU hcorr hd1 hdU hv_ne hv_tr hvB hvC

end HelperDistance
