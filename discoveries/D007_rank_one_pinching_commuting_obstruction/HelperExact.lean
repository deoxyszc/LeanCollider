import HelperLift
import HelperNorm

namespace HelperExact

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperGram HelperUnitary HelperLift HelperNorm

/-! ### Absorption identities relating centered and raw pinching operators -/

lemma centered_mul_centered
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    centered A * centered B = pinchOp A * pinchOp B - depol := by
  calc
    centered A * centered B
        = (pinchOp A - depol) * (pinchOp B - depol) := rfl
    _ = pinchOp A * pinchOp B - pinchOp A * depol -
        (depol * pinchOp B - depol * depol) := by
          rw [sub_mul, mul_sub, mul_sub]
    _ = pinchOp A * pinchOp B - depol - (depol - depol) := by
          rw [pinchOp_mul_depol A hA, depol_mul_pinchOp B hB, depol_mul_depol]
    _ = pinchOp A * pinchOp B - depol := by
          rw [sub_self, sub_zero]

lemma centered_commutator_eq_pinchOp_commutator
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    centered A * centered B - centered B * centered A =
      pinchOp A * pinchOp B - pinchOp B * pinchOp A := by
  rw [centered_mul_centered A B hA hB, centered_mul_centered B A hB hA]
  abel

/-! ### Exact operator norms for the prime family `(1, U q)` -/

theorem exact_norms_centered_one_U (q : ℕ) [Fact q.Prime] :
    ‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q)‖ = 1 / Real.sqrt (q : ℝ) ∧
    ‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) -
      centered (U q) * centered (1 : Matrix (Idx q) (Idx q) ℂ)‖ =
        Real.sqrt ((q : ℝ) - 1) / (q : ℝ) := by
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.one_lt
  have ht0 : 0 < (1 : ℝ) / (q : ℝ) := div_pos one_pos hq_pos
  have ht1 : (1 : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr hq_gt_one
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
  obtain ⟨hT_ne, hT_sq⟩ := centered_one_U_one_ne_zero_and_sq q
  obtain ⟨hprod, hcomm⟩ :=
    norm_mul_and_commutator_of_projections
      (centered_isSelfAdjoint (1 : Matrix (Idx q) (Idx q) ℂ))
      (centered_isSelfAdjoint (U q))
      (centered_mul_self (1 : Matrix (Idx q) (Idx q) ℂ) hI)
      (centered_mul_self (U q) hU)
      ht0 ht1 hT_ne hT_sq
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hprod
  have hval : (1 : ℝ) / (q : ℝ) * (1 - 1 / (q : ℝ)) = ((q : ℝ) - 1) / (q : ℝ) ^ 2 := by
    field_simp [ne_of_gt hq_pos]
  rw [hval, Real.sqrt_div (by linarith), Real.sqrt_sq hq_pos.le] at hcomm
  exact ⟨hprod, hcomm⟩

theorem norm_centered_one_mul_U (q : ℕ) [Fact q.Prime] :
    ‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q)‖ = 1 / Real.sqrt (q : ℝ) :=
  (exact_norms_centered_one_U q).1

theorem norm_pinchOp_one_mul_U_sub_depol (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - depol‖ = 1 / Real.sqrt (q : ℝ) := by
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
  rw [← centered_mul_centered 1 (U q) hI hU]
  exact norm_centered_one_mul_U q

theorem norm_pinchOp_commutator_one_U (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) -
      pinchOp (U q) * pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)‖ =
        Real.sqrt ((q : ℝ) - 1) / (q : ℝ) := by
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
  rw [← centered_commutator_eq_pinchOp_commutator 1 (U q) hI hU]
  exact (exact_norms_centered_one_U q).2

end HelperExact
