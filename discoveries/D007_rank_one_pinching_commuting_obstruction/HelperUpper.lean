import HelperCentered

namespace HelperUpper

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered

/-- Reflection `(2 : ℂ) • pinchOp A - 1` is isometric for any unitary matrix `A`. -/
lemma norm_two_smul_pinchOp_sub_one_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1)
    (x : EuclideanSpace ℂ (ι × ι)) :
    ‖((2 : ℂ) • pinchOp A - 1) x‖ = ‖x‖ := by
  have hsq : ‖((2 : ℂ) • pinchOp A - 1) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ]
    have hsymm : ⟪((2 : ℂ) • pinchOp A - 1) x, ((2 : ℂ) • pinchOp A - 1) x⟫_ℂ =
        ⟪x, ((2 : ℂ) • pinchOp A - 1) (((2 : ℂ) • pinchOp A - 1) x)⟫_ℂ := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofNat]
      rw [inner_pinchOp_symm A x (pinchOp A x), inner_pinchOp_symm A x x]
    have hinv : ((2 : ℂ) • pinchOp A - 1) (((2 : ℂ) • pinchOp A - 1) x) = x := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, pinchOp_idem A hA]
      module
    rw [hsymm, hinv, inner_self_eq_norm_sq (𝕜 := ℂ) x]
  nlinarith [norm_nonneg (((2 : ℂ) • pinchOp A - 1) x), norm_nonneg x]

/-- Operator norm of the reflection `(2 : ℂ) • pinchOp A - 1` is at most `1`. -/
lemma norm_two_smul_pinchOp_sub_one_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    ‖(2 : ℂ) • pinchOp A - 1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, norm_two_smul_pinchOp_sub_one_apply A hA x]

/-- Universal operator-norm upper bound for the difference of two rank-one pinching operators
of unitary matrices on any nonempty finite index type `ι`: `‖pinchOp A - pinchOp B‖ ≤ 1`. -/
theorem norm_pinchOp_sub_pinchOp_le_one
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ‖pinchOp A - pinchOp B‖ ≤ 1 := by
  have hid : (2 : ℂ) • (pinchOp A - pinchOp B) =
      ((2 : ℂ) • pinchOp A - 1) - ((2 : ℂ) • pinchOp B - 1) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [sub_apply, smul_apply, one_apply_eq_self]
    module
  have h2 : ‖(2 : ℂ) • (pinchOp A - pinchOp B)‖ ≤ 2 := by
    calc
      ‖(2 : ℂ) • (pinchOp A - pinchOp B)‖
          = ‖((2 : ℂ) • pinchOp A - 1) - ((2 : ℂ) • pinchOp B - 1)‖ := by rw [hid]
      _ ≤ ‖(2 : ℂ) • pinchOp A - 1‖ + ‖(2 : ℂ) • pinchOp B - 1‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_two_smul_pinchOp_sub_one_le A hA)
          (norm_two_smul_pinchOp_sub_one_le B hB)
      _ = 2 := by norm_num
  rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h2
  linarith

end HelperUpper
