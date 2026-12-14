import HelperCentered
import HelperAngle

namespace HelperCommonDistance

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperAngle

/-- If `X` and `Y` are unitary matrices on a nonempty finite index type `ι` with
`‖centered X * centered Y‖ ≤ ρ`, `‖pinchOp X - pinchOp B‖ ≤ d`, `‖pinchOp Y - pinchOp C‖ ≤ d`,
and `v` is a nonzero traceless vector fixed by both `pinchOp B` and `pinchOp C`
(the right branch of `commute_pinchOp_flat_or_exists_common_traceless`),
then `1 - ρ ≤ 2 * d ^ 2`. -/
theorem common_traceless_distance_bound
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X Y B C : Matrix ι ι ℂ)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    {ρ d : ℝ}
    (hXY : ‖centered X * centered Y‖ ≤ ρ)
    (hdX : ‖pinchOp X - pinchOp B‖ ≤ d)
    (hdY : ‖pinchOp Y - pinchOp C‖ ≤ d)
    {v : EuclideanSpace ℂ (ι × ι)}
    (hv_ne : v ≠ 0)
    (hv_tr : ⟪(idVec : EuclideanSpace ℂ (ι × ι)), v⟫_ℂ = 0)
    (hvB : pinchOp B v = v)
    (hvC : pinchOp C v = v) :
    1 - ρ ≤ 2 * d ^ 2 := by
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_norm_ne : ‖v‖ ≠ 0 := ne_of_gt hv_norm_pos
  let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
  let z : EuclideanSpace ℂ (ι × ι) := c • v
  have hz_norm : ‖z‖ = 1 := by
    change ‖c • v‖ = 1
    rw [norm_smul]
    have hc_norm : ‖c‖ = ‖v‖⁻¹ := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le)]
    rw [hc_norm, inv_mul_cancel₀ hv_norm_ne]
  have hz_depol : depol z = 0 := by
    rw [depol_apply]
    have hz_tr : ⟪(idVec : EuclideanSpace ℂ (ι × ι)), z⟫_ℂ = 0 := by
      change ⟪(idVec : EuclideanSpace ℂ (ι × ι)), c • v⟫_ℂ = 0
      rw [inner_smul_right, hv_tr, mul_zero]
    rw [hz_tr, zero_div, zero_smul]
  have hzB : pinchOp B z = z := by
    change pinchOp B (c • v) = c • v
    rw [map_smul, hvB]
  have hzC : pinchOp C z = z := by
    change pinchOp C (c • v) = c • v
    rw [map_smul, hvC]
  have hzX : ‖z - centered X z‖ ≤ d := by
    have h_eq : z - centered X z = -(pinchOp X - pinchOp B) z := by
      rw [centered_apply, hz_depol, sub_zero]
      nth_rw 1 [← hzB]
      rw [sub_apply, neg_sub]
    calc ‖z - centered X z‖
        = ‖-(pinchOp X - pinchOp B) z‖ := by rw [h_eq]
      _ = ‖(pinchOp X - pinchOp B) z‖ := norm_neg _
      _ ≤ ‖pinchOp X - pinchOp B‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ = ‖pinchOp X - pinchOp B‖ := by rw [hz_norm, mul_one]
      _ ≤ d := hdX
  have hzY : ‖z - centered Y z‖ ≤ d := by
    have h_eq : z - centered Y z = -(pinchOp Y - pinchOp C) z := by
      rw [centered_apply, hz_depol, sub_zero]
      nth_rw 1 [← hzC]
      rw [sub_apply, neg_sub]
    calc ‖z - centered Y z‖
        = ‖-(pinchOp Y - pinchOp C) z‖ := by rw [h_eq]
      _ = ‖(pinchOp Y - pinchOp C) z‖ := norm_neg _
      _ ≤ ‖pinchOp Y - pinchOp C‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ = ‖pinchOp Y - pinchOp C‖ := by rw [hz_norm, mul_one]
      _ ≤ d := hdY
  exact angle_bound_of_projections
    (centered_isSelfAdjoint X) (centered_isSelfAdjoint Y)
    (centered_mul_self X hX) (centered_mul_self Y hY)
    hXY hz_norm hzX hzY

end HelperCommonDistance
