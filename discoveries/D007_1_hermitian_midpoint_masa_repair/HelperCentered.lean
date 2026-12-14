import HelperCommon

namespace HelperCentered

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon

/-! ### Depolarizing and centered pinching operators on Hilbert-Schmidt space -/

/-- The depolarizing (trace-projection) operator `depol z = (⟪idVec, z⟫ / n) • idVec`
as a continuous linear operator on `EuclideanSpace ℂ (ι × ι)`. -/
noncomputable def depol {ι : Type*} [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  ((Fintype.card ι : ℂ)⁻¹) •
    (innerSL ℂ (idVec : EuclideanSpace ℂ (ι × ι))).smulRight idVec

@[simp]
lemma depol_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : EuclideanSpace ℂ (ι × ι)) :
    depol z = (⟪(idVec : EuclideanSpace ℂ (ι × ι)), z⟫_ℂ / (Fintype.card ι : ℂ)) • idVec := by
  simp [depol, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul, div_eq_inv_mul]

/-- The centered pinching operator `centered A = pinchOp A - depol`
as a continuous linear operator on `EuclideanSpace ℂ (ι × ι)`. -/
noncomputable def centered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  pinchOp A - depol

@[simp]
lemma centered_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : EuclideanSpace ℂ (ι × ι)) :
    centered A z = pinchOp A z - depol z := rfl

/-! ### Self-adjointness -/

lemma pinchOp_isSelfAdjoint {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) :
    IsSelfAdjoint (pinchOp A) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact pinchOp_isSymmetric A x y

lemma inner_depol_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪depol x, y⟫_ℂ = ⟪x, depol y⟫_ℂ := by
  rw [depol_apply, depol_apply, inner_smul_left, inner_smul_right,
    map_div₀, map_natCast, inner_conj_symm]
  ring

lemma depol_isSelfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsSelfAdjoint (depol (ι := ι)) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_depol_symm x y

theorem centered_isSelfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    IsSelfAdjoint (centered A) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, centered_apply, centered_apply,
    inner_sub_left, inner_sub_right]
  exact congrArg₂ (· - ·) (pinchOp_isSymmetric A x y) (inner_depol_symm x y)

/-! ### Idempotence and absorption identities -/

lemma pinchOp_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    pinchOp A * pinchOp A = pinchOp A := by
  refine ContinuousLinearMap.ext fun z => ?_
  exact pinchOp_idem A hA z

theorem depol_mul_depol {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    (depol (ι := ι)) * depol = depol := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  refine ContinuousLinearMap.ext fun z => ?_
  change depol (depol z) = depol z
  rw [depol_apply (depol z), depol_apply z, inner_smul_right, inner_idVec_self,
    div_mul_cancel₀ _ hn]

theorem pinchOp_mul_depol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    pinchOp A * depol = depol := by
  refine ContinuousLinearMap.ext fun z => ?_
  change pinchOp A (depol z) = depol z
  rw [depol_apply, map_smul, pinchOp_idVec A hA]

theorem depol_mul_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    depol * pinchOp A = depol := by
  refine ContinuousLinearMap.ext fun z => ?_
  change depol (pinchOp A z) = depol z
  rw [depol_apply, depol_apply, inner_idVec_pinchOp A hA z]

theorem centered_mul_depol {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    centered A * depol = 0 := by
  calc centered A * depol
      = (pinchOp A - depol) * depol := rfl
    _ = pinchOp A * depol - depol * depol := sub_mul _ _ _
    _ = depol - depol := by rw [pinchOp_mul_depol A hA, depol_mul_depol]
    _ = 0 := sub_self _

theorem depol_mul_centered {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    depol * centered A = 0 := by
  calc depol * centered A
      = depol * (pinchOp A - depol) := rfl
    _ = depol * pinchOp A - depol * depol := mul_sub _ _ _
    _ = depol - depol := by rw [depol_mul_pinchOp A hA, depol_mul_depol]
    _ = 0 := sub_self _

theorem centered_mul_self {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    centered A * centered A = centered A := by
  calc centered A * centered A
      = (pinchOp A - depol) * (pinchOp A - depol) := rfl
    _ = pinchOp A * pinchOp A - pinchOp A * depol - (depol * pinchOp A - depol * depol) := by
        rw [sub_mul, mul_sub, mul_sub]
    _ = pinchOp A - depol - (depol - depol) := by
        rw [pinchOp_mul_self A hA, pinchOp_mul_depol A hA,
          depol_mul_pinchOp A hA, depol_mul_depol]
    _ = pinchOp A - depol := by rw [sub_self, sub_zero]
    _ = centered A := rfl

end HelperCentered
