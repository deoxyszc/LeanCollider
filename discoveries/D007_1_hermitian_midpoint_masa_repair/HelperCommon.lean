import HelperAtom
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace HelperCommon

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom

/-! ### Identity matrix vector in Hilbert-Schmidt space -/

/-- The identity matrix viewed as a vector in Hilbert-Schmidt space `EuclideanSpace ℂ (ι × ι)`. -/
noncomputable def idVec {ι : Type*} [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι => if p.1 = p.2 then (1 : ℂ) else 0)

@[simp]
lemma idVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (k l : ι) :
    (idVec : EuclideanSpace ℂ (ι × ι)) (k, l) = if k = l then (1 : ℂ) else 0 := rfl

/-- For any unitary matrix `A`, the rank-one atoms sum to the identity vector `idVec`. -/
theorem sum_atom_eq_idVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    ∑ i : ι, atom A i = idVec := by
  have hA_right : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  ext ⟨k, l⟩
  have hsum : (∑ i : ι, atom A i) (k, l) = ∑ i : ι, atom A i (k, l) := by
    simp [WithLp.ofLp_sum]
  rw [hsum, idVec_apply]
  have hmul : (∑ i : ι, atom A i (k, l)) = (A * Aᴴ) k l := by
    simp [atom_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hmul, hA_right, Matrix.one_apply]

/-- Inner product of `idVec` with any atom of a unitary matrix `A` is `1`. -/
lemma inner_idVec_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ⟪(idVec : EuclideanSpace ℂ (ι × ι)), atom A i⟫_ℂ = 1 := by
  rw [← sum_atom_eq_idVec A hA, sum_inner]
  have hterm : ∀ j : ι, ⟪atom A j, atom A i⟫_ℂ = if j = i then (1 : ℂ) else 0 := fun j =>
    inner_atom_self_eq_ite A hA j i
  simp_rw [hterm]
  simp

/-- Inner product of any atom of a unitary matrix `A` with `idVec` is `1`. -/
lemma inner_atom_idVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ⟪atom A i, (idVec : EuclideanSpace ℂ (ι × ι))⟫_ℂ = 1 := by
  rw [← inner_conj_symm, inner_idVec_atom A hA i, map_one]

/-- Squared Hilbert-Schmidt norm of `idVec` is `Fintype.card ι`. -/
lemma inner_idVec_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ⟪(idVec : EuclideanSpace ℂ (ι × ι)), idVec⟫_ℂ = (Fintype.card ι : ℂ) := by
  have h1 : (1 : Matrix ι ι ℂ)ᴴ * (1 : Matrix ι ι ℂ) = 1 := by simp
  have hterm : ∀ i : ι, ⟪atom (1 : Matrix ι ι ℂ) i, idVec⟫_ℂ = 1 := fun i =>
    inner_atom_idVec (1 : Matrix ι ι ℂ) h1 i
  calc
    ⟪(idVec : EuclideanSpace ℂ (ι × ι)), idVec⟫_ℂ
        = ⟪∑ i : ι, atom (1 : Matrix ι ι ℂ) i, idVec⟫_ℂ :=
          congrArg (fun v => ⟪v, (idVec : EuclideanSpace ℂ (ι × ι))⟫_ℂ)
            (sum_atom_eq_idVec (1 : Matrix ι ι ℂ) h1).symm
    _ = ∑ i : ι, ⟪atom (1 : Matrix ι ι ℂ) i, idVec⟫_ℂ := by
          rw [sum_inner]
    _ = ∑ _i : ι, (1 : ℂ) := by
          simp_rw [hterm]
    _ = (Fintype.card ι : ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Every unitary pinching operator fixes `idVec`. -/
theorem pinchOp_idVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    pinchOp A idVec = idVec := by
  rw [← sum_atom_eq_idVec A hA, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact pinchOp_apply_atom_self A hA i

/-- Unitary pinching preserves the trace functional `⟪idVec, ·⟫`. -/
lemma inner_idVec_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ (ι × ι)) :
    ⟪idVec, pinchOp A x⟫_ℂ = ⟪idVec, x⟫_ℂ := by
  rw [← inner_pinchOp_symm, pinchOp_idVec A hA]

/-! ### Commuting pinching dichotomy: flatness vs. common traceless fixed vector -/

/-- Dichotomy for commuting rank-one pinching operators on a finite nonempty dimension `n`:
either the transition matrix `Bᴴ * C` is flat (`‖(Bᴴ * C) i j‖ = 1 / √n` for all `i, j`),
or there exists a nonzero traceless Hilbert-Schmidt vector `z` fixed by both `pinchOp B`
and `pinchOp C`. -/
theorem commute_pinchOp_flat_or_exists_common_traceless
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B C : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (hcomm : Commute (pinchOp B) (pinchOp C)) :
    (∀ i j : ι, ‖(Bᴴ * C) i j‖ = 1 / Real.sqrt (Fintype.card ι : ℝ)) ∨
      ∃ z : EuclideanSpace ℂ (ι × ι),
        z ≠ 0 ∧ ⟪idVec, z⟫_ℂ = 0 ∧ pinchOp B z = z ∧ pinchOp C z = z := by
  let nC : ℂ := (Fintype.card ι : ℂ)
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hnC_ne : nC ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
  let z : ι → EuclideanSpace ℂ (ι × ι) :=
    fun j => pinchOp B (atom C j) - nC⁻¹ • idVec
  by_cases hex : ∃ j : ι, z j ≠ 0
  · rcases hex with ⟨j, hzj⟩
    right
    refine ⟨z j, hzj, ?_, ?_, ?_⟩
    · -- Traceless: `⟪idVec, z j⟫ = 0`
      simp only [z, inner_sub_right, inner_smul_right]
      rw [inner_idVec_pinchOp B hB (atom C j), inner_idVec_atom C hC j,
        inner_idVec_self, inv_mul_cancel₀ hnC_ne, sub_self]
    · -- Fixed by `pinchOp B`
      simp only [z, map_sub, map_smul]
      rw [pinchOp_idem B hB (atom C j), pinchOp_idVec B hB]
    · -- Fixed by `pinchOp C`
      simp only [z, map_sub, map_smul]
      have hBC_apply : pinchOp C (pinchOp B (atom C j)) = pinchOp B (pinchOp C (atom C j)) := by
        have h := congrArg (fun T => T (atom C j)) hcomm.eq
        change pinchOp B (pinchOp C (atom C j)) = pinchOp C (pinchOp B (atom C j)) at h
        exact h.symm
      rw [hBC_apply, pinchOp_apply_atom_self C hC j, pinchOp_idVec C hC]
  · have hzero : ∀ j : ι, z j = 0 := fun j => by_contra fun hne => hex ⟨j, hne⟩
    left
    intro i j
    have hz0 : pinchOp B (atom C j) = nC⁻¹ • idVec := sub_eq_zero.mp (hzero j)
    have hinner : ⟪atom B i, pinchOp B (atom C j)⟫_ℂ = ⟪atom B i, nC⁻¹ • idVec⟫_ℂ :=
      congrArg (fun v => ⟪atom B i, v⟫_ℂ) hz0
    have hlhs : ⟪atom B i, pinchOp B (atom C j)⟫_ℂ = ((‖(Bᴴ * C) i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_pinchOp_symm, pinchOp_apply_atom_self B hB i, inner_atom_atom B C i j]
    have hrhs : ⟪atom B i, nC⁻¹ • idVec⟫_ℂ = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [inner_smul_right, inner_atom_idVec B hB i, mul_one]
      simp [nC]
    rw [hlhs, hrhs] at hinner
    have hsq : ‖(Bᴴ * C) i j‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ :=
      Complex.ofReal_injective hinner
    have hsqrt_sq : (1 / Real.sqrt (Fintype.card ι : ℝ)) ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div]
    have hnonneg1 : 0 ≤ ‖(Bᴴ * C) i j‖ := norm_nonneg _
    have hnonneg2 : 0 ≤ 1 / Real.sqrt (Fintype.card ι : ℝ) :=
      div_nonneg zero_le_one (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (‖(Bᴴ * C) i j‖ - 1 / Real.sqrt (Fintype.card ι : ℝ)), hsq, hsqrt_sq]

end HelperCommon
