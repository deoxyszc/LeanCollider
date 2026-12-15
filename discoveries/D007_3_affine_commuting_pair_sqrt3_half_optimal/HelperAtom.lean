import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace HelperAtom

open scoped BigOperators Matrix InnerProductSpace

/-! ### Complex & Matrix helpers -/

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Atoms and rank-one pinching operator on `EuclideanSpace ℂ (ι × ι)` -/

/-- The `i`-th rank-one atom `a_i(k, l) = A k i * conj (A l i)` in Hilbert-Schmidt space
`EuclideanSpace ℂ (ι × ι)`. -/
noncomputable def atom {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i : ι) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι => A p.1 i * star (A p.2 i))

@[simp]
lemma atom_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i k l : ι) :
    atom A i (k, l) = A k i * star (A l i) := rfl

/-- The rank-one pinching / conditional expectation operator `E_A = ∑ i, |a_i⟩⟨a_i|`
as a continuous linear operator on `EuclideanSpace ℂ (ι × ι)`. -/
noncomputable def pinchOp {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  ∑ i : ι, (innerSL ℂ (atom A i)).smulRight (atom A i)

lemma pinchOp_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A x = ∑ i : ι, ⟪atom A i, x⟫_ℂ • atom A i := by
  simp [pinchOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-! ### Cross inner product and orthonormality of atoms -/

/-- Cross inner product of two atoms: `⟪a_i, b_j⟫ = ‖(Aᴴ * B) i j‖ ^ 2`. -/
theorem inner_atom_atom {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (i j : ι) :
    ⟪atom A i, atom B j⟫_ℂ = ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (∑ k : ι, star (A k i) * B k j) = (Aᴴ * B) i j := by
    rw [Matrix.mul_apply]
    rfl
  have h2 : (∑ l : ι, A l i * star (B l j)) = star ((Aᴴ * B) i j) := by
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, star_sum, star_mul, mul_comm]
  rw [← mul_star_eq_norm_sq, ← h2, ← h1, Finset.sum_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [atom]
  ring

lemma inner_atom_atom_symm {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (i j : ι) :
    ⟪atom B j, atom A i⟫_ℂ = ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_atom_atom]
  have h : (Bᴴ * A) j i = star ((Aᴴ * B) i j) := by
    have hconj : (Aᴴ * B)ᴴ = Bᴴ * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← hconj, Matrix.conjTranspose_apply]
  rw [h, norm_star]

/-- Orthonormality inner-product formula for atoms of a unitary matrix `A`. -/
theorem inner_atom_self_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i j : ι) :
    ⟪atom A i, atom A j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_atom_atom, hA]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

lemma norm_atom_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ‖atom A i‖ ^ 2 = 1 := by
  have h := inner_atom_self_eq_ite A hA i i
  simp only [↓reduceIte] at h
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (atom A i), h, RCLike.re_to_complex, Complex.one_re]

lemma norm_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ‖atom A i‖ = 1 := by
  have hsq := norm_atom_sq A hA i
  nlinarith [norm_nonneg (atom A i)]

theorem orthonormal_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    Orthonormal ℂ (atom A) := by
  rw [orthonormal_iff_ite]
  intro i j
  exact inner_atom_self_eq_ite A hA i j

/-! ### Action of `pinchOp` on atoms and general vectors -/

lemma pinchOp_apply_atom_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    pinchOp A (atom A i) = atom A i := by
  rw [pinchOp_apply]
  have hterm : ∀ j : ι, ⟪atom A j, atom A i⟫_ℂ • atom A j =
      if j = i then atom A j else 0 := by
    intro j
    rw [inner_atom_self_eq_ite A hA j i]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

lemma pinchOp_apply_atom {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (i : ι) :
    pinchOp B (atom A i) =
      ∑ j : ι, ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) • atom B j := by
  rw [pinchOp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_atom_atom_symm A B i j]

lemma pinchOp_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A (pinchOp A x) = pinchOp A x := by
  rw [pinchOp_apply A x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, pinchOp_apply_atom_self A hA i]

lemma inner_pinchOp_left {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪pinchOp A x, y⟫_ℂ = ∑ i : ι, star ⟪atom A i, x⟫_ℂ * ⟪atom A i, y⟫_ℂ := by
  rw [pinchOp_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left]
  simp

lemma inner_pinchOp_right {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪x, pinchOp A y⟫_ℂ = ∑ i : ι, ⟪x, atom A i⟫_ℂ * ⟪atom A i, y⟫_ℂ := by
  rw [pinchOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, mul_comm]

lemma inner_pinchOp_symm {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪pinchOp A x, y⟫_ℂ = ⟪x, pinchOp A y⟫_ℂ := by
  rw [inner_pinchOp_left, inner_pinchOp_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (atom A i) x]
  simp

lemma pinchOp_isSymmetric {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) :
    (pinchOp A : EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] EuclideanSpace ℂ (ι × ι)).IsSymmetric := by
  intro x y
  exact inner_pinchOp_symm A x y

/-! ### Main atom-collision identity -/

/-- Exact squared norm of `(E_A - E_B) a_i` for unitary matrices `A, B`:
`‖(E_A - E_B) a_i‖² = 1 - ∑ j, ‖(Aᴴ * B) i j‖⁴`. -/
theorem norm_sub_pinchOp_atom_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (i : ι) :
    ‖(pinchOp A - pinchOp B) (atom A i)‖ ^ 2 =
      1 - ∑ j : ι, ‖(Aᴴ * B) i j‖ ^ 4 := by
  have hsub : (pinchOp A - pinchOp B) (atom A i) = atom A i - pinchOp B (atom A i) := by
    rw [sub_apply, pinchOp_apply_atom_self A hA i]
  rw [hsub]
  have h_inner_xy : ⟪atom A i, pinchOp B (atom A i)⟫_ℂ =
      ((∑ j : ι, ‖(Aᴴ * B) i j‖ ^ 4 : ℝ) : ℂ) := by
    rw [inner_pinchOp_right]
    have hterm : ∀ j : ι, ⟪atom A i, atom B j⟫_ℂ * ⟪atom B j, atom A i⟫_ℂ =
        ((‖(Aᴴ * B) i j‖ ^ 4 : ℝ) : ℂ) := by
      intro j
      rw [inner_atom_atom A B i j, inner_atom_atom_symm A B i j]
      push_cast
      ring
    simp_rw [hterm]
    push_cast
    rfl
  have h_norm_y_sq : ‖pinchOp B (atom A i)‖ ^ 2 = ∑ j : ι, ‖(Aᴴ * B) i j‖ ^ 4 := by
    have h_yy : ⟪pinchOp B (atom A i), pinchOp B (atom A i)⟫_ℂ =
        ((∑ j : ι, ‖(Aᴴ * B) i j‖ ^ 4 : ℝ) : ℂ) := by
      rw [inner_pinchOp_symm B (atom A i) (pinchOp B (atom A i)),
        pinchOp_idem B hB (atom A i), h_inner_xy]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (pinchOp B (atom A i)), h_yy,
      RCLike.re_to_complex, Complex.ofReal_re]
  have h_re_xy : RCLike.re ⟪atom A i, pinchOp B (atom A i)⟫_ℂ =
      ∑ j : ι, ‖(Aᴴ * B) i j‖ ^ 4 := by
    rw [h_inner_xy, RCLike.re_to_complex, Complex.ofReal_re]
  rw [norm_sub_sq (𝕜 := ℂ), norm_atom_sq A hA i, h_re_xy, h_norm_y_sq]
  ring

/-- Operator-norm bound on `E_A - E_B` directly implies the row-wise collision lower bound
`1 - d² ≤ ∑ j, ‖(Aᴴ * B) i j‖⁴` required by `HelperFlat`. -/
theorem collision_sum_ge_of_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {d : ℝ}
    (hd : ‖pinchOp A - pinchOp B‖ ≤ d) (i : ι) :
    1 - d ^ 2 ≤ ∑ j : ι, ‖(Aᴴ * B) i j‖ ^ 4 := by
  have h1 : ‖(pinchOp A - pinchOp B) (atom A i)‖ ≤ d := by
    calc
      ‖(pinchOp A - pinchOp B) (atom A i)‖
          ≤ ‖pinchOp A - pinchOp B‖ * ‖atom A i‖ :=
            ContinuousLinearMap.le_opNorm (pinchOp A - pinchOp B) (atom A i)
      _ = ‖pinchOp A - pinchOp B‖ := by rw [norm_atom A hA i, mul_one]
      _ ≤ d := hd
  have h2 : ‖(pinchOp A - pinchOp B) (atom A i)‖ ^ 2 ≤ d ^ 2 := by
    nlinarith [norm_nonneg ((pinchOp A - pinchOp B) (atom A i))]
  rw [norm_sub_pinchOp_atom_sq A B hA hB i] at h2
  linarith

end HelperAtom
