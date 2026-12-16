import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace HelperMidpoint

open scoped BigOperators Matrix InnerProductSpace

/-! ### Section 0: Core Definitions and Elementary Helpers -/

/-- Unnormalized squared Frobenius norm `‖X‖_F² = ∑ i j, ‖X i j‖²`. -/
noncomputable def frobNormSq {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖X i j‖ ^ 2

/-- A matrix `P` is a monomial unitary if it is a permutation matrix multiplied on the right
by a diagonal matrix of unit-modulus phases. -/
def IsMonomialUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : Prop :=
  ∃ (σ : Equiv.Perm ι) (φ : ι → ℂ),
    (∀ j : ι, ‖φ j‖ = 1) ∧ ∀ i j : ι, P i j = if i = σ j then φ j else 0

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

/-- Two-sided Hilbert-Schmidt operator-norm repair distance
`max ‖E_I - E_D‖ ‖E_U - E_G‖`. -/
noncomputable def repairDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U D G : Matrix ι ι ℂ) : ℝ :=
  max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp D‖ ‖pinchOp U - pinchOp G‖

lemma pinchOp_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A x = ∑ i : ι, ⟪atom A i, x⟫_ℂ • atom A i := by
  simp [pinchOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg ha0 hs0]

lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) : A * Aᴴ = 1 :=
  mul_eq_one_comm.mp hA

lemma isMonomialUnitary_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : IsMonomialUnitary P) : Pᴴ * P = 1 := by
  obtain ⟨σ, φ, hφ, hPeq⟩ := hP
  ext k l
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ k)]
  · rw [Matrix.conjTranspose_apply, hPeq (σ k) k, hPeq (σ k) l]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, Matrix.one_apply_eq]
      rw [star_mul_eq_norm_sq, hφ k]
      norm_num
    · have hne : σ k ≠ σ l := fun h => hkl (σ.injective h)
      simp [hne, Matrix.one_apply_ne hkl]
  · intro i _ hi
    rw [Matrix.conjTranspose_apply, hPeq i k]
    simp [hi]
  · intro hmem
    exact absurd (Finset.mem_univ (σ k)) hmem

private lemma sum_norm_sq_col_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (j : ι) :
    ∑ i : ι, ‖A i j‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h1 : ∀ i : ι, ((‖A i j‖ ^ 2 : ℝ) : ℂ) = star (A i j) * A i j := fun i =>
    (star_mul_eq_norm_sq _).symm
  simp_rw [h1]
  have hjj : (Aᴴ * A) j j = (1 : Matrix ι ι ℂ) j j := congrFun (congrFun hA j) j
  calc
    ∑ i : ι, star (A i j) * A i j = (Aᴴ * A) j j := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = 1 := by simpa using hjj

private lemma sum_norm_sq_row_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ∑ j : ι, ‖A i j‖ ^ 2 = 1 := by
  have hA' : A * Aᴴ = 1 := unitary_mul_conjTranspose A hA
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h1 : ∀ j : ι, ((‖A i j‖ ^ 2 : ℝ) : ℂ) = A i j * star (A i j) := fun j =>
    (mul_star_eq_norm_sq _).symm
  simp_rw [h1]
  have hii : (A * Aᴴ) i i = (1 : Matrix ι ι ℂ) i i := congrFun (congrFun hA' i) i
  calc
    ∑ j : ι, A i j * star (A i j) = (A * Aᴴ) i i := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = 1 := by simpa using hii

private lemma sum_norm_sq_mulVec_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (v : ι → ℂ) :
    ∑ i : ι, ‖(A.mulVec v) i‖ ^ 2 = ∑ j : ι, ‖v j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  have h1 : ∀ i : ι, ((‖(A.mulVec v) i‖ ^ 2 : ℝ) : ℂ) =
      star ((A.mulVec v) i) * (A.mulVec v) i := fun i => (star_mul_eq_norm_sq _).symm
  have h2 : ∀ j : ι, ((‖v j‖ ^ 2 : ℝ) : ℂ) = star (v j) * v j := fun j =>
    (star_mul_eq_norm_sq _).symm
  simp_rw [h1, h2]
  calc
    ∑ i : ι, star ((A.mulVec v) i) * (A.mulVec v) i
        = ∑ i : ι, (∑ j : ι, star (A i j) * star (v j)) * (∑ l : ι, A i l * v l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.mulVec, dotProduct, star_sum, star_mul, mul_comm]
    _ = ∑ i : ι, ∑ j : ι, ∑ l : ι, star (v j) * v l * (star (A i j) * A i l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
    _ = ∑ j : ι, ∑ l : ι, star (v j) * v l * (∑ i : ι, star (A i j) * A i l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ j : ι, ∑ l : ι, star (v j) * v l * (1 : Matrix ι ι ℂ) j l := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          have hjl : (Aᴴ * A) j l = (1 : Matrix ι ι ℂ) j l := congrFun (congrFun hA j) l
          rw [← hjl]
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = ∑ j : ι, star (v j) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj
            simp [Matrix.one_apply_ne (Ne.symm hlj)]
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem

private lemma frobNormSq_eq_re_trace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobNormSq A = (Matrix.trace (Aᴴ * A)).re := by
  have h : ((frobNormSq A : ℝ) : ℂ) = Matrix.trace (Aᴴ * A) := by
    dsimp [frobNormSq]
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, ← star_mul_eq_norm_sq]
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← h, Complex.ofReal_re]

private lemma frobNormSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobNormSq_conjTranspose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobNormSq Aᴴ = frobNormSq A := by
  dsimp [frobNormSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

private lemma frobNormSq_mul_left_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W X : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) :
    frobNormSq (W * X) = frobNormSq X := by
  dsimp [frobNormSq]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun i j => ‖X i j‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∀ i : ι, (W * X) i j = (W.mulVec (fun k => X k j)) i := fun _ => rfl
  simp_rw [hcol]
  exact sum_norm_sq_mulVec_unitary W hW (fun k => X k j)

private lemma frobNormSq_mul_right_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) :
    frobNormSq (X * W) = frobNormSq X := by
  have hW' : (Wᴴ)ᴴ * Wᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact unitary_mul_conjTranspose W hW
  calc
    frobNormSq (X * W) = frobNormSq (X * W)ᴴ := (frobNormSq_conjTranspose _).symm
    _ = frobNormSq (Wᴴ * Xᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = frobNormSq Xᴴ := frobNormSq_mul_left_unitary Wᴴ Xᴴ hW'
    _ = frobNormSq X := frobNormSq_conjTranspose X

private lemma frobNormSq_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) :
    frobNormSq W = (Fintype.card ι : ℝ) := by
  dsimp [frobNormSq]
  rw [Finset.sum_comm]
  have hcol : ∀ j : ι, ∑ i : ι, ‖W i j‖ ^ 2 = 1 := sum_norm_sq_col_unitary W hW
  simp_rw [hcol]
  simp

private lemma norm_add_three_sq_le (u v w : ℂ) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    linarith [norm_add_le (u + v) w, norm_add_le u v]
  have hsq : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 := by
    nlinarith [norm_nonneg (u + v + w), norm_nonneg u, norm_nonneg v, norm_nonneg w]
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]

private lemma norm_sub_sq_le_two (u v : ℂ) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have hsq : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    nlinarith [norm_nonneg (u - v), norm_nonneg u, norm_nonneg v]
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-! ### Atom Inner Products and 4th-Moment Collision Bounds -/

theorem inner_atom_atom {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (i j : ι) :
    ⟪atom A i, atom B j⟫_ℂ = ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (∑ k : ι, star (A k i) * B k j) = (Aᴴ * B) i j := by
    rw [Matrix.mul_apply]; rfl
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

private lemma inner_atom_self_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i j : ι) :
    ⟪atom A i, atom A j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_atom_atom, hA]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

private lemma norm_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ‖atom A i‖ = 1 := by
  have hsq : ‖atom A i‖ ^ 2 = 1 := by
    have h := inner_atom_self_eq_ite A hA i i
    simp only [↓reduceIte] at h
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (atom A i), h]
    simp
  nlinarith [norm_nonneg (atom A i)]

private lemma pinchOp_apply_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (k : ι) :
    pinchOp B (atom A k) = ∑ l : ι, ((‖(Aᴴ * B) k l‖ ^ 2 : ℝ) : ℂ) • atom B l := by
  rw [pinchOp_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_atom_atom]
  have hconj : (Bᴴ * A) l k = star ((Aᴴ * B) k l) := by
    have h := congrFun (congrFun
      (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] :
        (Aᴴ * B)ᴴ = Bᴴ * A) l) k
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hconj, norm_star]

private lemma pinchOp_apply_atom_self {ι : Type*} [Fintype ι] [DecidableEq ι]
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

private lemma pinchOp_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A (pinchOp A x) = pinchOp A x := by
  conv_lhs => rw [pinchOp_apply A x]
  rw [map_sum, pinchOp_apply A x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, pinchOp_apply_atom_self A hA k]

private lemma norm_sub_pinchOp_atom_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (k : ι) :
    ‖(pinchOp A - pinchOp B) (atom B k)‖ ^ 2 =
      1 - ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
  have hsub : (pinchOp A - pinchOp B) (atom B k) =
      pinchOp A (atom B k) - atom B k := by
    change pinchOp A (atom B k) - pinchOp B (atom B k) = _
    rw [pinchOp_apply_atom_self B hB k]
  rw [hsub]
  have hnorm_pA : ‖pinchOp A (atom B k)‖ ^ 2 = ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
    have hinner : ⟪pinchOp A (atom B k), pinchOp A (atom B k)⟫_ℂ =
        ∑ i : ι, ((‖(Aᴴ * B) i k‖ ^ 4 : ℝ) : ℂ) := by
      rw [pinchOp_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      have hterm : ∀ j : ι,
          ⟪⟪atom A i, atom B k⟫_ℂ • atom A i, ⟪atom A j, atom B k⟫_ℂ • atom A j⟫_ℂ =
            if j = i then ((‖(Aᴴ * B) i k‖ ^ 4 : ℝ) : ℂ) else 0 := by
        intro j
        rw [inner_smul_left, inner_smul_right, inner_atom_self_eq_ite A hA i j]
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte, mul_one, inner_atom_atom]
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
          congr 1; ring
        · simp [hij, Ne.symm hij]
      simp_rw [hterm]
      simp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (pinchOp A (atom B k)), hinner]
    simp [RCLike.re_to_complex, -Complex.ofReal_pow]
  have hcross : ⟪pinchOp A (atom B k), atom B k⟫_ℂ =
      ∑ i : ι, ((‖(Aᴴ * B) i k‖ ^ 4 : ℝ) : ℂ) := by
    rw [pinchOp_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_atom_atom, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; ring
  have hcross_re : RCLike.re ⟪pinchOp A (atom B k), atom B k⟫_ℂ =
      ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
    rw [hcross]
    simp [RCLike.re_to_complex, -Complex.ofReal_pow]
  rw [norm_sub_sq (𝕜 := ℂ), hnorm_pA, norm_atom B hB k, hcross_re]
  ring

lemma col_collision_sum_ge_of_opNorm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {r : ℝ}
    (hr : ‖pinchOp A - pinchOp B‖ ^ 2 ≤ r) (k : ι) :
    1 - r ≤ ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
  have h1 : ‖(pinchOp A - pinchOp B) (atom B k)‖ ≤ ‖pinchOp A - pinchOp B‖ := by
    calc
      ‖(pinchOp A - pinchOp B) (atom B k)‖
          ≤ ‖pinchOp A - pinchOp B‖ * ‖atom B k‖ :=
            ContinuousLinearMap.le_opNorm (pinchOp A - pinchOp B) (atom B k)
      _ = ‖pinchOp A - pinchOp B‖ := by rw [norm_atom B hB k, mul_one]
  have h2 : ‖(pinchOp A - pinchOp B) (atom B k)‖ ^ 2 ≤ ‖pinchOp A - pinchOp B‖ ^ 2 := by
    nlinarith [norm_nonneg ((pinchOp A - pinchOp B) (atom B k)),
      norm_nonneg (pinchOp A - pinchOp B)]
  rw [norm_sub_pinchOp_atom_sq A B hA hB k] at h2
  linarith

lemma row_collision_sum_ge_of_opNorm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {r : ℝ}
    (hr : ‖pinchOp A - pinchOp B‖ ^ 2 ≤ r) (i : ι) :
    1 - r ≤ ∑ k : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
  have hr' : ‖pinchOp B - pinchOp A‖ ^ 2 ≤ r := by rwa [norm_sub_rev]
  have hcol := col_collision_sum_ge_of_opNorm_sq_le B A hB hA hr' i
  refine hcol.trans_eq ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconj : (Bᴴ * A) k i = star ((Aᴴ * B) i k) := by
    have h := congrFun (congrFun
      (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] :
        (Aᴴ * B)ᴴ = Bᴴ * A) k) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hconj, norm_star]

/-! ### Section 1: Per-Row Flat Complex Hadamard Block Decomposition -/

private lemma commuting_pinchOp_gram_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B C : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (hcomm : pinchOp B * pinchOp C = pinchOp C * pinchOp B) :
    let M : Matrix ι ι ℝ := fun i j => ‖(Bᴴ * C) i j‖ ^ 2
    (M * Mᵀ) * M = M := by
  intro M
  ext i j
  have hcomm_apply : ∀ x : EuclideanSpace ℂ (ι × ι),
      pinchOp B (pinchOp C x) = pinchOp C (pinchOp B x) := fun x =>
    congrArg (fun T => T x) hcomm
  have hstep : pinchOp C (pinchOp B (pinchOp C (atom B i))) = pinchOp C (atom B i) := by
    rw [hcomm_apply (atom B i), pinchOp_apply_atom_self B hB i, pinchOp_idem C hC (atom B i)]
  have hBC_apply : pinchOp B (pinchOp C (atom B i)) =
      ∑ k : ι, (((M * Mᵀ) i k : ℝ) : ℂ) • atom B k := by
    rw [pinchOp_apply_atom B C i, map_sum]
    have hterm : ∀ l : ι,
        pinchOp B (((‖(Bᴴ * C) i l‖ ^ 2 : ℝ) : ℂ) • atom C l) =
          ∑ k : ι, (((M i l * M k l : ℝ) : ℂ)) • atom B k := by
      intro l
      rw [map_smul, pinchOp_apply_atom C B l, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
      congr 1
      have hconj : (Cᴴ * B) l k = star ((Bᴴ * C) k l) := by
        have h := congrFun (congrFun
          (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] :
            (Bᴴ * C)ᴴ = Cᴴ * B) l) k
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hconj, norm_star]
      dsimp [M]; push_cast; rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum]
  have hLHS : pinchOp C (pinchOp B (pinchOp C (atom B i))) =
      ∑ j' : ι, ((((M * Mᵀ) * M) i j' : ℝ) : ℂ) • atom C j' := by
    rw [hBC_apply, map_sum]
    have hterm : ∀ k : ι,
        pinchOp C ((((M * Mᵀ) i k : ℝ) : ℂ) • atom B k) =
          ∑ j' : ι, ((((M * Mᵀ) i k * M k j' : ℝ) : ℂ)) • atom C j' := by
      intro k
      rw [map_smul, pinchOp_apply_atom B C k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [smul_smul]
      congr 1
      dsimp [M]; push_cast; rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp [Matrix.mul_apply, Complex.ofReal_sum]
  have hRHS : pinchOp C (atom B i) = ∑ j' : ι, ((M i j' : ℝ) : ℂ) • atom C j' := by
    rw [pinchOp_apply_atom B C i]
  have heq : ⟪atom C j, pinchOp C (pinchOp B (pinchOp C (atom B i)))⟫_ℂ =
      ⟪atom C j, pinchOp C (atom B i)⟫_ℂ :=
    congrArg (fun v => ⟪atom C j, v⟫_ℂ) hstep
  rw [hLHS, hRHS, inner_sum, inner_sum] at heq
  have hsum_eq : ∀ f : ι → ℝ,
      (∑ j' : ι, ⟪atom C j, ((f j' : ℝ) : ℂ) • atom C j'⟫_ℂ) = ((f j : ℝ) : ℂ) := by
    intro f
    have ht : ∀ j' : ι, ⟪atom C j, ((f j' : ℝ) : ℂ) • atom C j'⟫_ℂ =
        if j' = j then ((f j' : ℝ) : ℂ) else 0 := by
      intro j'
      rw [inner_smul_right, inner_atom_self_eq_ite C hC j j']
      by_cases hjj' : j' = j
      · subst hjj'; simp
      · simp [hjj', Ne.symm hjj']
    simp_rw [ht]; simp
  rw [hsum_eq, hsum_eq] at heq
  exact Complex.ofReal_injective heq

/-- Dirichlet-form identity for a symmetric nonnegative doubly-stochastic matrix `S`:
any fixed vector `u` (`S *ᵥ u = u`) is constant across every positive edge `S i k > 0`. -/
private lemma eq_of_S_pos {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ)
    (hS_nn : ∀ i k, 0 ≤ S i k)
    (hS_row : ∀ i, ∑ k, S i k = 1)
    (hS_col : ∀ k, ∑ i, S i k = 1)
    (u : ι → ℝ) (hu : ∀ i, ∑ k, S i k * u k = u i)
    {i k : ι} (hpos : 0 < S i k) : u i = u k := by
  have hdir : ∑ a : ι, ∑ b : ι, S a b * (u a - u b) ^ 2 = 0 := by
    have hexp : ∀ a b : ι,
        S a b * (u a - u b) ^ 2 = S a b * u a ^ 2 + S a b * u b ^ 2 - 2 * (u a * (S a b * u b)) :=
      fun a b => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ a : ι, ∑ b : ι, S a b * u a ^ 2 = ∑ a : ι, u a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hS_row a, one_mul]
    have h2 : ∑ a : ι, ∑ b : ι, S a b * u b ^ 2 = ∑ b : ι, u b ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, hS_col b, one_mul]
    have h3 : ∑ a : ι, ∑ b : ι, 2 * (u a * (S a b * u b)) = 2 * ∑ a : ι, u a ^ 2 := by
      simp_rw [← Finset.mul_sum, hu]
      have hsq : ∀ a : ι, u a * u a = u a ^ 2 := fun a => (sq (u a)).symm
      simp_rw [hsq]
    rw [h1, h2, h3]; ring
  have hrow0 : ∑ b : ι, S i b * (u i - u b) ^ 2 = 0 := by
    have hnn : ∀ a ∈ (Finset.univ : Finset ι), 0 ≤ ∑ b : ι, S a b * (u a - u b) ^ 2 :=
      fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hS_nn a b) (sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdir i (Finset.mem_univ i)
  have hterm0 : S i k * (u i - u k) ^ 2 = 0 := by
    have hnn : ∀ b ∈ (Finset.univ : Finset ι), 0 ≤ S i b * (u i - u b) ^ 2 :=
      fun b _ => mul_nonneg (hS_nn i b) (sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrow0 k (Finset.mem_univ k)
  have hsq0 : (u i - u k) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hpos)
  nlinarith

set_option maxHeartbeats 800000 in
/-- Per-row flat complex Hadamard block decomposition of `K = Dᴴ * G` from commuting pinchings,
together with the exact weighted column-summation identity (avoiding quotient partitions). -/
private lemma per_row_flat_block_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D G : Matrix ι ι ℂ) (hD : Dᴴ * D = 1) (hG : Gᴴ * G = 1)
    (hcomm : pinchOp D * pinchOp G = pinchOp G * pinchOp D) :
    let K : Matrix ι ι ℂ := Dᴴ * G
    ∃ (I J : ι → Finset ι),
      (∀ i₀, i₀ ∈ I i₀) ∧
      (∀ i₀, (I i₀).card = (J i₀).card) ∧
      (∀ i₀, ∀ k ∈ I i₀, ∀ j ∈ J i₀, ‖K k j‖ ^ 2 = 1 / ((I i₀).card : ℝ)) ∧
      (∀ i₀, ∀ k ∈ I i₀, ∀ j, j ∉ J i₀ → K k j = 0) ∧
      (∀ i₀, ∀ k, ∀ j ∈ J i₀, k ∉ I i₀ → K k j = 0) ∧
      (∀ h : ι → ℂ,
        ∑ i₀ : ι, (1 / ((I i₀).card : ℂ)) * (∑ j ∈ J i₀, h j) = ∑ j : ι, h j) := by
  classical
  intro K
  have hK : Kᴴ * K = 1 := by
    calc Kᴴ * K = (Gᴴ * D) * (Dᴴ * G) := by
          simp [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Gᴴ * (D * Dᴴ) * G := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose D hD]; simpa using hG
  let M : Matrix ι ι ℝ := fun i j => ‖K i j‖ ^ 2
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => sq_nonneg _
  have hM_row : ∀ i, ∑ j, M i j = 1 := fun i => sum_norm_sq_row_unitary K hK i
  have hM_col : ∀ j, ∑ i, M i j = 1 := fun j => sum_norm_sq_col_unitary K hK j
  have hGM : (M * Mᵀ) * M = M := commuting_pinchOp_gram_eq D G hD hG hcomm
  let S : Matrix ι ι ℝ := M * Mᵀ
  have hS_nn : ∀ i k, 0 ≤ S i k := fun i k => by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hM_nn i j) (hM_nn k j)
  have hS_row : ∀ i, ∑ k, S i k = 1 := fun i => by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ k, M i j * M k j = M i j := fun j => by
      rw [← Finset.mul_sum, hM_col j, mul_one]
    simp_rw [h1]; exact hM_row i
  have hS_col : ∀ k, ∑ i, S i k = 1 := fun k => by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ i, M i j * M k j = M k j := fun j => by
      rw [← Finset.sum_mul, hM_col j, one_mul]
    simp_rw [h1]; exact hM_row k
  have hM_eq_of_S_pos : ∀ {i k : ι}, 0 < S i k → ∀ j : ι, M i j = M k j := by
    intro i k hpos j
    refine eq_of_S_pos S hS_nn hS_row hS_col (fun x => M x j) (fun x => ?_) hpos
    have h := congrFun (congrFun hGM x) j
    simpa [S, Matrix.mul_apply] using h
  let I : ι → Finset ι := fun i₀ => Finset.univ.filter (fun k => 0 < S i₀ k)
  let J : ι → Finset ι := fun i₀ => Finset.univ.filter (fun j => 0 < M i₀ j)
  have hi₀_mem : ∀ i₀, i₀ ∈ I i₀ := by
    intro i₀
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum1 : ∑ j : ι, M i₀ j = 1 := hM_row i₀
    have hex : ∃ j : ι, 0 < M i₀ j := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ j : ι, M i₀ j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hM_nn i₀ j)
      linarith
    obtain ⟨j, hj⟩ := hex
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply]
    have hle : M i₀ j * M i₀ j ≤ ∑ l : ι, M i₀ l * M i₀ l :=
      Finset.single_le_sum (fun l _ => mul_nonneg (hM_nn i₀ l) (hM_nn i₀ l)) (Finset.mem_univ j)
    have hpos : 0 < M i₀ j * M i₀ j := mul_pos hj hj
    linarith
  have hzero_right : ∀ i₀, ∀ k ∈ I i₀, ∀ j, j ∉ J i₀ → K k j = 0 := by
    intro i₀ k hk j hj
    have hSk : 0 < S i₀ k := (Finset.mem_filter.mp hk).2
    have hMeq : M i₀ j = M k j := hM_eq_of_S_pos hSk j
    have hM0 : M i₀ j = 0 := by
      have hle : ¬ 0 < M i₀ j := by simpa [J] using hj
      exact le_antisymm (not_lt.mp hle) (hM_nn i₀ j)
    have hMk0 : ‖K k j‖ ^ 2 = 0 := by simpa [M] using hMeq.symm.trans hM0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (K k j)])
  have hzero_left : ∀ i₀, ∀ k, ∀ j ∈ J i₀, k ∉ I i₀ → K k j = 0 := by
    intro i₀ k j hj hk
    have hMj : 0 < M i₀ j := (Finset.mem_filter.mp hj).2
    have hS0 : S i₀ k = 0 := by
      have hle : ¬ 0 < S i₀ k := by simpa [I] using hk
      exact le_antisymm (not_lt.mp hle) (hS_nn i₀ k)
    have hterm0 : M i₀ j * M k j = 0 := by
      have hnn : ∀ l ∈ (Finset.univ : Finset ι), 0 ≤ M i₀ l * M k l :=
        fun l _ => mul_nonneg (hM_nn i₀ l) (hM_nn k l)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hS0 j (Finset.mem_univ j)
    have hMk0 : ‖K k j‖ ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hMj)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (K k j)])
  have hflat : ∀ i₀, ∀ k ∈ I i₀, ∀ j ∈ J i₀, M k j = 1 / ((I i₀).card : ℝ) := by
    intro i₀ k hk j hj
    have hSk : 0 < S i₀ k := (Finset.mem_filter.mp hk).2
    have hMeq : M k j = M i₀ j := (hM_eq_of_S_pos hSk j).symm
    have hcol_sum : ∑ k' ∈ I i₀, M k' j = 1 := by
      rw [← hM_col j]
      refine Finset.sum_subset (Finset.subset_univ _) fun k' _ hk' => ?_
      have h0 := hzero_left i₀ k' j hj hk'
      simp [M, h0]
    have hconst : ∑ k' ∈ I i₀, M k' j = ((I i₀).card : ℝ) * M i₀ j := by
      calc ∑ k' ∈ I i₀, M k' j = ∑ _k' ∈ I i₀, M i₀ j :=
            Finset.sum_congr rfl fun k' hk' => (hM_eq_of_S_pos (Finset.mem_filter.mp hk').2 j).symm
        _ = ((I i₀).card : ℝ) * M i₀ j := by rw [Finset.sum_const, nsmul_eq_mul]
    have hI_pos : (0 : ℝ) < ((I i₀).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀_mem i₀⟩)
    rw [hMeq, eq_div_iff (ne_of_gt hI_pos)]
    linarith
  have hcard : ∀ i₀, (I i₀).card = (J i₀).card := by
    intro i₀
    have hrow_sum : ∑ j ∈ J i₀, M i₀ j = 1 := by
      rw [← hM_row i₀]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have h0 := hzero_right i₀ i₀ (hi₀_mem i₀) j hj
      simp [M, h0]
    have hconst : ∑ j ∈ J i₀, M i₀ j = ((J i₀).card : ℝ) * (1 / ((I i₀).card : ℝ)) := by
      calc ∑ j ∈ J i₀, M i₀ j = ∑ _j ∈ J i₀, (1 / ((I i₀).card : ℝ)) :=
            Finset.sum_congr rfl fun j hj => hflat i₀ i₀ (hi₀_mem i₀) j hj
        _ = ((J i₀).card : ℝ) * (1 / ((I i₀).card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hI_pos : (0 : ℝ) < ((I i₀).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀_mem i₀⟩)
    have hcast : ((I i₀).card : ℝ) = ((J i₀).card : ℝ) := by
      rw [hconst] at hrow_sum
      field_simp [ne_of_gt hI_pos] at hrow_sum
      linarith
    exact Nat.cast_injective hcast
  have hI_eq_of_mem : ∀ i₀ k, k ∈ I i₀ → I k = I i₀ := by
    intro i₀ k hk
    have hSk : 0 < S i₀ k := (Finset.mem_filter.mp hk).2
    have hMeq : ∀ j, M i₀ j = M k j := hM_eq_of_S_pos hSk
    ext l
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    have hSeq : S k l = S i₀ l := by
      simp only [S, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ => by rw [hMeq j]
    rw [hSeq]
  have hweight : ∀ h : ι → ℂ,
      ∑ i₀ : ι, (1 / ((I i₀).card : ℂ)) * (∑ j ∈ J i₀, h j) = ∑ j : ι, h j := by
    intro h
    have hstep1 : ∀ i₀ : ι,
        (1 / ((I i₀).card : ℂ)) * (∑ j ∈ J i₀, h j) =
          ∑ j : ι, (if j ∈ J i₀ then (1 / ((I i₀).card : ℂ)) else 0) * h j := by
      intro i₀
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (J i₀))]
      · refine Finset.sum_congr rfl fun j hj => by simp [hj]
      · intro j _ hj; simp [hj]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    have hex : ∃ i₁ : ι, 0 < M i₁ j := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ i : ι, M i j = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hM_nn i j)
      linarith [hM_col j]
    obtain ⟨i₁, hi₁⟩ := hex
    have hj_mem_i₁ : j ∈ J i₁ := by simp [J, hi₁]
    have hiff : ∀ i₀ : ι, j ∈ J i₀ ↔ i₀ ∈ I i₁ := by
      intro i₀
      constructor
      · intro hj0
        by_contra hnot
        have h0 := hzero_left i₁ i₀ j hj_mem_i₁ hnot
        have hpos : 0 < M i₀ j := (Finset.mem_filter.mp hj0).2
        have hM0 : M i₀ j = 0 := by
          change ‖K i₀ j‖ ^ 2 = 0
          rw [h0, norm_zero, zero_pow two_ne_zero]
        linarith
      · intro hi0
        have hflat0 := hflat i₁ i₀ hi0 j hj_mem_i₁
        have hI_pos : (0 : ℝ) < ((I i₁).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₁, hi₀_mem i₁⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hflat0]; exact div_pos one_pos hI_pos⟩
    have hsum_one : ∑ i₀ : ι, (if j ∈ J i₀ then (1 / ((I i₀).card : ℂ)) else 0) = 1 := by
      have hrewrite : ∀ i₀ : ι,
          (if j ∈ J i₀ then (1 / ((I i₀).card : ℂ)) else 0) =
            if i₀ ∈ I i₁ then (1 / ((I i₁).card : ℂ)) else 0 := by
        intro i₀
        by_cases hmem : i₀ ∈ I i₁
        · have hj0 : j ∈ J i₀ := (hiff i₀).mpr hmem
          rw [if_pos hj0, if_pos hmem, hI_eq_of_mem i₁ i₀ hmem]
        · have hj0 : j ∉ J i₀ := fun hc => hmem ((hiff i₀).mp hc)
          rw [if_neg hj0, if_neg hmem]
      calc ∑ i₀ : ι, (if j ∈ J i₀ then (1 / ((I i₀).card : ℂ)) else 0)
          = ∑ i₀ : ι, (if i₀ ∈ I i₁ then (1 / ((I i₁).card : ℂ)) else 0) :=
            Finset.sum_congr rfl fun i₀ _ => hrewrite i₀
        _ = ∑ _i₀ ∈ I i₁, (1 / ((I i₁).card : ℂ)) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ((I i₁).card : ℂ) * (1 / ((I i₁).card : ℂ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            have hne : ((I i₁).card : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨i₁, hi₀_mem i₁⟩).ne'
            field_simp [hne]
    rw [hsum_one, one_mul]
  exact ⟨I, J, hi₀_mem, hcard, hflat, hzero_right, hzero_left, hweight⟩

/-! ### Section 2: Threshold Truncation and Two-Regime Cross-Term Bound -/

/-- Entrywise threshold truncation `X i j = if t ≤ ‖A i j‖² then A i j else 0`. -/
noncomputable def truncMat {ι : Type*} (A : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  fun i j => if t ≤ ‖A i j‖ ^ 2 then A i j else 0

private lemma sum_norm_trunc_row_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) {t : ℝ} (ht0 : 0 < t) (i : ι) :
    ∑ k : ι, ‖truncMat A t i k‖ ≤ 1 / Real.sqrt t := by
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  rw [le_div_iff₀ hrt_pos, Finset.sum_mul]
  calc
    ∑ k : ι, ‖truncMat A t i k‖ * Real.sqrt t
        ≤ ∑ k : ι, ‖A i k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [truncMat]
          split_ifs with hge
          · have hrt : Real.sqrt t ≤ ‖A i k‖ := by
              have hsq : (Real.sqrt t) ^ 2 ≤ ‖A i k‖ ^ 2 := by rwa [Real.sq_sqrt ht0.le]
              nlinarith [Real.sqrt_nonneg t, norm_nonneg (A i k)]
            nlinarith [norm_nonneg (A i k)]
          · simp [sq_nonneg]
    _ = 1 := sum_norm_sq_row_unitary A hA i

private lemma sum_norm_trunc_col_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) {t : ℝ} (ht0 : 0 < t) (k : ι) :
    ∑ i : ι, ‖truncMat A t i k‖ ≤ 1 / Real.sqrt t := by
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  rw [le_div_iff₀ hrt_pos, Finset.sum_mul]
  calc
    ∑ i : ι, ‖truncMat A t i k‖ * Real.sqrt t
        ≤ ∑ i : ι, ‖A i k‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp [truncMat]
          split_ifs with hge
          · have hrt : Real.sqrt t ≤ ‖A i k‖ := by
              have hsq : (Real.sqrt t) ^ 2 ≤ ‖A i k‖ ^ 2 := by rwa [Real.sq_sqrt ht0.le]
              nlinarith [Real.sqrt_nonneg t, norm_nonneg (A i k)]
            nlinarith [norm_nonneg (A i k)]
          · simp [sq_nonneg]
    _ = 1 := sum_norm_sq_col_unitary A hA k

/-- Schur's test for the column-restricted truncation of a unitary matrix:
`∑ x, ‖∑ k ∈ I, X x k * v k‖² ≤ (1 / t) * ∑ k ∈ I, ‖v k‖²`. -/
private lemma schur_test_trunc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) {t : ℝ} (ht0 : 0 < t)
    (I : Finset ι) (v : ι → ℂ) :
    ∑ x : ι, ‖∑ k ∈ I, truncMat A t x k * v k‖ ^ 2 ≤
      (1 / t) * ∑ k ∈ I, ‖v k‖ ^ 2 := by
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hrow : ∀ x : ι, ∑ k ∈ I, ‖truncMat A t x k‖ ≤ 1 / Real.sqrt t := fun x =>
    (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _).trans
      (sum_norm_trunc_row_le A hA ht0 x)
  have hcol : ∀ k : ι, ∑ x : ι, ‖truncMat A t x k‖ ≤ 1 / Real.sqrt t :=
    sum_norm_trunc_col_le A hA ht0
  have hpoint : ∀ x : ι,
      ‖∑ k ∈ I, truncMat A t x k * v k‖ ^ 2 ≤
        (1 / Real.sqrt t) * ∑ k ∈ I, ‖truncMat A t x k‖ * ‖v k‖ ^ 2 := by
    intro x
    have htri : ‖∑ k ∈ I, truncMat A t x k * v k‖ ≤ ∑ k ∈ I, ‖truncMat A t x k‖ * ‖v k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun k => Real.sqrt ‖truncMat A t x k‖)
      (fun k => Real.sqrt ‖truncMat A t x k‖ * ‖v k‖)
    have hprod : ∑ k ∈ I, Real.sqrt ‖truncMat A t x k‖ * (Real.sqrt ‖truncMat A t x k‖ * ‖v k‖) =
        ∑ k ∈ I, ‖truncMat A t x k‖ * ‖v k‖ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hsq1 : ∑ k ∈ I, Real.sqrt ‖truncMat A t x k‖ ^ 2 = ∑ k ∈ I, ‖truncMat A t x k‖ :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (norm_nonneg _)
    have hsq2 : ∑ k ∈ I, (Real.sqrt ‖truncMat A t x k‖ * ‖v k‖) ^ 2 =
        ∑ k ∈ I, ‖truncMat A t x k‖ * ‖v k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [hprod, hsq1, hsq2] at hcs
    have hsq_tri : ‖∑ k ∈ I, truncMat A t x k * v k‖ ^ 2 ≤
        (∑ k ∈ I, ‖truncMat A t x k‖ * ‖v k‖) ^ 2 := by
      nlinarith [norm_nonneg (∑ k ∈ I, truncMat A t x k * v k),
        Finset.sum_nonneg fun k (_ : k ∈ I) => mul_nonneg (norm_nonneg (truncMat A t x k)) (norm_nonneg (v k))]
    have hsum_nn : 0 ≤ ∑ k ∈ I, ‖truncMat A t x k‖ * ‖v k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    exact hsq_tri.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow x) hsum_nn))
  calc
    ∑ x : ι, ‖∑ k ∈ I, truncMat A t x k * v k‖ ^ 2
        ≤ ∑ x : ι, (1 / Real.sqrt t) * ∑ k ∈ I, ‖truncMat A t x k‖ * ‖v k‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => hpoint x
    _ = (1 / Real.sqrt t) * ∑ k ∈ I, (∑ x : ι, ‖truncMat A t x k‖) * ‖v k‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ ≤ (1 / Real.sqrt t) * ∑ k ∈ I, (1 / Real.sqrt t) * ‖v k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (hcol k) (sq_nonneg _)
    _ = (1 / t) * ∑ k ∈ I, ‖v k‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt ht0.le]

/-- Expander-mixing bound for `∑_{x ∈ A, y ∈ B} ‖U x y‖²` from centered `ℓ² → ℓ²` bound. -/
private lemma sum_U_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        lam ^ 2 * ∑ j : ι, v j ^ 2)
    (A B : Finset ι) :
    ∑ x ∈ A, ∑ y ∈ B, ‖U x y‖ ^ 2 ≤
      (A.card : ℝ) * (B.card : ℝ) / (Fintype.card ι : ℝ) +
        lam * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  let v : ι → ℝ := fun y => if y ∈ B then 1 else 0
  let w : ι → ℝ := fun x => if x ∈ A then 1 else 0
  have hv_sq : ∑ y : ι, v y ^ 2 = (B.card : ℝ) := by
    have h1 : ∀ y : ι, v y ^ 2 = if y ∈ B then (1 : ℝ) else 0 := fun y => by
      by_cases hy : y ∈ B <;> simp [v, hy]
    simp_rw [h1]; simp
  have hw_sq : ∑ x : ι, w x ^ 2 = (A.card : ℝ) := by
    have h1 : ∀ x : ι, w x ^ 2 = if x ∈ A then (1 : ℝ) else 0 := fun x => by
      by_cases hx : x ∈ A <;> simp [w, hx]
    simp_rw [h1]; simp
  have hdiff : ∑ x ∈ A, ∑ y ∈ B, ‖U x y‖ ^ 2 -
      (A.card : ℝ) * (B.card : ℝ) / (Fintype.card ι : ℝ) =
      ∑ x : ι, w x * (∑ y : ι, (‖U x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y) := by
    have hinner : ∀ x : ι,
        ∑ y : ι, (‖U x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y =
        (∑ y ∈ B, ‖U x y‖ ^ 2) - (B.card : ℝ) / (Fintype.card ι : ℝ) := by
      intro x
      have h1 : ∀ y : ι, (‖U x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y =
          if y ∈ B then ‖U x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ) else 0 := fun y => by
        by_cases hy : y ∈ B <;> simp [v, hy]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [hinner]
    have houter : ∀ x : ι,
        w x * ((∑ y ∈ B, ‖U x y‖ ^ 2) - (B.card : ℝ) / (Fintype.card ι : ℝ)) =
        if x ∈ A then (∑ y ∈ B, ‖U x y‖ ^ 2) - (B.card : ℝ) / (Fintype.card ι : ℝ) else 0 := by
      intro x; by_cases hx : x ∈ A <;> simp [w, hx]
    simp_rw [houter, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w
    (fun x => ∑ y : ι, (‖U x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y)
  have hsq : (∑ x : ι, w x * (∑ y : ι, (‖U x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y)) ^ 2 ≤
      (lam * Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) ^ 2 := by
    calc (∑ x : ι, w x * (∑ y : ι, (‖U x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y)) ^ 2
        ≤ (∑ x : ι, w x ^ 2) *
            (∑ x : ι, (∑ y : ι, (‖U x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y) ^ 2) := hcs
      _ ≤ (∑ x : ι, w x ^ 2) * (lam ^ 2 * ∑ y : ι, v y ^ 2) :=
          mul_le_mul_of_nonneg_left (hmix v) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (A.card : ℝ) * (lam ^ 2 * (B.card : ℝ)) := by rw [hw_sq, hv_sq]
      _ = (lam * Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hRHS_nn : 0 ≤ lam * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by positivity
  rw [← hdiff] at hsq
  nlinarith

/-- Per-block cross-term bound in both small-block (`r ≤ n t⁵`) and large-block (`r > n t⁵`)
regimes: `‖∑ j ∈ J, ∑ x, star ((X * K) x j) * (U * Y) x j‖ ≤ √2 * r * t`. -/
private lemma block_cross_term_bound {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U D G : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hD : Dᴴ * D = 1) (hG : Gᴴ * G = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        (t ^ 5) ^ 2 * ∑ j : ι, v j ^ 2)
    (hl1 : ∀ j : ι, ∑ i : ι, ‖U i j‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * t ^ 5)
    (I J : Finset ι) (hI_ne : I.Nonempty) (hcard : I.card = J.card)
    (hflat : ∀ k ∈ I, ∀ j ∈ J, ‖(Dᴴ * G) k j‖ ^ 2 = 1 / (I.card : ℝ))
    (hzero_left : ∀ k, ∀ j ∈ J, k ∉ I → (Dᴴ * G) k j = 0) :
    let K : Matrix ι ι ℂ := Dᴴ * G
    let X : Matrix ι ι ℂ := truncMat D t
    let Y : Matrix ι ι ℂ := truncMat (Uᴴ * G) t
    ‖∑ j ∈ J, ∑ x : ι, star ((X * K) x j) * (U * Y) x j‖ ≤
      Real.sqrt 2 * (I.card : ℝ) * t := by
  classical
  intro K X Y
  set n : ℝ := (Fintype.card ι : ℝ)
  set r : ℝ := (I.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : 0 < r := Nat.cast_pos.mpr hI_ne.card_pos
  have hK : Kᴴ * K = 1 := by
    calc Kᴴ * K = (Gᴴ * D) * (Dᴴ * G) := by
          simp [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Gᴴ * (D * Dᴴ) * G := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose D hD]; simpa using hG
  have hUG : (Uᴴ * G)ᴴ * (Uᴴ * G) = 1 := by
    calc (Uᴴ * G)ᴴ * (Uᴴ * G) = (Gᴴ * U) * (Uᴴ * G) := by
          simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Gᴴ * (U * Uᴴ) * G := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose U hU]; simpa using hG
  have hXK_eq : ∀ x : ι, ∀ j ∈ J, (X * K) x j = ∑ k ∈ I, X x k * K k j := by
    intro x j hj
    rw [Matrix.mul_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ I) fun k _ hk => ?_
    simp [K, hzero_left k j hj hk]
  by_cases hsmall : r ≤ n * t ^ 5
  · -- Regime 1: Small block (`r ≤ n * t ^ 5`)
    let A : Finset ι := Finset.univ.filter (fun x => ∃ k ∈ I, t ≤ ‖D x k‖ ^ 2)
    let B : Finset ι := Finset.univ.filter (fun y => ∃ j ∈ J, t ≤ ‖(Uᴴ * G) y j‖ ^ 2)
    have hA_card : (A.card : ℝ) ≤ r / t := by
      rw [le_div_iff₀ ht0]
      calc (A.card : ℝ) * t = ∑ _x ∈ A, t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A, ∑ k ∈ I, ‖D x k‖ ^ 2 := by
              refine Finset.sum_le_sum fun x hx => ?_
              obtain ⟨k, hk, htk⟩ := (Finset.mem_filter.mp hx).2
              exact le_trans htk (Finset.single_le_sum (f := fun k => ‖D x k‖ ^ 2)
                (fun _ _ => sq_nonneg _) hk)
        _ ≤ ∑ x : ι, ∑ k ∈ I, ‖D x k‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ k ∈ I, ∑ x : ι, ‖D x k‖ ^ 2 := Finset.sum_comm
        _ = ∑ _k ∈ I, (1 : ℝ) := Finset.sum_congr rfl fun k _ => sum_norm_sq_col_unitary D hD k
        _ = r := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hB_card : (B.card : ℝ) ≤ r / t := by
      rw [le_div_iff₀ ht0]
      calc (B.card : ℝ) * t = ∑ _y ∈ B, t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ B, ∑ j ∈ J, ‖(Uᴴ * G) y j‖ ^ 2 := by
              refine Finset.sum_le_sum fun y hy => ?_
              obtain ⟨j, hj, htj⟩ := (Finset.mem_filter.mp hy).2
              exact le_trans htj (Finset.single_le_sum (f := fun j => ‖(Uᴴ * G) y j‖ ^ 2)
                (fun _ _ => sq_nonneg _) hj)
        _ ≤ ∑ y : ι, ∑ j ∈ J, ‖(Uᴴ * G) y j‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ j ∈ J, ∑ y : ι, ‖(Uᴴ * G) y j‖ ^ 2 := Finset.sum_comm
        _ = ∑ _j ∈ J, (1 : ℝ) :=
              Finset.sum_congr rfl fun j _ => sum_norm_sq_col_unitary (Uᴴ * G) hUG j
        _ = r := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hcard]
    have hX_out : ∀ x : ι, x ∉ A → ∀ k ∈ I, X x k = 0 := by
      intro x hx k hk
      have hnot : ¬ t ≤ ‖D x k‖ ^ 2 := fun h =>
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨k, hk, h⟩⟩)
      simp [X, truncMat, hnot]
    have hY_out : ∀ y : ι, y ∉ B → ∀ j ∈ J, Y y j = 0 := by
      intro y hy j hj
      have hnot : ¬ t ≤ ‖(Uᴴ * G) y j‖ ^ 2 := fun h =>
        hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨j, hj, h⟩⟩)
      simp [Y, truncMat, hnot]
    -- Rewrite the inner product as a bilinear sum over `A × B`
    let Z : ι → ι → ℂ := fun x y => ∑ j ∈ J, star ((X * K) x j) * Y y j
    have hrew : ∑ j ∈ J, ∑ x : ι, star ((X * K) x j) * (U * Y) x j =
        ∑ x ∈ A, ∑ y ∈ B, U x y * Z x y := by
      have h1 : ∀ j ∈ J, ∑ x : ι, star ((X * K) x j) * (U * Y) x j =
          ∑ x ∈ A, ∑ y ∈ B, U x y * (star ((X * K) x j) * Y y j) := by
        intro j hj
        have hA_sub : ∑ x : ι, star ((X * K) x j) * (U * Y) x j =
            ∑ x ∈ A, star ((X * K) x j) * (U * Y) x j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_
          have h0 : (X * K) x j = 0 := by
            rw [hXK_eq x j hj]
            exact Finset.sum_eq_zero fun k hk => by simp [hX_out x hx k hk]
          simp [h0]
        rw [hA_sub]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hUY : (U * Y) x j = ∑ y ∈ B, U x y * Y y j := by
          rw [Matrix.mul_apply]
          symm
          refine Finset.sum_subset (Finset.subset_univ B) fun y _ hy => ?_
          simp [hY_out y hy j hj]
        rw [hUY, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
    -- Bound `∑ x ∈ A, ∑ y ∈ B, ‖Z x y‖² ≤ r / t` via Schur's test + unitarity of `K`
    have hZ_bound : ∑ x ∈ A, ∑ y ∈ B, ‖Z x y‖ ^ 2 ≤ r / t := by
      have hZ_le_all : ∑ x ∈ A, ∑ y ∈ B, ‖Z x y‖ ^ 2 ≤ ∑ y : ι, ∑ x : ι, ‖Z x y‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) |>.trans'
          (Finset.sum_le_sum fun y _ => Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
      have hZ_col : ∀ y : ι, ∑ x : ι, ‖Z x y‖ ^ 2 ≤
          (1 / t) * ∑ j ∈ J, ‖Y y j‖ ^ 2 := by
        intro y
        let w : ι → ℂ := fun k => ∑ j ∈ J, K k j * star (Y y j)
        have hZ_eq : ∀ x : ι, ‖Z x y‖ = ‖∑ k ∈ I, X x k * w k‖ := by
          intro x
          have hstar : star (Z x y) = ∑ k ∈ I, X x k * w k := by
            rw [show Z x y = ∑ j ∈ J, star ((X * K) x j) * Y y j from rfl, star_sum]
            have h1 : ∀ j ∈ J, star (star ((X * K) x j) * Y y j) =
                ∑ k ∈ I, X x k * (K k j * star (Y y j)) := by
              intro j hj
              rw [star_mul, star_star, mul_comm, hXK_eq x j hj, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
          rw [← norm_star, hstar]
        simp_rw [hZ_eq]
        have hschur := schur_test_trunc D hD ht0 I w
        have hw_norm : ∑ k ∈ I, ‖w k‖ ^ 2 = ∑ j ∈ J, ‖Y y j‖ ^ 2 := by
          let v : ι → ℂ := fun j => if j ∈ J then star (Y y j) else 0
          have hw_eq : ∀ k : ι, (K.mulVec v) k = if k ∈ I then w k else 0 := by
            intro k
            change (∑ j : ι, K k j * v j) = if k ∈ I then w k else 0
            have hsub : (∑ j : ι, K k j * v j) = ∑ j ∈ J, K k j * star (Y y j) := by
              calc ∑ j : ι, K k j * v j
                  = ∑ j ∈ J, K k j * v j := by
                      symm
                      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_
                      simp [v, hj]
                _ = ∑ j ∈ J, K k j * star (Y y j) :=
                      Finset.sum_congr rfl fun j hj => by simp [v, hj]
            rw [hsub]
            split_ifs with hk
            · rfl
            · exact Finset.sum_eq_zero fun j hj => by simp [K, hzero_left k j hj hk]
          have hsum_K : ∑ k ∈ I, ‖w k‖ ^ 2 = ∑ k : ι, ‖(K.mulVec v) k‖ ^ 2 := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ I)]
            · refine Finset.sum_congr rfl fun k hk => by rw [hw_eq k, if_pos hk]
            · intro k _ hk; rw [hw_eq k, if_neg hk]; simp
          rw [hsum_K, sum_norm_sq_mulVec_unitary K hK v]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ J)]
          · refine Finset.sum_congr rfl fun j hj => by simp [v, hj]
          · intro j _ hj; simp [v, hj]
        rw [hw_norm] at hschur
        exact hschur
      calc
        ∑ x ∈ A, ∑ y ∈ B, ‖Z x y‖ ^ 2
            ≤ ∑ y : ι, ∑ x : ι, ‖Z x y‖ ^ 2 := hZ_le_all
        _ ≤ ∑ y : ι, (1 / t) * ∑ j ∈ J, ‖Y y j‖ ^ 2 := Finset.sum_le_sum fun y _ => hZ_col y
        _ = (1 / t) * ∑ j ∈ J, ∑ y : ι, ‖Y y j‖ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (1 / t) * ∑ j ∈ J, ∑ y : ι, ‖(Uᴴ * G) y j‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
                Finset.sum_le_sum fun y _ => ?_) (by positivity)
              dsimp [Y, truncMat]; split_ifs <;> simp [sq_nonneg]
        _ = (1 / t) * ∑ _j ∈ J, (1 : ℝ) := by
              congr 1
              exact Finset.sum_congr rfl fun j _ => sum_norm_sq_col_unitary (Uᴴ * G) hUG j
        _ = r / t := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hcard]; ring
    -- Bound `∑ x ∈ A, ∑ y ∈ B, ‖U x y‖² ≤ r² / (n t²) + r t⁴`
    have hU_bound : ∑ x ∈ A, ∑ y ∈ B, ‖U x y‖ ^ 2 ≤ r ^ 2 / (n * t ^ 2) + r * t ^ 4 := by
      have hmix_AB := sum_U_sub_le U (t ^ 5) (by positivity) hmix A B
      have hAB_prod : (A.card : ℝ) * (B.card : ℝ) ≤ (r / t) ^ 2 := by
        rw [sq]
        exact mul_le_mul hA_card hB_card (Nat.cast_nonneg _) (by positivity)
      have hterm1 : (A.card : ℝ) * (B.card : ℝ) / n ≤ r ^ 2 / (n * t ^ 2) := by
        calc (A.card : ℝ) * (B.card : ℝ) / n
            ≤ (r / t) ^ 2 / n := div_le_div_of_nonneg_right hAB_prod hn_pos.le
          _ = r ^ 2 / (n * t ^ 2) := by field_simp [ne_of_gt hn_pos, ne_of_gt ht0]
      have hterm2 : t ^ 5 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) ≤ r * t ^ 4 := by
        have hsqrt : Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) ≤ r / t := by
          calc Real.sqrt ((A.card : ℝ) * (B.card : ℝ))
              ≤ Real.sqrt ((r / t) ^ 2) := Real.sqrt_le_sqrt hAB_prod
            _ = r / t := Real.sqrt_sq (by positivity)
        calc t ^ 5 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ))
            ≤ t ^ 5 * (r / t) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
          _ = r * t ^ 4 := by field_simp [ne_of_gt ht0]
      linarith
    -- Apply Cauchy-Schwarz over `A × B`
    rw [hrew]
    have hcs_sq : ‖∑ x ∈ A, ∑ y ∈ B, U x y * Z x y‖ ^ 2 ≤
        (∑ x ∈ A, ∑ y ∈ B, ‖U x y‖ ^ 2) * (∑ x ∈ A, ∑ y ∈ B, ‖Z x y‖ ^ 2) := by
      have htri : ‖∑ x ∈ A, ∑ y ∈ B, U x y * Z x y‖ ≤
          ∑ p ∈ A ×ˢ B, ‖U p.1 p.2‖ * ‖Z p.1 p.2‖ := by
        rw [Finset.sum_product]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
      have hsq_tri : ‖∑ x ∈ A, ∑ y ∈ B, U x y * Z x y‖ ^ 2 ≤
          (∑ p ∈ A ×ˢ B, ‖U p.1 p.2‖ * ‖Z p.1 p.2‖) ^ 2 := by
        nlinarith [norm_nonneg (∑ x ∈ A, ∑ y ∈ B, U x y * Z x y),
          Finset.sum_nonneg fun p (_ : p ∈ A ×ˢ B) => mul_nonneg (norm_nonneg (U p.1 p.2)) (norm_nonneg (Z p.1 p.2))]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A ×ˢ B)
        (fun p => ‖U p.1 p.2‖) (fun p => ‖Z p.1 p.2‖)
      refine hsq_tri.trans (hcs.trans_eq ?_)
      rw [Finset.sum_product, Finset.sum_product]
    have hprod_le : (∑ x ∈ A, ∑ y ∈ B, ‖U x y‖ ^ 2) * (∑ x ∈ A, ∑ y ∈ B, ‖Z x y‖ ^ 2) ≤
        (Real.sqrt 2 * r * t) ^ 2 := by
      have h1 := mul_le_mul hU_bound hZ_bound
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
      have h2 : (r ^ 2 / (n * t ^ 2) + r * t ^ 4) * (r / t) ≤ 2 * r ^ 2 * t ^ 2 := by
        have hsmall' : r / (n * t ^ 3) ≤ t ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          calc r ≤ n * t ^ 5 := hsmall
            _ = t ^ 2 * (n * t ^ 3) := by ring
        have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith
        have hEq : (r ^ 2 / (n * t ^ 2) + r * t ^ 4) * (r / t) =
            r ^ 2 * (r / (n * t ^ 3) + t ^ 3) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt ht0]
        rw [hEq]
        nlinarith [sq_nonneg r]
      have h3 : 2 * r ^ 2 * t ^ 2 = (Real.sqrt 2 * r * t) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hfinal_sq : ‖∑ x ∈ A, ∑ y ∈ B, U x y * Z x y‖ ^ 2 ≤ (Real.sqrt 2 * r * t) ^ 2 :=
      hcs_sq.trans hprod_le
    nlinarith [norm_nonneg (∑ x ∈ A, ∑ y ∈ B, U x y * Z x y),
      show 0 ≤ Real.sqrt 2 * r * t by positivity]
  · -- Regime 2: Large block (`r > n * t ^ 5`)
    push_neg at hsmall
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hrr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hXK_entry : ∀ x : ι, ∀ j ∈ J, ‖(X * K) x j‖ ≤ 1 / (Real.sqrt t * Real.sqrt r) := by
      intro x j hj
      rw [hXK_eq x j hj]
      have hK_norm : ∀ k ∈ I, ‖K k j‖ = 1 / Real.sqrt r := by
        intro k hk
        have hsq : ‖K k j‖ ^ 2 = (1 / Real.sqrt r) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt hr_pos.le]
          exact hflat k hk j hj
        nlinarith [norm_nonneg (K k j), div_nonneg zero_le_one hrr_pos.le]
      calc
        ‖∑ k ∈ I, X x k * K k j‖
            ≤ ∑ k ∈ I, ‖X x k * K k j‖ := norm_sum_le _ _
        _ = ∑ k ∈ I, ‖X x k‖ * (1 / Real.sqrt r) :=
              Finset.sum_congr rfl fun k hk => by rw [norm_mul, hK_norm k hk]
        _ = (∑ k ∈ I, ‖X x k‖) * (1 / Real.sqrt r) := by rw [← Finset.sum_mul]
        _ ≤ (1 / Real.sqrt t) * (1 / Real.sqrt r) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _).trans
                (sum_norm_trunc_row_le D hD ht0 x)
        _ = 1 / (Real.sqrt t * Real.sqrt r) := by rw [div_mul_div_comm, one_mul]
    have hUY_l1 : ∑ j ∈ J, ∑ x : ι, ‖(U * Y) x j‖ ≤
        Real.sqrt n * t ^ 5 * r / Real.sqrt t := by
      have hcol_l1 : ∀ j ∈ J, ∑ x : ι, ‖(U * Y) x j‖ ≤ Real.sqrt n * t ^ 5 / Real.sqrt t := by
        intro j _
        calc
          ∑ x : ι, ‖(U * Y) x j‖
              ≤ ∑ x : ι, ∑ y : ι, ‖U x y‖ * ‖Y y j‖ := by
                refine Finset.sum_le_sum fun x _ => ?_
                rw [Matrix.mul_apply]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by rw [norm_mul])
          _ = ∑ y : ι, (∑ x : ι, ‖U x y‖) * ‖Y y j‖ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
          _ ≤ ∑ y : ι, (Real.sqrt n * t ^ 5) * ‖Y y j‖ :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hl1 y) (norm_nonneg _)
          _ = (Real.sqrt n * t ^ 5) * ∑ y : ι, ‖Y y j‖ := by rw [← Finset.mul_sum]
          _ ≤ (Real.sqrt n * t ^ 5) * (1 / Real.sqrt t) :=
                mul_le_mul_of_nonneg_left (sum_norm_trunc_col_le (Uᴴ * G) hUG ht0 j) (by positivity)
          _ = Real.sqrt n * t ^ 5 / Real.sqrt t := by ring
      calc
        ∑ j ∈ J, ∑ x : ι, ‖(U * Y) x j‖
            ≤ ∑ _j ∈ J, (Real.sqrt n * t ^ 5 / Real.sqrt t) := Finset.sum_le_sum hcol_l1
        _ = Real.sqrt n * t ^ 5 * r / Real.sqrt t := by
              rw [Finset.sum_const, nsmul_eq_mul, ← hcard]; ring
    have hbound1 : ‖∑ j ∈ J, ∑ x : ι, star ((X * K) x j) * (U * Y) x j‖ ≤
        (1 / (Real.sqrt t * Real.sqrt r)) * (Real.sqrt n * t ^ 5 * r / Real.sqrt t) := by
      calc
        ‖∑ j ∈ J, ∑ x : ι, star ((X * K) x j) * (U * Y) x j‖
            ≤ ∑ j ∈ J, ∑ x : ι, ‖(X * K) x j‖ * ‖(U * Y) x j‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
              rw [norm_mul, norm_star]
        _ ≤ ∑ j ∈ J, ∑ x : ι, (1 / (Real.sqrt t * Real.sqrt r)) * ‖(U * Y) x j‖ :=
              Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_right (hXK_entry x j hj) (norm_nonneg _)
        _ = (1 / (Real.sqrt t * Real.sqrt r)) * ∑ j ∈ J, ∑ x : ι, ‖(U * Y) x j‖ := by
              simp_rw [← Finset.mul_sum]
        _ ≤ (1 / (Real.sqrt t * Real.sqrt r)) * (Real.sqrt n * t ^ 5 * r / Real.sqrt t) :=
              mul_le_mul_of_nonneg_left hUY_l1 (by positivity)
    have hbound2 : (1 / (Real.sqrt t * Real.sqrt r)) * (Real.sqrt n * t ^ 5 * r / Real.sqrt t) ≤
        Real.sqrt 2 * r * t := by
      have hsq : ((1 / (Real.sqrt t * Real.sqrt r)) * (Real.sqrt n * t ^ 5 * r / Real.sqrt t)) ^ 2 ≤
          (Real.sqrt 2 * r * t) ^ 2 := by
        have hLHS : ((1 / (Real.sqrt t * Real.sqrt r)) * (Real.sqrt n * t ^ 5 * r / Real.sqrt t)) ^ 2 =
            r ^ 2 * (n * t ^ 8 / r) := by
          have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
          have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
          have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
          field_simp [ne_of_gt hrt_pos, ne_of_gt hrr_pos, ne_of_gt hr_pos]
          rw [show Real.sqrt n ^ 2 = n from hsn, show Real.sqrt t ^ 4 = t ^ 2 by
                calc Real.sqrt t ^ 4 = (Real.sqrt t * Real.sqrt t) ^ 2 := by ring
                  _ = t ^ 2 := by rw [hst],
              show Real.sqrt r ^ 2 = r from hsr]
          ring
        rw [hLHS]
        have hdiv : n * t ^ 8 / r ≤ t ^ 3 := by
          rw [div_le_iff₀ hr_pos]
          have hmul : n * t ^ 5 * t ^ 3 ≤ r * t ^ 3 :=
            mul_le_mul_of_nonneg_right hsmall.le (by positivity)
          linarith
        have ht3 : t ^ 3 ≤ 2 * t ^ 2 := by nlinarith
        have hRHS : (Real.sqrt 2 * r * t) ^ 2 = 2 * r ^ 2 * t ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hRHS]
        nlinarith [sq_nonneg r]
      set lhs := (1 / (Real.sqrt t * Real.sqrt r)) * (Real.sqrt n * t ^ 5 * r / Real.sqrt t)
      set rhs := Real.sqrt 2 * r * t
      have hlhs_nn : 0 ≤ lhs := by positivity
      have hrhs_nn : 0 ≤ rhs := by positivity
      nlinarith
    exact hbound1.trans hbound2

/-- Full-space cross-term bound summed over all flat Hadamard blocks:
`(trace ((X * K)ᴴ * (U * Y))).re ≤ 2 * n * t`. -/
private lemma cross_term_re_bound {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U D G : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hD : Dᴴ * D = 1) (hG : Gᴴ * G = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        (t ^ 5) ^ 2 * ∑ j : ι, v j ^ 2)
    (hl1 : ∀ j : ι, ∑ i : ι, ‖U i j‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * t ^ 5)
    (hcomm : pinchOp D * pinchOp G = pinchOp G * pinchOp D) :
    let K : Matrix ι ι ℂ := Dᴴ * G
    let X : Matrix ι ι ℂ := truncMat D t
    let Y : Matrix ι ι ℂ := truncMat (Uᴴ * G) t
    (Matrix.trace ((X * K)ᴴ * (U * Y))).re ≤ 2 * (Fintype.card ι : ℝ) * t := by
  intro K X Y
  obtain ⟨I, J, hi₀_mem, hcard, hflat, _, hzero_left, hweight⟩ :=
    per_row_flat_block_decomp D G hD hG hcomm
  have htr : Matrix.trace ((X * K)ᴴ * (U * Y)) =
      ∑ j : ι, ∑ x : ι, star ((X * K) x j) * (U * Y) x j := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_apply]
  have hnorm_le : ‖Matrix.trace ((X * K)ᴴ * (U * Y))‖ ≤
      Real.sqrt 2 * (Fintype.card ι : ℝ) * t := by
    rw [htr, ← hweight (fun j => ∑ x : ι, star ((X * K) x j) * (U * Y) x j)]
    calc
      ‖∑ i₀ : ι, (1 / ((I i₀).card : ℂ)) * (∑ j ∈ J i₀, ∑ x : ι, star ((X * K) x j) * (U * Y) x j)‖
          ≤ ∑ i₀ : ι, ‖(1 / ((I i₀).card : ℂ)) *
              (∑ j ∈ J i₀, ∑ x : ι, star ((X * K) x j) * (U * Y) x j)‖ := norm_sum_le _ _
      _ ≤ ∑ _i₀ : ι, (Real.sqrt 2 * t) := by
            refine Finset.sum_le_sum fun i₀ _ => ?_
            rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
            have hr_pos : (0 : ℝ) < ((I i₀).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀_mem i₀⟩)
            have hblk := block_cross_term_bound U D G hU hD hG ht0 ht1 hmix hl1
              (I i₀) (J i₀) ⟨i₀, hi₀_mem i₀⟩ (hcard i₀) (hflat i₀) (hzero_left i₀)
            calc (1 / ((I i₀).card : ℝ)) *
                    ‖∑ j ∈ J i₀, ∑ x : ι, star ((X * K) x j) * (U * Y) x j‖
                ≤ (1 / ((I i₀).card : ℝ)) * (Real.sqrt 2 * ((I i₀).card : ℝ) * t) :=
                  mul_le_mul_of_nonneg_left hblk (by positivity)
              _ = Real.sqrt 2 * t := by field_simp [ne_of_gt hr_pos]
      _ = Real.sqrt 2 * (Fintype.card ι : ℝ) * t := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnt_nn : 0 ≤ (Fintype.card ι : ℝ) * t := by positivity
  calc (Matrix.trace ((X * K)ᴴ * (U * Y))).re
      ≤ ‖Matrix.trace ((X * K)ᴴ * (U * Y))‖ := Complex.re_le_norm _
    _ ≤ Real.sqrt 2 * (Fintype.card ι : ℝ) * t := hnorm_le
    _ ≤ 2 * (Fintype.card ι : ℝ) * t := by nlinarith

/-! ### Section 3: Full-Space Residual Identity and Heavy-Mass Concentration -/

private lemma heavy_mass_bounds_vec {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (hx_norm : ∑ i : ι, ‖x i‖ ^ 2 = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hx_coll : 1 / 4 - t ≤ ∑ i : ι, ‖x i‖ ^ 4) :
    (1 / 4 - 2 * t ≤ ∑ i : ι, ‖if t ≤ ‖x i‖ ^ 2 then x i else 0‖ ^ 4) ∧
    (1 / 2 - 3 * t ≤ ∑ i : ι, ‖if t ≤ ‖x i‖ ^ 2 then x i else 0‖ ^ 2) := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => t ≤ ‖x i‖ ^ 2)
  have hS4_eq : ∑ i : ι, ‖if t ≤ ‖x i‖ ^ 2 then x i else 0‖ ^ 4 = ∑ i ∈ S, ‖x i‖ ^ 4 := by
    have h : ∀ i : ι, ‖if t ≤ ‖x i‖ ^ 2 then x i else 0‖ ^ 4 =
        if t ≤ ‖x i‖ ^ 2 then ‖x i‖ ^ 4 else 0 := fun i => by split_ifs <;> simp
    simp_rw [h, ← Finset.sum_filter]; rfl
  have hS2_eq : ∑ i : ι, ‖if t ≤ ‖x i‖ ^ 2 then x i else 0‖ ^ 2 = ∑ i ∈ S, ‖x i‖ ^ 2 := by
    have h : ∀ i : ι, ‖if t ≤ ‖x i‖ ^ 2 then x i else 0‖ ^ 2 =
        if t ≤ ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0 := fun i => by split_ifs <;> simp
    simp_rw [h, ← Finset.sum_filter]; rfl
  rw [hS4_eq, hS2_eq]
  have hlight : ∑ i ∈ Sᶜ, ‖x i‖ ^ 4 ≤ t := by
    calc ∑ i ∈ Sᶜ, ‖x i‖ ^ 4
        ≤ ∑ i ∈ Sᶜ, t * ‖x i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlt : ‖x i‖ ^ 2 < t := by
            simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
          have hsq : ‖x i‖ ^ 4 = ‖x i‖ ^ 2 * ‖x i‖ ^ 2 := by ring
          rw [hsq]; nlinarith [sq_nonneg ‖x i‖]
      _ = t * ∑ i ∈ Sᶜ, ‖x i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ t * ∑ i : ι, ‖x i‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) ht0.le
      _ = t := by rw [hx_norm, mul_one]
  have hsplit : ∑ i ∈ S, ‖x i‖ ^ 4 + ∑ i ∈ Sᶜ, ‖x i‖ ^ 4 = ∑ i : ι, ‖x i‖ ^ 4 :=
    Finset.sum_add_sum_compl S (fun i => ‖x i‖ ^ 4)
  have h4 : 1 / 4 - 2 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 4 := by linarith
  have h2 : 1 / 2 - 3 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 2 := by
    have hsq_le : ∑ i ∈ S, (‖x i‖ ^ 2) ^ 2 ≤ (∑ i ∈ S, ‖x i‖ ^ 2) ^ 2 :=
      sum_sq_le_sq_sum S (fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _)
    have hpow : ∑ i ∈ S, (‖x i‖ ^ 2) ^ 2 = ∑ i ∈ S, ‖x i‖ ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hpow] at hsq_le
    have hM0 : 0 ≤ ∑ i ∈ S, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlhs : (1 / 2 - 3 * t) ^ 2 ≤ (∑ i ∈ S, ‖x i‖ ^ 2) ^ 2 := by nlinarith
    nlinarith
  exact ⟨h4, h2⟩

private lemma trace_adj_trunc_eq_frob {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix.trace (Aᴴ * truncMat A t) = ((frobNormSq (truncMat A t) : ℝ) : ℂ) := by
  dsimp [frobNormSq]
  simp_rw [Complex.ofReal_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  dsimp [truncMat]
  split_ifs with h
  · exact star_mul_eq_norm_sq (A i j)
  · simp

private lemma residual_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U D G : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hD : Dᴴ * D = 1) (hG : Gᴴ * G = 1)
    (t : ℝ) :
    let K : Matrix ι ι ℂ := Dᴴ * G
    let X : Matrix ι ι ℂ := truncMat D t
    let Y : Matrix ι ι ℂ := truncMat (Uᴴ * G) t
    frobNormSq (G - X * K - U * Y) =
      (Fintype.card ι : ℝ) - frobNormSq X - frobNormSq Y +
        2 * (Matrix.trace ((X * K)ᴴ * (U * Y))).re := by
  intro K X Y
  have hK : Kᴴ * K = 1 := by
    calc Kᴴ * K = (Gᴴ * D) * (Dᴴ * G) := by
          simp [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Gᴴ * (D * Dᴴ) * G := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose D hD]; simpa using hG
  have hDK : D * K = G := by
    calc D * K = (D * Dᴴ) * G := by simp [K, Matrix.mul_assoc]
      _ = G := by rw [unitary_mul_conjTranspose D hD, Matrix.one_mul]
  have htr_G : Matrix.trace (Gᴴ * G) = ((Fintype.card ι : ℝ) : ℂ) := by
    rw [hG]; simp [Matrix.trace]
  have htr_XK : Matrix.trace ((X * K)ᴴ * (X * K)) = ((frobNormSq X : ℝ) : ℂ) := by
    have h2 : Matrix.trace ((X * K)ᴴ * (X * K)) = ((frobNormSq (X * K) : ℝ) : ℂ) := by
      dsimp [frobNormSq]
      simp_rw [Complex.ofReal_sum]
      rw [Finset.sum_comm]
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, star_mul_eq_norm_sq]
    rw [h2, frobNormSq_mul_right_unitary X K hK]
  have htr_UY : Matrix.trace ((U * Y)ᴴ * (U * Y)) = ((frobNormSq Y : ℝ) : ℂ) := by
    have h2 : Matrix.trace ((U * Y)ᴴ * (U * Y)) = ((frobNormSq (U * Y) : ℝ) : ℂ) := by
      dsimp [frobNormSq]
      simp_rw [Complex.ofReal_sum]
      rw [Finset.sum_comm]
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, star_mul_eq_norm_sq]
    rw [h2, frobNormSq_mul_left_unitary U Y hU]
  have htr_G_XK : Matrix.trace (Gᴴ * (X * K)) = ((frobNormSq X : ℝ) : ℂ) := by
    calc Matrix.trace (Gᴴ * (X * K))
        = Matrix.trace (Kᴴ * (Dᴴ * (X * K))) := by
          rw [← hDK, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.trace ((Dᴴ * (X * K)) * Kᴴ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Dᴴ * (X * (K * Kᴴ))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Dᴴ * X) := by
          rw [unitary_mul_conjTranspose K hK, Matrix.mul_one]
      _ = ((frobNormSq X : ℝ) : ℂ) := trace_adj_trunc_eq_frob D t
  have htr_G_UY : Matrix.trace (Gᴴ * (U * Y)) = ((frobNormSq Y : ℝ) : ℂ) := by
    calc Matrix.trace (Gᴴ * (U * Y))
        = Matrix.trace ((Uᴴ * G)ᴴ * Y) := by
          simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((frobNormSq Y : ℝ) : ℂ) := trace_adj_trunc_eq_frob (Uᴴ * G) t
  have htr_adj : ∀ P Q : Matrix ι ι ℂ, (Matrix.trace (Qᴴ * P)).re = (Matrix.trace (Pᴴ * Q)).re := by
    intro P Q
    have h1 : Matrix.trace (Qᴴ * P) = star (Matrix.trace (Pᴴ * Q)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h1, Complex.star_def, Complex.conj_re]
  rw [frobNormSq_eq_re_trace]
  set A := X * K
  set B := U * Y
  have hexp : (G - A - B)ᴴ * (G - A - B) =
      Gᴴ * G + Aᴴ * A + Bᴴ * B - Gᴴ * A - Aᴴ * G - Gᴴ * B - Bᴴ * G + Aᴴ * B + Bᴴ * A := by
    simp only [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add]
  simp only [Complex.add_re, Complex.sub_re]
  rw [htr_adj G A, htr_adj G B, htr_adj A B, htr_G, htr_XK, htr_UY, htr_G_XK, htr_G_UY]
  simp only [Complex.ofReal_re]
  ring

/-! ### Section 4: Good Row/Column Peak Matching and Monomial Unitary Completion -/

/-- Extend a function `f : ι → ι` that is injective on a subset `S : Finset ι` to a full
permutation `σ : Equiv.Perm ι` agreeing with `f` on `S`. -/
private lemma exists_perm_extending_injOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ι) (hinj : Set.InjOn f S) :
    ∃ σ : Equiv.Perm ι, ∀ k ∈ S, σ k = f k := by
  classical
  have hcard_img : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  have hcard_compl : Sᶜ.card = (S.image f)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_img]
  have heq_fintype : Fintype.card {k : ι // k ∈ Sᶜ} = Fintype.card {i : ι // i ∈ (S.image f)ᶜ} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcard_compl
  let e : {k : ι // k ∈ Sᶜ} ≃ {i : ι // i ∈ (S.image f)ᶜ} := Fintype.equivOfCardEq heq_fintype
  let g : ι → ι := fun k =>
    if hk : k ∈ S then f k else (e ⟨k, Finset.mem_compl.mpr hk⟩).1
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    by_cases h1 : k₁ ∈ S <;> by_cases h2 : k₂ ∈ S
    · simp only [g, h1, h2, ↓reduceDIte] at h
      exact hinj h1 h2 h
    · simp only [g, h1, h2, ↓reduceDIte] at h
      have hmem1 : f k₁ ∈ S.image f := Finset.mem_image_of_mem f h1
      have hmem2 : (e ⟨k₂, Finset.mem_compl.mpr h2⟩).1 ∈ (S.image f)ᶜ :=
        (e ⟨k₂, Finset.mem_compl.mpr h2⟩).2
      rw [← h] at hmem2
      exact absurd hmem1 (Finset.mem_compl.mp hmem2)
    · simp only [g, h1, h2, ↓reduceDIte] at h
      have hmem2 : f k₂ ∈ S.image f := Finset.mem_image_of_mem f h2
      have hmem1 : (e ⟨k₁, Finset.mem_compl.mpr h1⟩).1 ∈ (S.image f)ᶜ :=
        (e ⟨k₁, Finset.mem_compl.mpr h1⟩).2
      rw [h] at hmem1
      exact absurd hmem2 (Finset.mem_compl.mp hmem1)
    · simp only [g, h1, h2, ↓reduceDIte] at h
      have he : e ⟨k₁, Finset.mem_compl.mpr h1⟩ = e ⟨k₂, Finset.mem_compl.mpr h2⟩ :=
        Subtype.ext h
      have hsub := e.injective he
      exact congrArg Subtype.val hsub
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_⟩
  intro k hk
  simp [g, hk]

set_option maxHeartbeats 800000 in
/-- Quantitative monomial-unitary approximation for a `t`-truncated unitary matrix whose rows
and columns all have 4th-moment collision `≥ 1/4 - 2t`, heavy mass `≥ 1/2 - 3t`, and total
heavy mass `≤ n/2 + 7nt`. -/
private lemma monomial_approx_of_heavy_trunc {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (M₀ : Matrix ι ι ℂ) (hM₀ : M₀ᴴ * M₀ = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hcol4 : ∀ k : ι, 1 / 4 - 2 * t ≤ ∑ i : ι, ‖truncMat M₀ t i k‖ ^ 4)
    (hcol2 : ∀ k : ι, 1 / 2 - 3 * t ≤ ∑ i : ι, ‖truncMat M₀ t i k‖ ^ 2)
    (hrow2 : ∀ i : ι, 1 / 2 - 3 * t ≤ ∑ k : ι, ‖truncMat M₀ t i k‖ ^ 2)
    (hfrob : frobNormSq (truncMat M₀ t) ≤ (Fintype.card ι : ℝ) / 2 + 7 * (Fintype.card ι : ℝ) * t) :
    ∃ P : Matrix ι ι ℂ,
      IsMonomialUnitary P ∧
      frobNormSq (truncMat M₀ t - (1 / (Real.sqrt 2 : ℂ)) • P) ≤
        1200 * (Fintype.card ι : ℝ) * t := by
  classical
  set Z : Matrix ι ι ℂ := truncMat M₀ t
  set n : ℝ := (Fintype.card ι : ℝ)
  let c : ι → ℝ := fun k => ∑ i : ι, ‖Z i k‖ ^ 2
  let r : ι → ℝ := fun i => ∑ k : ι, ‖Z i k‖ ^ 2
  have hc_le1 : ∀ k : ι, c k ≤ 1 := fun k => by
    calc c k ≤ ∑ i : ι, ‖M₀ i k‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by dsimp [Z, truncMat]; split_ifs <;> simp [sq_nonneg]
      _ = 1 := sum_norm_sq_col_unitary M₀ hM₀ k
  have hr_le1 : ∀ i : ι, r i ≤ 1 := fun i => by
    calc r i ≤ ∑ k : ι, ‖M₀ i k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => by dsimp [Z, truncMat]; split_ifs <;> simp [sq_nonneg]
      _ = 1 := sum_norm_sq_row_unitary M₀ hM₀ i
  have hsum_c : ∑ k : ι, c k = frobNormSq Z := by
    dsimp [c, frobNormSq]; rw [Finset.sum_comm]
  have hsum_r : ∑ i : ι, r i = frobNormSq Z := rfl
  let d : ι → ℝ := fun k => c k - (1 / 2 - 3 * t)
  have hd_nn : ∀ k : ι, 0 ≤ d k := fun k => sub_nonneg.mpr (hcol2 k)
  have hsum_d : ∑ k : ι, d k ≤ 10 * n * t := by
    have h1 : ∑ k : ι, d k = ∑ k : ι, c k - n * (1 / 2 - 3 * t) := by
      dsimp [d]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, hsum_c]; linarith
  have hsum_dr : ∑ i : ι, (r i - (1 / 2 - 3 * t)) ≤ 10 * n * t := by
    have h1 : ∑ i : ι, (r i - (1 / 2 - 3 * t)) = ∑ i : ι, r i - n * (1 / 2 - 3 * t) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, hsum_r]; linarith
  -- Good and bad columns / rows
  let G_col : Finset ι := Finset.univ.filter (fun k => c k ≤ 3 / 5)
  let B_col : Finset ι := G_colᶜ
  let G_row : Finset ι := Finset.univ.filter (fun i => r i ≤ 3 / 5)
  let B_row : Finset ι := G_rowᶜ
  have hB_col_card : (B_col.card : ℝ) ≤ 100 * n * t := by
    have h1 : (1 / 10 : ℝ) * (B_col.card : ℝ) ≤ ∑ k ∈ B_col, d k := by
      calc (1 / 10 : ℝ) * (B_col.card : ℝ) = ∑ _k ∈ B_col, (1 / 10 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ B_col, d k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hgt : 3 / 5 < c k := by
              simpa [B_col, G_col, Finset.mem_compl, Finset.mem_filter] using hk
            dsimp [d]; linarith
    have h2 : ∑ k ∈ B_col, d k ≤ ∑ k : ι, d k :=
      Finset.sum_le_univ_sum_of_nonneg hd_nn
    linarith
  have hB_row_card : (B_row.card : ℝ) ≤ 100 * n * t := by
    have h1 : (1 / 10 : ℝ) * (B_row.card : ℝ) ≤ ∑ i ∈ B_row, (r i - (1 / 2 - 3 * t)) := by
      calc (1 / 10 : ℝ) * (B_row.card : ℝ) = ∑ _i ∈ B_row, (1 / 10 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ B_row, (r i - (1 / 2 - 3 * t)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hgt : 3 / 5 < r i := by
              simpa [B_row, G_row, Finset.mem_compl, Finset.mem_filter] using hi
            linarith
    have h2 : ∑ i ∈ B_row, (r i - (1 / 2 - 3 * t)) ≤ ∑ i : ι, (r i - (1 / 2 - 3 * t)) :=
      Finset.sum_le_univ_sum_of_nonneg fun i => sub_nonneg.mpr (hrow2 i)
    linarith
  -- Columnwise peak index `f k` and peak mass `p k = ‖Z (f k) k‖²`
  have hpeak_ex : ∀ k : ι, ∃ i₀ : ι, ∀ i : ι, ‖Z i k‖ ^ 2 ≤ ‖Z i₀ k‖ ^ 2 := fun k => by
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
      (fun i => ‖Z i k‖ ^ 2) Finset.univ_nonempty
    exact ⟨i₀, fun i => hmax i (Finset.mem_univ i)⟩
  choose f hf_max using hpeak_ex
  let p : ι → ℝ := fun k => ‖Z (f k) k‖ ^ 2
  have hp_le_c : ∀ k : ι, p k ≤ c k := fun k =>
    Finset.single_le_sum (f := fun i => ‖Z i k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (f k))
  have hp_mul_c : ∀ k : ι, 1 / 4 - 2 * t ≤ p k * c k := fun k => by
    calc 1 / 4 - 2 * t ≤ ∑ i : ι, ‖Z i k‖ ^ 4 := hcol4 k
      _ ≤ ∑ i : ι, p k * ‖Z i k‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hsq : ‖Z i k‖ ^ 4 = ‖Z i k‖ ^ 2 * ‖Z i k‖ ^ 2 := by ring
            rw [hsq]
            exact mul_le_mul_of_nonneg_right (hf_max k i) (sq_nonneg _)
      _ = p k * c k := by rw [← Finset.mul_sum]
  have hp_gt_good : ∀ k ∈ G_col, 2 / 5 < p k := by
    intro k hk
    have hcle : c k ≤ 3 / 5 := (Finset.mem_filter.mp hk).2
    have h1 := hp_mul_c k
    have hp_nn : 0 ≤ p k := sq_nonneg _
    nlinarith
  -- Good columns landing in good rows: `f` is injective on `S`
  let S : Finset ι := G_col.filter (fun k => f k ∈ G_row)
  have hf_injOn : Set.InjOn f S := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    by_contra hne
    have hk₁G : k₁ ∈ G_col := (Finset.mem_filter.mp hk₁).1
    have hk₂G : k₂ ∈ G_col := (Finset.mem_filter.mp hk₂).1
    have hiG : f k₁ ∈ G_row := (Finset.mem_filter.mp hk₁).2
    have hrle : r (f k₁) ≤ 3 / 5 := (Finset.mem_filter.mp hiG).2
    have hpair : p k₁ + p k₂ ≤ r (f k₁) := by
      have hsub : ({k₁, k₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k => ‖Z (f k₁) k‖ ^ 2) (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_pair hne] at hsum_le
      dsimp [p, r]
      rw [← hfeq]
      exact hsum_le
    linarith [hp_gt_good k₁ hk₁G, hp_gt_good k₂ hk₂G]
  -- Bound `|C_bad|` where `C_bad = G_col.filter (fun k => f k ∈ B_row)`
  let C_bad : Finset ι := G_col.filter (fun k => f k ∈ B_row)
  have hC_bad_card : (C_bad.card : ℝ) ≤ 250 * n * t := by
    have hlow : (2 / 5 : ℝ) * (C_bad.card : ℝ) ≤ ∑ k ∈ C_bad, p k := by
      calc (2 / 5 : ℝ) * (C_bad.card : ℝ) = ∑ _k ∈ C_bad, (2 / 5 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ C_bad, p k :=
            Finset.sum_le_sum fun k hk => (hp_gt_good k (Finset.mem_filter.mp hk).1).le
    have hup : ∑ k ∈ C_bad, p k ≤ (B_row.card : ℝ) := by
      have hfib : ∑ k ∈ C_bad, p k =
          ∑ i ∈ B_row, ∑ k ∈ C_bad.filter (fun k => f k = i), ‖Z i k‖ ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun k hk => (Finset.mem_filter.mp hk).2)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
        dsimp [p]
        rw [(Finset.mem_filter.mp hk).2]
      rw [hfib]
      calc ∑ i ∈ B_row, ∑ k ∈ C_bad.filter (fun k => f k = i), ‖Z i k‖ ^ 2
          ≤ ∑ i ∈ B_row, r i := Finset.sum_le_sum fun i _ =>
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ ∑ _i ∈ B_row, (1 : ℝ) := Finset.sum_le_sum fun i _ => hr_le1 i
        _ = (B_row.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hSc_card : (Sᶜ.card : ℝ) ≤ 350 * n * t := by
    have hsub : Sᶜ ⊆ B_col ∪ C_bad := by
      intro k hk
      simp only [Finset.mem_union, B_col, C_bad, Finset.mem_compl, Finset.mem_filter]
      by_cases hG : k ∈ G_col
      · right
        refine ⟨hG, ?_⟩
        have hnotS : k ∉ S := Finset.mem_compl.mp hk
        exact Finset.mem_compl.mpr fun hrow => hnotS (Finset.mem_filter.mpr ⟨hG, hrow⟩)
      · left; exact hG
    have hle : Sᶜ.card ≤ B_col.card + C_bad.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast : (Sᶜ.card : ℝ) ≤ (B_col.card : ℝ) + (C_bad.card : ℝ) := by exact_mod_cast hle
    linarith
  -- Extend `f` on `S` to a full permutation `σ` and normalize peak phases
  obtain ⟨σ, hσ⟩ := exists_perm_extending_injOn S f hf_injOn
  let φ : ι → ℂ := fun k => if Z (σ k) k = 0 then 1 else Z (σ k) k / (‖Z (σ k) k‖ : ℂ)
  have hφ_norm : ∀ k : ι, ‖φ k‖ = 1 := by
    intro k
    dsimp [φ]
    split_ifs with h0
    · simp
    · have hpos : 0 < ‖Z (σ k) k‖ := norm_pos_iff.mpr h0
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  let P : Matrix ι ι ℂ := fun i k => if i = σ k then φ k else 0
  have hP_mon : IsMonomialUnitary P := ⟨σ, φ, hφ_norm, fun _ _ => rfl⟩
  refine ⟨P, hP_mon, ?_⟩
  -- Bound `frobNormSq (Z - (1 / √2) • P)` column by column over `S` and `Sᶜ`
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcol_bad : ∀ k : ι,
      ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2 ≤ 3 := by
    intro k
    calc ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2
        ≤ ∑ i : ι, 2 * (‖Z i k‖ ^ 2 + ‖(1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => norm_sub_sq_le_two _ _
      _ = 2 * (c k + ∑ i : ι, ‖(1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (c k + 1 / 2) := by
          congr 2
          rw [Finset.sum_eq_single (σ k)]
          · simp only [P, ↓reduceIte, norm_mul, norm_div, norm_one, Complex.norm_real,
              Real.norm_of_nonneg hsqrt2_pos.le, hφ_norm k, mul_one, div_pow, one_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          · intro i _ hi; simp [P, hi]
          · intro hmem; exact absurd (Finset.mem_univ (σ k)) hmem
      _ ≤ 3 := by linarith [hc_le1 k]
  have hcol_good : ∀ k ∈ S,
      ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2 ≤ 6 * d k + 3 * t := by
    intro k hk
    have hkG : k ∈ G_col := (Finset.mem_filter.mp hk).1
    have hcle : c k ≤ 3 / 5 := (Finset.mem_filter.mp hkG).2
    have hσk : σ k = f k := hσ k hk
    have hp_gt : 2 / 5 < p k := hp_gt_good k hkG
    have hZ_ne : Z (σ k) k ≠ 0 := by
      intro h0
      have : p k = 0 := by dsimp [p]; rw [← hσk, h0]; simp
      linarith
    have hZ_pos : 0 < ‖Z (σ k) k‖ := norm_pos_iff.mpr hZ_ne
    have hnorm_peak : ‖Z (σ k) k - (1 / (Real.sqrt 2 : ℂ)) * φ k‖ ^ 2 =
        (‖Z (σ k) k‖ - 1 / Real.sqrt 2) ^ 2 := by
      have hfactor : Z (σ k) k - (1 / (Real.sqrt 2 : ℂ)) * φ k =
          (((‖Z (σ k) k‖ - 1 / Real.sqrt 2 : ℝ) : ℂ)) * φ k := by
        have hZ_eq : Z (σ k) k = ((‖Z (σ k) k‖ : ℝ) : ℂ) * φ k := by
          dsimp [φ]
          rw [if_neg hZ_ne]
          have hne : (‖Z (σ k) k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
          field_simp [hne]
        conv_lhs => rw [hZ_eq]
        push_cast; ring
      rw [hfactor, norm_mul, hφ_norm k, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsplit : ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2 =
        (‖Z (σ k) k‖ - 1 / Real.sqrt 2) ^ 2 + (c k - p k) := by
      have h1 : ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2 =
          ‖Z (σ k) k - (1 / (Real.sqrt 2 : ℂ)) * φ k‖ ^ 2 +
            ∑ i ∈ Finset.univ.erase (σ k), ‖Z i k‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ k))]
        congr 1
        · simp [P]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ σ k := (Finset.mem_erase.mp hi).1
          simp [P, hne]
      have h2 : ∑ i ∈ Finset.univ.erase (σ k), ‖Z i k‖ ^ 2 = c k - p k := by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset ι)
          (fun i => ‖Z i k‖ ^ 2) (Finset.mem_univ (σ k))
        have hpk : ‖Z (σ k) k‖ ^ 2 = p k := by rw [hσk]
        dsimp [c]; linarith
      rw [h1, hnorm_peak, h2]
    rw [hsplit]
    -- Bound `c k - p k ≤ 3 * d k`
    have hcp : c k - p k ≤ 3 * d k := by
      have h1 : c k * (c k - p k) ≤ c k ^ 2 - (1 / 4 - 2 * t) := by
        linarith [hp_mul_c k]
      have h2 : (2 / 5 : ℝ) * (c k - p k) ≤ c k * (c k - p k) := by
        have hck_ge : 2 / 5 ≤ c k := by linarith [hcol2 k]
        have hcp_nn : 0 ≤ c k - p k := sub_nonneg.mpr (hp_le_c k)
        nlinarith
      have h3 : c k ^ 2 - (1 / 4 - 2 * t) ≤ (6 / 5 : ℝ) * d k := by
        have hc_eq : c k = 1 / 2 - 3 * t + d k := by dsimp [d]; ring
        have hd_le : d k ≤ 1 / 5 := by linarith
        rw [hc_eq]
        nlinarith [hd_nn k]
      linarith
    -- Bound `(‖Z (σ k) k‖ - 1 / √2)² ≤ 3 * d k + 3 * t`
    have hpeak_diff : (‖Z (σ k) k‖ - 1 / Real.sqrt 2) ^ 2 ≤ 3 * d k + 3 * t := by
      have hp_eq : ‖Z (σ k) k‖ ^ 2 = p k := by rw [hσk]
      have hdiff_sq : (‖Z (σ k) k‖ - 1 / Real.sqrt 2) * (‖Z (σ k) k‖ + 1 / Real.sqrt 2) =
          p k - 1 / 2 := by
        have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [hp_eq, hsq2]
      have hsum_ge : 1 / Real.sqrt 2 ≤ ‖Z (σ k) k‖ + 1 / Real.sqrt 2 := by
        linarith [norm_nonneg (Z (σ k) k)]
      have hsq_le : (‖Z (σ k) k‖ - 1 / Real.sqrt 2) ^ 2 ≤ 2 * (p k - 1 / 2) ^ 2 := by
        have hmul_sq : ((‖Z (σ k) k‖ - 1 / Real.sqrt 2) * (1 / Real.sqrt 2)) ^ 2 ≤
            ((‖Z (σ k) k‖ - 1 / Real.sqrt 2) * (‖Z (σ k) k‖ + 1 / Real.sqrt 2)) ^ 2 := by
          rw [mul_pow, mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith [div_nonneg zero_le_one hsqrt2_pos.le]
        rw [hdiff_sq, mul_pow, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hmul_sq
        linarith
      have hp_abs_le_half : |p k - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [hp_le_c k]
      have hsq_to_abs : 2 * (p k - 1 / 2) ^ 2 ≤ |p k - 1 / 2| := by
        have h1 : 2 * |p k - 1 / 2| ≤ 1 := by linarith [hp_abs_le_half]
        calc 2 * (p k - 1 / 2) ^ 2 = (2 * |p k - 1 / 2|) * |p k - 1 / 2| := by
              rw [← sq_abs (p k - 1 / 2)]; ring
          _ ≤ 1 * |p k - 1 / 2| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = |p k - 1 / 2| := one_mul _
      have habs_le : |p k - 1 / 2| ≤ 3 * d k + 3 * t := by
        rw [abs_le]
        have h1 : -(3 * d k + 3 * t) ≤ p k - 1 / 2 := by
          have hcol2k : 1 / 2 - 3 * t ≤ c k := hcol2 k
          linarith [hcp]
        have h2 : p k - 1 / 2 ≤ 3 * d k + 3 * t := by
          have hd_eq : d k = c k - (1 / 2 - 3 * t) := rfl
          linarith [hp_le_c k, hd_nn k]
        exact ⟨h1, h2⟩
      exact hsq_le.trans (hsq_to_abs.trans habs_le)
    linarith
  -- Sum over `S` and `Sᶜ`
  have hfrob_eq : frobNormSq (Z - (1 / (Real.sqrt 2 : ℂ)) • P) =
      ∑ k ∈ S, ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2 +
      ∑ k ∈ Sᶜ, ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2 := by
    dsimp [frobNormSq]
    rw [Finset.sum_comm, ← Finset.sum_add_sum_compl S]
  rw [hfrob_eq]
  have hS_sum : ∑ k ∈ S, ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2 ≤ 63 * n * t := by
    calc ∑ k ∈ S, ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2
        ≤ ∑ k ∈ S, (6 * d k + 3 * t) := Finset.sum_le_sum hcol_good
      _ ≤ ∑ k : ι, (6 * d k + 3 * t) :=
            Finset.sum_le_univ_sum_of_nonneg fun k => by linarith [hd_nn k]
      _ = 6 * (∑ k : ι, d k) + 3 * n * t := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]; ring
      _ ≤ 63 * n * t := by linarith
  have hSc_sum : ∑ k ∈ Sᶜ, ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2 ≤ 1050 * n * t := by
    calc ∑ k ∈ Sᶜ, ∑ i : ι, ‖Z i k - (1 / (Real.sqrt 2 : ℂ)) * P i k‖ ^ 2
        ≤ ∑ _k ∈ Sᶜ, (3 : ℝ) := Finset.sum_le_sum fun k _ => hcol_bad k
      _ = 3 * (Sᶜ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1050 * n * t := by linarith
  linarith

/-! ### Section 5: Midpoint and Skew-Hermitian Defect Assembly -/

/-- From midpoint error `frobNormSq (D - T) ≤ E` with `T = (1 / √2) • (P + Q')` and
unitary `D, P, Q'`, the skew-Hermitian defect of `V = Pᴴ * Q'` satisfies
`frobNormSq (V + Vᴴ) ≤ 24 * E`. -/
private lemma skew_defect_from_midpoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D P Q' : Matrix ι ι ℂ) (hD : Dᴴ * D = 1) (hP : Pᴴ * P = 1) (hQ' : Q'ᴴ * Q' = 1) :
    let T : Matrix ι ι ℂ := (1 / (Real.sqrt 2 : ℂ)) • (P + Q')
    let V : Matrix ι ι ℂ := Pᴴ * Q'
    frobNormSq (V + Vᴴ) ≤ 24 * frobNormSq (D - T) := by
  intro T V
  set c2 : ℂ := (Real.sqrt 2 : ℂ)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc2_ne : c2 ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne'
  have hc2_star : star c2 = c2 := by simp [c2]
  have hc2_sq : c2 ^ 2 = 2 := by
    dsimp [c2]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnorm_c2 : ‖c2‖ ^ 2 = 2 := by
    dsimp [c2]
    rw [Complex.norm_real, Real.norm_of_nonneg hsqrt2_pos.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let R : Matrix ι ι ℂ := T - D
  have hT_adj : Tᴴ = (1 / c2) • (Pᴴ + Q'ᴴ) := by
    ext i j
    simp [T, Matrix.conjTranspose_apply, c2]
    ring
  have hT_gram : Tᴴ * T = 1 + ((2 : ℂ)⁻¹) • (V + Vᴴ) := by
    rw [hT_adj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hinv : (1 / c2) * (1 / c2) = (2 : ℂ)⁻¹ := by
      field_simp [hc2_ne]
      exact hc2_sq.symm
    rw [hinv, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP, hQ']
    have hQP : Q'ᴴ * P = Vᴴ := by
      simp [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hQP]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, V]
    ring
  have hV_id : V + Vᴴ = c2 • (Pᴴ * R) + c2 • (Q'ᴴ * R) + (2 : ℂ) • (Rᴴ * D) := by
    have hdiff : Tᴴ * T - 1 = Tᴴ * R + Rᴴ * D := by
      calc Tᴴ * T - 1 = Tᴴ * T - Dᴴ * D := by rw [hD]
        _ = Tᴴ * (T - D) + (Tᴴ - Dᴴ) * D := by
              rw [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = Tᴴ * R + Rᴴ * D := by
              have hR_adj : Rᴴ = Tᴴ - Dᴴ := by simp [R]
              rw [← hR_adj]
    have h2 : V + Vᴴ = (2 : ℂ) • (Tᴴ * T - 1) := by
      rw [hT_gram]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h2, hdiff, smul_add, hT_adj, Matrix.smul_mul, Matrix.add_mul, smul_smul, smul_add]
    have h2inv : (2 : ℂ) * (1 / c2) = c2 := by
      field_simp [hc2_ne]
      exact hc2_sq.symm
    rw [h2inv, add_assoc]
  have hPR : frobNormSq (Pᴴ * R) = frobNormSq R := by
    have hP' : (Pᴴ)ᴴ * Pᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact unitary_mul_conjTranspose P hP
    exact frobNormSq_mul_left_unitary Pᴴ R hP'
  have hQ'R : frobNormSq (Q'ᴴ * R) = frobNormSq R := by
    have hQ'' : (Q'ᴴ)ᴴ * Q'ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact unitary_mul_conjTranspose Q' hQ'
    exact frobNormSq_mul_left_unitary Q'ᴴ R hQ''
  have hRD : frobNormSq (Rᴴ * D) = frobNormSq R := by
    rw [frobNormSq_mul_right_unitary Rᴴ D hD, frobNormSq_conjTranspose]
  have hR_eq : frobNormSq R = frobNormSq (D - T) := by
    dsimp [frobNormSq, R]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sub_rev]
  calc frobNormSq (V + Vᴴ)
      ≤ ∑ i : ι, ∑ j : ι, 3 * (‖(c2 • (Pᴴ * R)) i j‖ ^ 2 +
          ‖(c2 • (Q'ᴴ * R)) i j‖ ^ 2 + ‖((2 : ℂ) • (Rᴴ * D)) i j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [hV_id]
        exact norm_add_three_sq_le _ _ _
    _ = 3 * (2 * frobNormSq (Pᴴ * R) + 2 * frobNormSq (Q'ᴴ * R) + 4 * frobNormSq (Rᴴ * D)) := by
        have hterm : ∀ i j : ι,
            ‖(c2 • (Pᴴ * R)) i j‖ ^ 2 + ‖(c2 • (Q'ᴴ * R)) i j‖ ^ 2 +
              ‖((2 : ℂ) • (Rᴴ * D)) i j‖ ^ 2 =
            2 * ‖(Pᴴ * R) i j‖ ^ 2 + 2 * ‖(Q'ᴴ * R) i j‖ ^ 2 + 4 * ‖(Rᴴ * D) i j‖ ^ 2 := by
          intro i j
          simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, hnorm_c2]
          norm_num
        simp_rw [hterm]
        dsimp [frobNormSq]
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 24 * frobNormSq (D - T) := by
        rw [hPR, hQ'R, hRD, hR_eq]; ring

/-- Main quantitative all-rank midpoint and skew-Hermitian rigidity theorem for sparse
expanding unitaries under arbitrary-rank commuting MASA pinching repair. -/
theorem all_rank_midpoint_skew_rigidity_core :
    ∃ A : ℝ, 0 < A ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
        (U D G : Matrix ι ι ℂ),
        Uᴴ * U = 1 → Dᴴ * D = 1 → Gᴴ * G = 1 →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 / 1000 →
        (∀ v : ι → ℝ,
          ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
            (t ^ 5) ^ 2 * ∑ j : ι, v j ^ 2) →
        (∀ j : ι, ∑ i : ι, ‖U i j‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * t ^ 5) →
        pinchOp D * pinchOp G = pinchOp G * pinchOp D →
        repairDist U D G ^ 2 ≤ 3 / 4 + t →
        ∃ P Q : Matrix ι ι ℂ,
          IsMonomialUnitary P ∧ IsMonomialUnitary Q ∧
          let K : Matrix ι ι ℂ := Dᴴ * G
          let V : Matrix ι ι ℂ := Pᴴ * U * Q * Kᴴ
          frobNormSq (D - (1 / (Real.sqrt 2 : ℂ)) • (P + U * Q * Kᴴ)) +
            frobNormSq (V + Vᴴ) ≤ A * (Fintype.card ι : ℝ) * t := by
  refine ⟨200000, by norm_num, ?_⟩
  intro ι _ _ _ U D G hU hD hG t ht0 ht1 hmix hl1 hcomm hdist
  set n : ℝ := (Fintype.card ι : ℝ)
  set K : Matrix ι ι ℂ := Dᴴ * G
  set X : Matrix ι ι ℂ := truncMat D t
  set Y : Matrix ι ι ℂ := truncMat (Uᴴ * G) t
  have h1_unit : (1 : Matrix ι ι ℂ)ᴴ * (1 : Matrix ι ι ℂ) = 1 := by simp
  have hK : Kᴴ * K = 1 := by
    calc Kᴴ * K = (Gᴴ * D) * (Dᴴ * G) := by
          simp [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Gᴴ * (D * Dᴴ) * G := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose D hD]; simpa using hG
  have hUG : (Uᴴ * G)ᴴ * (Uᴴ * G) = 1 := by
    calc (Uᴴ * G)ᴴ * (Uᴴ * G) = (Gᴴ * U) * (Uᴴ * G) := by
          simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Gᴴ * (U * Uᴴ) * G := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose U hU]; simpa using hG
  have hdI_sq : ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp D‖ ^ 2 ≤ 3 / 4 + t := by
    have hle : ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp D‖ ≤ repairDist U D G := le_max_left _ _
    nlinarith [norm_nonneg (pinchOp (1 : Matrix ι ι ℂ) - pinchOp D)]
  have hdU_sq : ‖pinchOp U - pinchOp G‖ ^ 2 ≤ 3 / 4 + t := by
    have hle : ‖pinchOp U - pinchOp G‖ ≤ repairDist U D G := le_max_right _ _
    nlinarith [norm_nonneg (pinchOp U - pinchOp G)]
  -- Row and column heavy-mass lower bounds for `X` and `Y`
  have hX_col : ∀ k : ι,
      (1 / 4 - 2 * t ≤ ∑ i : ι, ‖X i k‖ ^ 4) ∧ (1 / 2 - 3 * t ≤ ∑ i : ι, ‖X i k‖ ^ 2) := by
    intro k
    have hcoll := col_collision_sum_ge_of_opNorm_sq_le (1 : Matrix ι ι ℂ) D h1_unit hD hdI_sq k
    simp only [Matrix.conjTranspose_one, Matrix.one_mul] at hcoll
    exact heavy_mass_bounds_vec (fun i => D i k) (sum_norm_sq_col_unitary D hD k) ht0 ht1
      (by linarith)
  have hX_row : ∀ i : ι, 1 / 2 - 3 * t ≤ ∑ k : ι, ‖X i k‖ ^ 2 := by
    intro i
    have hcoll := row_collision_sum_ge_of_opNorm_sq_le (1 : Matrix ι ι ℂ) D h1_unit hD hdI_sq i
    simp only [Matrix.conjTranspose_one, Matrix.one_mul] at hcoll
    exact (heavy_mass_bounds_vec (fun k => D i k) (sum_norm_sq_row_unitary D hD i) ht0 ht1
      (by linarith)).2
  have hY_col : ∀ l : ι,
      (1 / 4 - 2 * t ≤ ∑ j : ι, ‖Y j l‖ ^ 4) ∧ (1 / 2 - 3 * t ≤ ∑ j : ι, ‖Y j l‖ ^ 2) := by
    intro l
    have hcoll := col_collision_sum_ge_of_opNorm_sq_le U G hU hG hdU_sq l
    exact heavy_mass_bounds_vec (fun j => (Uᴴ * G) j l) (sum_norm_sq_col_unitary (Uᴴ * G) hUG l)
      ht0 ht1 (by linarith)
  have hY_row : ∀ j : ι, 1 / 2 - 3 * t ≤ ∑ l : ι, ‖Y j l‖ ^ 2 := by
    intro j
    have hcoll := row_collision_sum_ge_of_opNorm_sq_le U G hU hG hdU_sq j
    exact (heavy_mass_bounds_vec (fun l => (Uᴴ * G) j l) (sum_norm_sq_row_unitary (Uᴴ * G) hUG j)
      ht0 ht1 (by linarith)).2
  have hX_frob_ge : n * (1 / 2 - 3 * t) ≤ frobNormSq X := by
    dsimp [frobNormSq]; rw [Finset.sum_comm]
    calc n * (1 / 2 - 3 * t) = ∑ _k : ι, (1 / 2 - 3 * t) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ k : ι, ∑ i : ι, ‖X i k‖ ^ 2 := Finset.sum_le_sum fun k _ => (hX_col k).2
  have hY_frob_ge : n * (1 / 2 - 3 * t) ≤ frobNormSq Y := by
    dsimp [frobNormSq]; rw [Finset.sum_comm]
    calc n * (1 / 2 - 3 * t) = ∑ _l : ι, (1 / 2 - 3 * t) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ l : ι, ∑ j : ι, ‖Y j l‖ ^ 2 := Finset.sum_le_sum fun l _ => (hY_col l).2
  -- Full-space residual & cross-term bound
  have hcross := cross_term_re_bound U D G hU hD hG ht0 ht1 hmix hl1 hcomm
  have hres_id := residual_identity U D G hU hD hG t
  have hres_nn : 0 ≤ frobNormSq (G - X * K - U * Y) := frobNormSq_nonneg _
  have hab_le : frobNormSq X + frobNormSq Y ≤ n + 4 * n * t := by linarith
  have hX_frob_le : frobNormSq X ≤ n / 2 + 7 * n * t := by linarith
  have hY_frob_le : frobNormSq Y ≤ n / 2 + 7 * n * t := by linarith
  have hres_le : frobNormSq (G - X * K - U * Y) ≤ 10 * n * t := by linarith
  -- Extract monomial unitaries `P` and `Q` approximating `√2 X` and `√2 Y`
  obtain ⟨P, hP_mon, hP_approx⟩ := monomial_approx_of_heavy_trunc D hD ht0 ht1
    (fun k => (hX_col k).1) (fun k => (hX_col k).2) hX_row hX_frob_le
  obtain ⟨Q, hQ_mon, hQ_approx⟩ := monomial_approx_of_heavy_trunc (Uᴴ * G) hUG ht0 ht1
    (fun l => (hY_col l).1) (fun l => (hY_col l).2) hY_row hY_frob_le
  refine ⟨P, Q, hP_mon, hQ_mon, ?_⟩
  set c2inv : ℂ := 1 / (Real.sqrt 2 : ℂ)
  set T : Matrix ι ι ℂ := c2inv • (P + U * Q * Kᴴ)
  set Q' : Matrix ι ι ℂ := U * Q * Kᴴ
  set V : Matrix ι ι ℂ := Pᴴ * U * Q * Kᴴ
  -- Bound `frobNormSq (D - T) ≤ 7230 * n * t`
  have hDT_eq : D - T = (G - c2inv • (P * K + U * Q)) * Kᴴ := by
    have hGK : G * Kᴴ = D := by
      calc G * Kᴴ = G * (Gᴴ * D) := by
            simp [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = (G * Gᴴ) * D := by rw [Matrix.mul_assoc]
        _ = D := by rw [unitary_mul_conjTranspose G hG, Matrix.one_mul]
    rw [Matrix.sub_mul, hGK, Matrix.smul_mul, Matrix.add_mul,
      Matrix.mul_assoc P K Kᴴ, unitary_mul_conjTranspose K hK, Matrix.mul_one]
  have hKh_unit : (Kᴴ)ᴴ * Kᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact unitary_mul_conjTranspose K hK
  have hDT_frob : frobNormSq (D - T) ≤ 7230 * n * t := by
    rw [hDT_eq, frobNormSq_mul_right_unitary _ Kᴴ hKh_unit]
    have hdecomp : G - c2inv • (P * K + U * Q) =
        (G - X * K - U * Y) + (X - c2inv • P) * K + U * (Y - c2inv • Q) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      abel
    have htri : frobNormSq (G - c2inv • (P * K + U * Q)) ≤
        3 * (frobNormSq (G - X * K - U * Y) +
          frobNormSq ((X - c2inv • P) * K) +
          frobNormSq (U * (Y - c2inv • Q))) := by
      dsimp [frobNormSq]
      calc ∑ i : ι, ∑ j : ι, ‖(G - c2inv • (P * K + U * Q)) i j‖ ^ 2
          ≤ ∑ i : ι, ∑ j : ι, 3 * (‖(G - X * K - U * Y) i j‖ ^ 2 +
              ‖((X - c2inv • P) * K) i j‖ ^ 2 + ‖(U * (Y - c2inv • Q)) i j‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [hdecomp]
            exact norm_add_three_sq_le _ _ _
        _ = 3 * ((∑ i : ι, ∑ j : ι, ‖(G - X * K - U * Y) i j‖ ^ 2) +
              (∑ i : ι, ∑ j : ι, ‖((X - c2inv • P) * K) i j‖ ^ 2) +
              (∑ i : ι, ∑ j : ι, ‖(U * (Y - c2inv • Q)) i j‖ ^ 2)) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [frobNormSq_mul_right_unitary _ K hK, frobNormSq_mul_left_unitary U _ hU] at htri
    linarith
  -- Bound `frobNormSq (V + Vᴴ) ≤ 24 * frobNormSq (D - T)`
  have hP_unit : Pᴴ * P = 1 := isMonomialUnitary_unitary P hP_mon
  have hQ_unit : Qᴴ * Q = 1 := isMonomialUnitary_unitary Q hQ_mon
  have hQ'_unit : Q'ᴴ * Q' = 1 := by
    calc Q'ᴴ * Q' = (K * Qᴴ * Uᴴ) * (U * Q * Kᴴ) := by
          simp [Q', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = K * Qᴴ * (Uᴴ * U) * Q * Kᴴ := by simp [Matrix.mul_assoc]
      _ = K * (Qᴴ * Q) * Kᴴ := by rw [hU]; simp [Matrix.mul_assoc]
      _ = K * Kᴴ := by rw [hQ_unit, Matrix.mul_one]
      _ = 1 := unitary_mul_conjTranspose K hK
  have hV_eq : V = Pᴴ * Q' := by simp [V, Q', Matrix.mul_assoc]
  have hskew : frobNormSq (V + Vᴴ) ≤ 24 * frobNormSq (D - T) := by
    rw [hV_eq]
    exact skew_defect_from_midpoint D P Q' hD hP_unit hQ'_unit
  linarith

end HelperMidpoint
