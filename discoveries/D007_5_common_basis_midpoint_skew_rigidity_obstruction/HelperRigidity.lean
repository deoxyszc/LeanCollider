import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace HelperRigidity

open scoped BigOperators Matrix InnerProductSpace

/-! ### Elementary complex and real helpers -/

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

private lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) : A * Aᴴ = 1 :=
  mul_eq_one_comm.mp hA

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

private lemma norm_add_three_sq_le (u v w : ℂ) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    linarith [norm_add_le (u + v) w, norm_add_le u v]
  have hsq : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 := by
    nlinarith [norm_nonneg (u + v + w), norm_nonneg u, norm_nonneg v, norm_nonneg w]
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]

private lemma sum_ite_mem_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid α]
    (S : Finset ι) (f : ι → α) :
    ∑ i : ι, (if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-! ### Rank-one atoms and pinching operator on `EuclideanSpace ℂ (ι × ι)` -/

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

theorem inner_atom_self_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i j : ι) :
    ⟪atom A i, atom A j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_atom_atom, hA]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

lemma norm_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ‖atom A i‖ = 1 := by
  have hsq : ‖atom A i‖ ^ 2 = 1 := by
    have h := inner_atom_self_eq_ite A hA i i
    simp only [↓reduceIte] at h
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (atom A i), h]
    simp
  nlinarith [norm_nonneg (atom A i)]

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

/-! ### Bidirectional 4th-moment collision bounds from `‖pinchOp A - pinchOp B‖` -/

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
          congr 1
          ring
        · simp [hij, Ne.symm hij]
      simp_rw [hterm]
      simp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (pinchOp A (atom B k)), hinner]
    simp [RCLike.re_to_complex, -Complex.ofReal_pow]
  have hcross : ⟪pinchOp A (atom B k), atom B k⟫_ℂ =
      ∑ i : ι, ((‖(Aᴴ * B) i k‖ ^ 4 : ℝ) : ℂ) := by
    rw [pinchOp_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_atom_atom]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    ring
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
  have hr' : ‖pinchOp B - pinchOp A‖ ^ 2 ≤ r := by
    rwa [norm_sub_rev]
  have hcol := col_collision_sum_ge_of_opNorm_sq_le B A hB hA hr' i
  refine hcol.trans_eq ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconj : (Bᴴ * A) k i = star ((Aᴴ * B) i k) := by
    have h := congrFun (congrFun
      (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] :
        (Aᴴ * B)ᴴ = Bᴴ * A) k) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hconj, norm_star]

/-! ### Columnwise midpoint concentration -/

private lemma heavy_mass_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℂ) (hx_norm : ∑ i : ι, ‖x i‖ ^ 2 = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hx_coll : 1 / 4 - t ≤ ∑ i : ι, ‖x i‖ ^ 4) :
    let S := Finset.univ.filter (fun i : ι => t ≤ ‖x i‖ ^ 2)
    (1 / 4 - 2 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 4) ∧
    (1 / 2 - 3 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 2) ∧
    (Real.sqrt t * (∑ i ∈ S, ‖x i‖) ≤ 1) := by
  intro S
  have hlight : ∑ i ∈ Sᶜ, ‖x i‖ ^ 4 ≤ t := by
    calc
      ∑ i ∈ Sᶜ, ‖x i‖ ^ 4
          ≤ ∑ i ∈ Sᶜ, t * ‖x i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hlt : ‖x i‖ ^ 2 < t := by
              simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
            have hsq : ‖x i‖ ^ 4 = ‖x i‖ ^ 2 * ‖x i‖ ^ 2 := by ring
            rw [hsq]
            nlinarith [sq_nonneg ‖x i‖]
      _ = t * ∑ i ∈ Sᶜ, ‖x i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ t * ∑ i : ι, ‖x i‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ ht0.le
            exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg ‖x i‖
      _ = t := by rw [hx_norm, mul_one]
  have hsplit : ∑ i ∈ S, ‖x i‖ ^ 4 + ∑ i ∈ Sᶜ, ‖x i‖ ^ 4 = ∑ i : ι, ‖x i‖ ^ 4 :=
    Finset.sum_add_sum_compl S (fun i => ‖x i‖ ^ 4)
  have hheavy4 : 1 / 4 - 2 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 4 := by linarith
  have hheavy2 : 1 / 2 - 3 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 2 := by
    have hsq_le : ∑ i ∈ S, (‖x i‖ ^ 2) ^ 2 ≤ (∑ i ∈ S, ‖x i‖ ^ 2) ^ 2 :=
      sum_sq_le_sq_sum S (fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg ‖x i‖)
    have hpow : ∑ i ∈ S, (‖x i‖ ^ 2) ^ 2 = ∑ i ∈ S, ‖x i‖ ^ 4 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpow] at hsq_le
    have hM0 : 0 ≤ ∑ i ∈ S, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg ‖x i‖
    have hlhs : (1 / 2 - 3 * t) ^ 2 ≤ (∑ i ∈ S, ‖x i‖ ^ 2) ^ 2 := by nlinarith
    nlinarith
  have hl1 : Real.sqrt t * (∑ i ∈ S, ‖x i‖) ≤ 1 := by
    calc
      Real.sqrt t * (∑ i ∈ S, ‖x i‖)
          = ∑ i ∈ S, Real.sqrt t * ‖x i‖ := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ S, ‖x i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hge : t ≤ ‖x i‖ ^ 2 := (Finset.mem_filter.mp hi).2
            have hrt : Real.sqrt t ≤ ‖x i‖ := by
              have hsq : (Real.sqrt t) ^ 2 ≤ ‖x i‖ ^ 2 := by
                rwa [Real.sq_sqrt ht0.le]
              nlinarith [Real.sqrt_nonneg t, norm_nonneg (x i)]
            nlinarith [norm_nonneg (x i)]
      _ ≤ ∑ i : ι, ‖x i‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg ‖x i‖
      _ = 1 := hx_norm
  exact ⟨hheavy4, hheavy2, hl1⟩

private lemma norm_sub_midpoint_sq_term (xi pi qi : ℂ) :
    ‖xi - (pi + qi) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
      ‖xi‖ ^ 2 + (1 / 2 : ℝ) * (‖pi‖ ^ 2 + ‖qi‖ ^ 2 + 2 * (star pi * qi).re) -
      Real.sqrt 2 * ((star pi * xi).re + (star qi * xi).re) := by
  set c2 : ℂ := (Real.sqrt 2 : ℂ)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc2_ne : c2 ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne'
  have hc2_star : star c2 = c2 := by simp [c2]
  have hc2_sq : c2 ^ 2 = 2 := by
    dsimp [c2]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h1 : ((‖xi - (pi + qi) / c2‖ ^ 2 : ℝ) : ℂ) =
      star (xi - (pi + qi) / c2) * (xi - (pi + qi) / c2) := (star_mul_eq_norm_sq _).symm
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have h2 : star (xi - (pi + qi) / c2) * (xi - (pi + qi) / c2) =
      star xi * xi +
      (1 / (2 : ℂ)) * (star pi * pi + star qi * qi +
        (star pi * qi + star (star pi * qi))) -
      (1 / c2) * ((star pi * xi + star (star pi * xi)) +
        (star qi * xi + star (star qi * xi))) := by
    simp only [star_sub, star_div₀, star_add, star_mul, star_star, hc2_star]
    field_simp [hc2_ne]
    linear_combination -(star pi * pi + star qi * qi + star pi * qi + star qi * pi) * hc2_sq
  rw [h2, star_mul_eq_norm_sq, star_mul_eq_norm_sq, star_mul_eq_norm_sq]
  have h2inv : (1 / (2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hc2inv : (1 / c2) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [c2]
  rw [h2inv, hc2inv]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def, Complex.conj_re]
  field_simp [hsqrt2_pos.ne']
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma heavy_mass_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (x : ι → ℂ) (hx_norm : ∑ i : ι, ‖x i‖ ^ 2 = 1)
    {t : ℝ} (ht0 : 0 < t)
    (hU_entry : ∀ i j : ι, ‖U i j‖ ≤ t ^ 2)
    (S T : Finset ι)
    (hSl1 : Real.sqrt t * (∑ i ∈ S, ‖x i‖) ≤ 1)
    (hTl1 : Real.sqrt t * (∑ j ∈ T, ‖(Uᴴ.mulVec x) j‖) ≤ 1) :
    ∑ i ∈ S, ‖x i‖ ^ 2 + ∑ j ∈ T, ‖(Uᴴ.mulVec x) j‖ ^ 2 ≤ 1 + 2 * t := by
  let y : ι → ℂ := Uᴴ.mulVec x
  let xS : ι → ℂ := fun i => if i ∈ S then x i else 0
  let yT : ι → ℂ := fun j => if j ∈ T then y j else 0
  let vT : ι → ℂ := U.mulVec yT
  have hxS_norm : ∑ i : ι, ‖xS i‖ ^ 2 = ∑ i ∈ S, ‖x i‖ ^ 2 := by
    have h : ∀ i : ι, ‖xS i‖ ^ 2 = if i ∈ S then ‖x i‖ ^ 2 else 0 := fun i => by
      dsimp [xS]; split_ifs <;> simp
    simp_rw [h]
    exact sum_ite_mem_eq S (fun i => ‖x i‖ ^ 2)
  have hyT_norm : ∑ j : ι, ‖yT j‖ ^ 2 = ∑ j ∈ T, ‖y j‖ ^ 2 := by
    have h : ∀ j : ι, ‖yT j‖ ^ 2 = if j ∈ T then ‖y j‖ ^ 2 else 0 := fun j => by
      dsimp [yT]; split_ifs <;> simp
    simp_rw [h]
    exact sum_ite_mem_eq T (fun j => ‖y j‖ ^ 2)
  have hvT_norm : ∑ i : ι, ‖vT i‖ ^ 2 = ∑ j ∈ T, ‖y j‖ ^ 2 := by
    dsimp [vT]
    rw [sum_norm_sq_mulVec_unitary U hU yT, hyT_norm]
  have hvT_apply : ∀ i : ι, vT i = ∑ j ∈ T, U i j * y j := by
    intro i
    dsimp [vT, Matrix.mulVec, dotProduct]
    have h : ∀ j : ι, U i j * yT j = if j ∈ T then U i j * y j else 0 := fun j => by
      dsimp [yT]; split_ifs <;> simp
    simp_rw [h]
    exact sum_ite_mem_eq T (fun j => U i j * y j)
  have hcross_le : (∑ i : ι, star (xS i) * vT i).re ≤ t := by
    have hsum_eq : ∑ i : ι, star (xS i) * vT i =
        ∑ i ∈ S, ∑ j ∈ T, star (x i) * U i j * y j := by
      have h1 : ∑ i : ι, star (xS i) * vT i = ∑ i ∈ S, star (x i) * vT i := by
        have h : ∀ i : ι, star (xS i) * vT i = if i ∈ S then star (x i) * vT i else 0 := fun i => by
          dsimp [xS]; split_ifs <;> simp
        simp_rw [h]
        exact sum_ite_mem_eq S (fun i => star (x i) * vT i)
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hvT_apply i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hnorm_le : ‖∑ i : ι, star (xS i) * vT i‖ ≤ t := by
      rw [hsum_eq]
      have h1 : ‖∑ i ∈ S, ∑ j ∈ T, star (x i) * U i j * y j‖ ≤
          ∑ i ∈ S, ∑ j ∈ T, ‖x i‖ * t ^ 2 * ‖y j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
        have hUij := hU_entry i j
        have hx0 := norm_nonneg (x i)
        have hy0 := norm_nonneg (y j)
        nlinarith [mul_nonneg hx0 hy0]
      have hfactor : ∑ i ∈ S, ∑ j ∈ T, ‖x i‖ * t ^ 2 * ‖y j‖ =
          t ^ 2 * ((∑ i ∈ S, ‖x i‖) * (∑ j ∈ T, ‖y j‖)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hprod : t * ((∑ i ∈ S, ‖x i‖) * (∑ j ∈ T, ‖y j‖)) ≤ 1 := by
        have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
        have hmul := mul_le_mul hSl1 hTl1
          (mul_nonneg (Real.sqrt_nonneg t) (Finset.sum_nonneg fun j _ => norm_nonneg (y j)))
          zero_le_one
        have hEq : t * ((∑ i ∈ S, ‖x i‖) * (∑ j ∈ T, ‖y j‖)) =
            (Real.sqrt t * (∑ i ∈ S, ‖x i‖)) * (Real.sqrt t * (∑ j ∈ T, ‖y j‖)) := by
          calc
            t * ((∑ i ∈ S, ‖x i‖) * (∑ j ∈ T, ‖y j‖))
                = (Real.sqrt t * Real.sqrt t) * ((∑ i ∈ S, ‖x i‖) * (∑ j ∈ T, ‖y j‖)) := by
                  rw [hst]
            _ = (Real.sqrt t * (∑ i ∈ S, ‖x i‖)) * (Real.sqrt t * (∑ j ∈ T, ‖y j‖)) := by ring
        rw [hEq]
        linarith
      calc
        ‖∑ i ∈ S, ∑ j ∈ T, star (x i) * U i j * y j‖
            ≤ t ^ 2 * ((∑ i ∈ S, ‖x i‖) * (∑ j ∈ T, ‖y j‖)) := h1.trans_eq hfactor
        _ = t * (t * ((∑ i ∈ S, ‖x i‖) * (∑ j ∈ T, ‖y j‖))) := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hprod ht0.le
        _ = t := mul_one t
    exact (Complex.re_le_norm _).trans hnorm_le
  have hinner_x_xS : ∑ i : ι, star (x i) * xS i = ((∑ i ∈ S, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have h1 : ∑ i : ι, star (x i) * xS i = ∑ i ∈ S, star (x i) * x i := by
      have h : ∀ i : ι, star (x i) * xS i = if i ∈ S then star (x i) * x i else 0 := fun i => by
        dsimp [xS]; split_ifs <;> simp
      simp_rw [h]
      exact sum_ite_mem_eq S (fun i => star (x i) * x i)
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => star_mul_eq_norm_sq (x i)
  have hinner_x_vT : ∑ i : ι, star (x i) * vT i = ((∑ j ∈ T, ‖y j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc
      ∑ i : ι, star (x i) * vT i
          = ∑ i : ι, ∑ j ∈ T, star (x i) * U i j * y j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hvT_apply i, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ T, (∑ i : ι, star (x i) * U i j) * y j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ j ∈ T, star (y j) * y j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            dsimp [y, Matrix.mulVec, dotProduct]
            simp [mul_comm]
      _ = ∑ j ∈ T, ((‖y j‖ ^ 2 : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun j _ => star_mul_eq_norm_sq (y j)
  have hnonneg : 0 ≤ ∑ i : ι, ‖x i - xS i - vT i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexpand : (∑ i : ι, ‖x i - xS i - vT i‖ ^ 2 : ℝ) =
      1 - ∑ i ∈ S, ‖x i‖ ^ 2 - ∑ j ∈ T, ‖y j‖ ^ 2 +
        2 * (∑ i : ι, star (xS i) * vT i).re := by
    have hterm : ∀ i : ι, ‖x i - xS i - vT i‖ ^ 2 =
        ‖x i‖ ^ 2 + ‖xS i‖ ^ 2 + ‖vT i‖ ^ 2 -
        2 * (star (x i) * xS i).re -
        2 * (star (x i) * vT i).re +
        2 * (star (xS i) * vT i).re := by
      intro i
      have h1 : ((‖x i - xS i - vT i‖ ^ 2 : ℝ) : ℂ) =
          star (x i - xS i - vT i) * (x i - xS i - vT i) := (star_mul_eq_norm_sq _).symm
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      have hmul : star (x i - xS i - vT i) * (x i - xS i - vT i) =
          star (x i) * x i + star (xS i) * xS i + star (vT i) * vT i -
          (star (x i) * xS i + star (star (x i) * xS i)) -
          (star (x i) * vT i + star (star (x i) * vT i)) +
          (star (xS i) * vT i + star (star (xS i) * vT i)) := by
        simp only [star_sub, star_mul, star_star]
        ring
      rw [hmul, star_mul_eq_norm_sq, star_mul_eq_norm_sq, star_mul_eq_norm_sq]
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.star_def,
        Complex.conj_re]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Complex.re_sum, hx_norm, hxS_norm, hvT_norm, hinner_x_xS, hinner_x_vT,
      Complex.ofReal_re]
    ring
  linarith

private lemma column_midpoint_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (x : ι → ℂ) (hx_norm : ∑ i : ι, ‖x i‖ ^ 2 = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hU_entry : ∀ i j : ι, ‖U i j‖ ≤ t ^ 2)
    (hx_coll : 1 / 4 - t ≤ ∑ i : ι, ‖x i‖ ^ 4)
    (hy_coll : 1 / 4 - t ≤ ∑ j : ι, ‖(Uᴴ.mulVec x) j‖ ^ 4) :
    ∃ (i₀ j₀ : ι) (a b : ℂ),
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ∑ i : ι, ‖x i - ((if i = i₀ then a else 0) + b * U i j₀) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤
        40 * t := by
  let y : ι → ℂ := Uᴴ.mulVec x
  have hU_adj : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact unitary_mul_conjTranspose U hU
  have hy_norm : ∑ j : ι, ‖y j‖ ^ 2 = 1 := by
    dsimp [y]
    rw [sum_norm_sq_mulVec_unitary Uᴴ hU_adj x, hx_norm]
  let S : Finset ι := Finset.univ.filter (fun i : ι => t ≤ ‖x i‖ ^ 2)
  let T : Finset ι := Finset.univ.filter (fun j : ι => t ≤ ‖y j‖ ^ 2)
  obtain ⟨hS4, hS2, hSl1⟩ := heavy_mass_bounds x hx_norm ht0 ht1 hx_coll
  obtain ⟨hT4, hT2, hTl1⟩ := heavy_mass_bounds y hy_norm ht0 ht1 hy_coll
  change 1 / 4 - 2 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 4 at hS4
  change 1 / 2 - 3 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 2 at hS2
  change Real.sqrt t * (∑ i ∈ S, ‖x i‖) ≤ 1 at hSl1
  change 1 / 4 - 2 * t ≤ ∑ j ∈ T, ‖y j‖ ^ 4 at hT4
  change 1 / 2 - 3 * t ≤ ∑ j ∈ T, ‖y j‖ ^ 2 at hT2
  change Real.sqrt t * (∑ j ∈ T, ‖y j‖) ≤ 1 at hTl1
  have hsum_mass_le : ∑ i ∈ S, ‖x i‖ ^ 2 + ∑ j ∈ T, ‖y j‖ ^ 2 ≤ 1 + 2 * t :=
    heavy_mass_sum_le U hU x hx_norm ht0 hU_entry S T hSl1 hTl1
  have hS_upper : ∑ i ∈ S, ‖x i‖ ^ 2 ≤ 1 / 2 + 5 * t := by linarith
  have hT_upper : ∑ j ∈ T, ‖y j‖ ^ 2 ≤ 1 / 2 + 5 * t := by linarith
  -- Extract peaks `i₀ ∈ S` and `j₀ ∈ T` with `‖x i₀‖^2 ≥ 1/2 - 10t`, `‖y j₀‖^2 ≥ 1/2 - 10t`
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS4
    linarith
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hT4
    linarith
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i => ‖x i‖ ^ 2) hS_ne
  obtain ⟨j₀, hj₀T, hj₀_max⟩ := Finset.exists_max_image T (fun j => ‖y j‖ ^ 2) hT_ne
  have hpeak_x_sq : 1 / 2 - 10 * t ≤ ‖x i₀‖ ^ 2 := by
    have h1 : 1 / 4 - 2 * t ≤ ‖x i₀‖ ^ 2 * ∑ i ∈ S, ‖x i‖ ^ 2 := by
      calc
        1 / 4 - 2 * t ≤ ∑ i ∈ S, ‖x i‖ ^ 4 := hS4
        _ ≤ ∑ i ∈ S, ‖x i₀‖ ^ 2 * ‖x i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hle := hi₀_max i hi
              have h4 : ‖x i‖ ^ 4 = ‖x i‖ ^ 2 * ‖x i‖ ^ 2 := by ring
              rw [h4]
              exact mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x i‖)
        _ = ‖x i₀‖ ^ 2 * ∑ i ∈ S, ‖x i‖ ^ 2 := by rw [← Finset.mul_sum]
    have h2 : ‖x i₀‖ ^ 2 * ∑ i ∈ S, ‖x i‖ ^ 2 ≤ ‖x i₀‖ ^ 2 * (1 / 2 + 5 * t) :=
      mul_le_mul_of_nonneg_left hS_upper (sq_nonneg ‖x i₀‖)
    nlinarith
  have hpeak_y_sq : 1 / 2 - 10 * t ≤ ‖y j₀‖ ^ 2 := by
    have h1 : 1 / 4 - 2 * t ≤ ‖y j₀‖ ^ 2 * ∑ j ∈ T, ‖y j‖ ^ 2 := by
      calc
        1 / 4 - 2 * t ≤ ∑ j ∈ T, ‖y j‖ ^ 4 := hT4
        _ ≤ ∑ j ∈ T, ‖y j₀‖ ^ 2 * ‖y j‖ ^ 2 := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hle := hj₀_max j hj
              have h4 : ‖y j‖ ^ 4 = ‖y j‖ ^ 2 * ‖y j‖ ^ 2 := by ring
              rw [h4]
              exact mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y j‖)
        _ = ‖y j₀‖ ^ 2 * ∑ j ∈ T, ‖y j‖ ^ 2 := by rw [← Finset.mul_sum]
    have h2 : ‖y j₀‖ ^ 2 * ∑ j ∈ T, ‖y j‖ ^ 2 ≤ ‖y j₀‖ ^ 2 * (1 / 2 + 5 * t) :=
      mul_le_mul_of_nonneg_left hT_upper (sq_nonneg ‖y j₀‖)
    nlinarith
  have hx0_pos : 0 < ‖x i₀‖ := by
    have hsq : 0 < ‖x i₀‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)
  have hy0_pos : 0 < ‖y j₀‖ := by
    have hsq : 0 < ‖y j₀‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpeak_x : (1 - 11 * t) / Real.sqrt 2 ≤ ‖x i₀‖ := by
    have hsq : ((1 - 11 * t) / Real.sqrt 2) ^ 2 ≤ ‖x i₀‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    have hlhs0 : 0 ≤ (1 - 11 * t) / Real.sqrt 2 := div_nonneg (by linarith) hsqrt2_pos.le
    nlinarith
  have hpeak_y : (1 - 11 * t) / Real.sqrt 2 ≤ ‖y j₀‖ := by
    have hsq : ((1 - 11 * t) / Real.sqrt 2) ^ 2 ≤ ‖y j₀‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    have hlhs0 : 0 ≤ (1 - 11 * t) / Real.sqrt 2 := div_nonneg (by linarith) hsqrt2_pos.le
    nlinarith
  -- Normalize peak phases
  let a : ℂ := x i₀ / (‖x i₀‖ : ℂ)
  let b : ℂ := y j₀ / (‖y j₀‖ : ℂ)
  have ha_norm : ‖a‖ = 1 := by
    dsimp [a]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx0_pos.le, div_self hx0_pos.ne']
  have hb_norm : ‖b‖ = 1 := by
    dsimp [b]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy0_pos.le, div_self hy0_pos.ne']
  refine ⟨i₀, j₀, a, b, ha_norm, hb_norm, ?_⟩
  let p : ι → ℂ := fun i => if i = i₀ then a else 0
  let q : ι → ℂ := fun i => b * U i j₀
  have hp_norm : ∑ i : ι, ‖p i‖ ^ 2 = 1 := by
    dsimp [p]
    rw [Finset.sum_eq_single i₀]
    · simp [ha_norm]
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hq_norm : ∑ i : ι, ‖q i‖ ^ 2 = 1 := by
    dsimp [q]
    simp_rw [norm_mul, hb_norm, one_mul]
    exact sum_norm_sq_col_unitary U hU j₀
  have hpx : ∑ i : ι, star (p i) * x i = ((‖x i₀‖ : ℝ) : ℂ) := by
    dsimp [p]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte, a]
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        ← Complex.star_def, star_mul_eq_norm_sq]
      have hne : (‖x i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0_pos.ne'
      field_simp [hne]
      exact Complex.ofReal_pow _ 2
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hqx : ∑ i : ι, star (q i) * x i = ((‖y j₀‖ : ℝ) : ℂ) := by
    have h1 : ∑ i : ι, star (q i) * x i = star b * y j₀ := by
      dsimp [q, y, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring
    rw [h1]
    dsimp [b]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      ← Complex.star_def, star_mul_eq_norm_sq]
    have hne : (‖y j₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0_pos.ne'
    field_simp [hne]
    exact Complex.ofReal_pow _ 2
  have hpq_re : (∑ i : ι, star (p i) * q i).re ≤ t ^ 2 := by
    have h1 : ∑ i : ι, star (p i) * q i = star a * (b * U i₀ j₀) := by
      dsimp [p, q]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [h1]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star, ha_norm, hb_norm, one_mul, one_mul]
    exact hU_entry i₀ j₀
  have hexpand : ∑ i : ι, ‖x i - (p i + q i) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
      2 + (∑ i : ι, star (p i) * q i).re - Real.sqrt 2 * (‖x i₀‖ + ‖y j₀‖) := by
    simp_rw [norm_sub_midpoint_sq_term]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Complex.re_sum, hx_norm, hp_norm, hq_norm, hpx, hqx, Complex.ofReal_re]
    ring
  change ∑ i : ι, ‖x i - (p i + q i) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤ 40 * t
  rw [hexpand]
  have hsqrt_mul : Real.sqrt 2 * (‖x i₀‖ + ‖y j₀‖) ≥ 2 * (1 - 11 * t) := by
    have hsum : ‖x i₀‖ + ‖y j₀‖ ≥ 2 * ((1 - 11 * t) / Real.sqrt 2) := by linarith
    calc
      Real.sqrt 2 * (‖x i₀‖ + ‖y j₀‖)
          ≥ Real.sqrt 2 * (2 * ((1 - 11 * t) / Real.sqrt 2)) :=
            mul_le_mul_of_nonneg_left hsum hsqrt2_pos.le
      _ = 2 * (1 - 11 * t) := by field_simp [hsqrt2_pos.ne']
  nlinarith

/-! ### Frobenius norm unitary invariance -/

private lemma frobSq_conjTranspose_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W X : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) :
    ∑ i : ι, ∑ j : ι, ‖(Wᴴ * X) i j‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖X i j‖ ^ 2 := by
  have hW_adj : (Wᴴ)ᴴ * Wᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact unitary_mul_conjTranspose W hW
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun i j => ‖X i j‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∀ i : ι, (Wᴴ * X) i j = (Wᴴ.mulVec (fun k => X k j)) i := fun i => rfl
  simp_rw [hcol]
  exact sum_norm_sq_mulVec_unitary Wᴴ hW_adj (fun k => X k j)

private lemma frobSq_conjTranspose {ι : Type*} [Fintype ι]
    (X : Matrix ι ι ℂ) :
    ∑ i : ι, ∑ j : ι, ‖Xᴴ i j‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖X i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

/-! ### Main theorems -/

/-- Quantitative midpoint rigidity and skew-Hermitian phase obstruction near the common-basis
MASA pinching threshold `√3 / 2`. -/
theorem common_basis_skew_rigidity
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U B : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hB : Bᴴ * B = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hU_entry : ∀ i j : ι, ‖U i j‖ ≤ t ^ 2)
    (hdist : max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp U - pinchOp B‖ ^ 2 ≤
      3 / 4 + t) :
    ∃ (α β : Equiv.Perm ι) (a b : ι → ℂ),
      (∀ k : ι, ‖a k‖ = 1) ∧
      (∀ k : ι, ‖b k‖ = 1) ∧
      let P : Matrix ι ι ℂ := fun i k => if i = α k then a k else 0
      let Q : Matrix ι ι ℂ := fun i k => b k * U i (β k)
      let V : Matrix ι ι ℂ := Pᴴ * Q
      (∀ k : ι, ∑ i : ι, ‖B i k - (P i k + Q i k) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤ 40 * t) ∧
      (∑ i : ι, ∑ j : ι, ‖(V + Vᴴ) i j‖ ^ 2 ≤ 1000 * (Fintype.card ι : ℝ) * t) := by
  have h1_unit : (1 : Matrix ι ι ℂ)ᴴ * (1 : Matrix ι ι ℂ) = 1 := by simp
  have hdI_sq : ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ^ 2 ≤ 3 / 4 + t := by
    have hle : ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ≤
        max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp U - pinchOp B‖ := le_max_left _ _
    have h0 : 0 ≤ ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ := norm_nonneg _
    nlinarith
  have hdU_sq : ‖pinchOp U - pinchOp B‖ ^ 2 ≤ 3 / 4 + t := by
    have hle : ‖pinchOp U - pinchOp B‖ ≤
        max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp U - pinchOp B‖ := le_max_right _ _
    have h0 : 0 ≤ ‖pinchOp U - pinchOp B‖ := norm_nonneg _
    nlinarith
  -- Step 1: Extract columnwise peak indices and unit-modulus phases
  have hcol_exists : ∀ k : ι, ∃ (i₀ j₀ : ι) (ak bk : ℂ),
      ‖ak‖ = 1 ∧ ‖bk‖ = 1 ∧
      ∑ i : ι, ‖B i k - ((if i = i₀ then ak else 0) + bk * U i j₀) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤
        40 * t := by
    intro k
    have hx_norm : ∑ i : ι, ‖B i k‖ ^ 2 = 1 := sum_norm_sq_col_unitary B hB k
    have hx_coll : 1 / 4 - t ≤ ∑ i : ι, ‖B i k‖ ^ 4 := by
      have h := col_collision_sum_ge_of_opNorm_sq_le (1 : Matrix ι ι ℂ) B h1_unit hB hdI_sq k
      simp only [Matrix.conjTranspose_one, Matrix.one_mul] at h
      linarith
    have hy_coll : 1 / 4 - t ≤ ∑ j : ι, ‖(Uᴴ.mulVec (fun i => B i k)) j‖ ^ 4 := by
      have h := col_collision_sum_ge_of_opNorm_sq_le U B hU hB hdU_sq k
      have heq : ∑ j : ι, ‖(Uᴴ.mulVec (fun i => B i k)) j‖ ^ 4 =
          ∑ j : ι, ‖(Uᴴ * B) j k‖ ^ 4 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rfl
      linarith
    exact column_midpoint_approx U hU (fun i => B i k) hx_norm ht0 ht1 hU_entry hx_coll hy_coll
  choose α₀ β₀ a b ha_norm hb_norm hcol_approx using hcol_exists
  -- Step 2: Surjectivity (hence bijectivity) of `α₀` and `β₀`
  have hsqrt40_bound : (Real.sqrt (40 * t) + t ^ 2) ^ 2 < 1 / 4 - t := by
    have hrt : Real.sqrt (40 * t) ≤ 1 / 5 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      linarith
    have hrt0 : 0 ≤ Real.sqrt (40 * t) := Real.sqrt_nonneg _
    have ht2 : t ^ 2 ≤ 1 / 1000000 := by nlinarith
    nlinarith
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hα_surj : Function.Surjective α₀ := by
    intro i₀
    by_contra hnot
    push Not at hnot
    have hentry_le : ∀ k : ι, ‖B i₀ k‖ ≤ Real.sqrt (40 * t) + t ^ 2 := by
      intro k
      have hterm_le : ‖B i₀ k - ((if i₀ = α₀ k then a k else 0) + b k * U i₀ (β₀ k)) /
          (Real.sqrt 2 : ℂ)‖ ^ 2 ≤ 40 * t :=
        (Finset.single_le_sum
          (f := fun i => ‖B i k - ((if i = α₀ k then a k else 0) + b k * U i (β₀ k)) /
            (Real.sqrt 2 : ℂ)‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)).trans (hcol_approx k)
      have hne : i₀ ≠ α₀ k := Ne.symm (hnot k)
      simp only [hne, ↓reduceIte, zero_add] at hterm_le
      have hdiff_le : ‖B i₀ k - (b k * U i₀ (β₀ k)) / (Real.sqrt 2 : ℂ)‖ ≤ Real.sqrt (40 * t) := by
        rw [Real.le_sqrt (norm_nonneg _) (by linarith)]
        exact hterm_le
      have hq_le : ‖(b k * U i₀ (β₀ k)) / (Real.sqrt 2 : ℂ)‖ ≤ t ^ 2 := by
        rw [norm_div, norm_mul, hb_norm k, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        calc
          ‖U i₀ (β₀ k)‖ / Real.sqrt 2 ≤ ‖U i₀ (β₀ k)‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hsqrt2_ge1
          _ = ‖U i₀ (β₀ k)‖ := div_one _
          _ ≤ t ^ 2 := hU_entry i₀ (β₀ k)
      calc
        ‖B i₀ k‖ = ‖(B i₀ k - (b k * U i₀ (β₀ k)) / (Real.sqrt 2 : ℂ)) +
            (b k * U i₀ (β₀ k)) / (Real.sqrt 2 : ℂ)‖ := by ring_nf
        _ ≤ ‖B i₀ k - (b k * U i₀ (β₀ k)) / (Real.sqrt 2 : ℂ)‖ +
            ‖(b k * U i₀ (β₀ k)) / (Real.sqrt 2 : ℂ)‖ := norm_add_le _ _
        _ ≤ Real.sqrt (40 * t) + t ^ 2 := add_le_add hdiff_le hq_le
    have hrow_coll : 1 / 4 - t ≤ ∑ k : ι, ‖B i₀ k‖ ^ 4 := by
      have h := row_collision_sum_ge_of_opNorm_sq_le (1 : Matrix ι ι ℂ) B h1_unit hB hdI_sq i₀
      simp only [Matrix.conjTranspose_one, Matrix.one_mul] at h
      linarith
    have hrow_upper : ∑ k : ι, ‖B i₀ k‖ ^ 4 ≤ (Real.sqrt (40 * t) + t ^ 2) ^ 2 := by
      calc
        ∑ k : ι, ‖B i₀ k‖ ^ 4
            ≤ ∑ k : ι, (Real.sqrt (40 * t) + t ^ 2) ^ 2 * ‖B i₀ k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h4 : ‖B i₀ k‖ ^ 4 = ‖B i₀ k‖ ^ 2 * ‖B i₀ k‖ ^ 2 := by ring
              rw [h4]
              have hsq : ‖B i₀ k‖ ^ 2 ≤ (Real.sqrt (40 * t) + t ^ 2) ^ 2 := by
                have hle := hentry_le k
                nlinarith [norm_nonneg (B i₀ k), Real.sqrt_nonneg (40 * t), sq_nonneg t]
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (Real.sqrt (40 * t) + t ^ 2) ^ 2 * ∑ k : ι, ‖B i₀ k‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = (Real.sqrt (40 * t) + t ^ 2) ^ 2 := by
              rw [sum_norm_sq_row_unitary B hB i₀, mul_one]
    linarith
  have hβ_surj : Function.Surjective β₀ := by
    intro j₀
    by_contra hnot
    push Not at hnot
    have hU_adj : (Uᴴ)ᴴ * Uᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact unitary_mul_conjTranspose U hU
    have hentry_le : ∀ k : ι, ‖(Uᴴ * B) j₀ k‖ ≤ Real.sqrt (40 * t) + t ^ 2 := by
      intro k
      let r : ι → ℂ := fun i =>
        B i k - ((if i = α₀ k then a k else 0) + b k * U i (β₀ k)) / (Real.sqrt 2 : ℂ)
      have hr_norm : ∑ j : ι, ‖(Uᴴ.mulVec r) j‖ ^ 2 ≤ 40 * t := by
        rw [sum_norm_sq_mulVec_unitary Uᴴ hU_adj r]
        exact hcol_approx k
      have hUr_j₀ : (Uᴴ.mulVec r) j₀ =
          (Uᴴ * B) j₀ k - (star (U (α₀ k) j₀) * a k) / (Real.sqrt 2 : ℂ) := by
        change ∑ i : ι, Uᴴ j₀ i *
            (B i k - ((if i = α₀ k then a k else 0) + b k * U i (β₀ k)) / (Real.sqrt 2 : ℂ)) =
          (Uᴴ * B) j₀ k - (star (U (α₀ k) j₀) * a k) / (Real.sqrt 2 : ℂ)
        have hterm : ∀ i : ι, Uᴴ j₀ i *
            (B i k - ((if i = α₀ k then a k else 0) + b k * U i (β₀ k)) / (Real.sqrt 2 : ℂ)) =
            Uᴴ j₀ i * B i k -
            (Uᴴ j₀ i * (if i = α₀ k then a k else 0)) / (Real.sqrt 2 : ℂ) -
            (b k * (Uᴴ j₀ i * U i (β₀ k))) / (Real.sqrt 2 : ℂ) := fun i => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        have hfirst : ∑ i : ι, Uᴴ j₀ i * B i k = (Uᴴ * B) j₀ k := by
          simp [Matrix.mul_apply]
        have hsecond : ∑ i : ι, Uᴴ j₀ i * (if i = α₀ k then a k else 0) =
            star (U (α₀ k) j₀) * a k := by
          rw [Finset.sum_eq_single (α₀ k)]
          · simp [Matrix.conjTranspose_apply]
          · intro i _ hi; simp [hi]
          · intro hmem; exact absurd (Finset.mem_univ (α₀ k)) hmem
        have hthird : ∑ i : ι, Uᴴ j₀ i * U i (β₀ k) = 0 := by
          have hmul : (Uᴴ * U) j₀ (β₀ k) = (1 : Matrix ι ι ℂ) j₀ (β₀ k) :=
            congrFun (congrFun hU j₀) (β₀ k)
          have hne : j₀ ≠ β₀ k := Ne.symm (hnot k)
          simpa [Matrix.mul_apply, Matrix.one_apply_ne hne] using hmul
        rw [hfirst, hsecond, hthird]
        simp
      have hterm_le : ‖(Uᴴ.mulVec r) j₀‖ ^ 2 ≤ 40 * t :=
        (Finset.single_le_sum (f := fun j => ‖(Uᴴ.mulVec r) j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)).trans hr_norm
      rw [hUr_j₀] at hterm_le
      have hdiff_le : ‖(Uᴴ * B) j₀ k - (star (U (α₀ k) j₀) * a k) / (Real.sqrt 2 : ℂ)‖ ≤
          Real.sqrt (40 * t) := by
        rw [Real.le_sqrt (norm_nonneg _) (by linarith)]
        exact hterm_le
      have hp_le : ‖(star (U (α₀ k) j₀) * a k) / (Real.sqrt 2 : ℂ)‖ ≤ t ^ 2 := by
        rw [norm_div, norm_mul, norm_star, ha_norm k, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        calc
          ‖U (α₀ k) j₀‖ / Real.sqrt 2 ≤ ‖U (α₀ k) j₀‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hsqrt2_ge1
          _ = ‖U (α₀ k) j₀‖ := div_one _
          _ ≤ t ^ 2 := hU_entry (α₀ k) j₀
      calc
        ‖(Uᴴ * B) j₀ k‖ = ‖((Uᴴ * B) j₀ k - (star (U (α₀ k) j₀) * a k) / (Real.sqrt 2 : ℂ)) +
            (star (U (α₀ k) j₀) * a k) / (Real.sqrt 2 : ℂ)‖ := by ring_nf
        _ ≤ ‖(Uᴴ * B) j₀ k - (star (U (α₀ k) j₀) * a k) / (Real.sqrt 2 : ℂ)‖ +
            ‖(star (U (α₀ k) j₀) * a k) / (Real.sqrt 2 : ℂ)‖ := norm_add_le _ _
        _ ≤ Real.sqrt (40 * t) + t ^ 2 := add_le_add hdiff_le hp_le
    have hUB_unit : (Uᴴ * B)ᴴ * (Uᴴ * B) = 1 := by
      calc
        (Uᴴ * B)ᴴ * (Uᴴ * B) = Bᴴ * (U * Uᴴ) * B := by
          simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Bᴴ * 1 * B := by rw [unitary_mul_conjTranspose U hU]
        _ = 1 := by simp [hB]
    have hrow_coll : 1 / 4 - t ≤ ∑ k : ι, ‖(Uᴴ * B) j₀ k‖ ^ 4 := by
      have h := row_collision_sum_ge_of_opNorm_sq_le U B hU hB hdU_sq j₀
      linarith
    have hrow_upper : ∑ k : ι, ‖(Uᴴ * B) j₀ k‖ ^ 4 ≤ (Real.sqrt (40 * t) + t ^ 2) ^ 2 := by
      calc
        ∑ k : ι, ‖(Uᴴ * B) j₀ k‖ ^ 4
            ≤ ∑ k : ι, (Real.sqrt (40 * t) + t ^ 2) ^ 2 * ‖(Uᴴ * B) j₀ k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h4 : ‖(Uᴴ * B) j₀ k‖ ^ 4 = ‖(Uᴴ * B) j₀ k‖ ^ 2 * ‖(Uᴴ * B) j₀ k‖ ^ 2 := by ring
              rw [h4]
              have hsq : ‖(Uᴴ * B) j₀ k‖ ^ 2 ≤ (Real.sqrt (40 * t) + t ^ 2) ^ 2 := by
                have hle := hentry_le k
                nlinarith [norm_nonneg ((Uᴴ * B) j₀ k), Real.sqrt_nonneg (40 * t), sq_nonneg t]
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (Real.sqrt (40 * t) + t ^ 2) ^ 2 * ∑ k : ι, ‖(Uᴴ * B) j₀ k‖ ^ 2 := by
              rw [← Finset.mul_sum]
        _ = (Real.sqrt (40 * t) + t ^ 2) ^ 2 := by
              rw [sum_norm_sq_row_unitary (Uᴴ * B) hUB_unit j₀, mul_one]
    linarith
  let α : Equiv.Perm ι := Equiv.ofBijective α₀ ((Finite.injective_iff_surjective.mpr hα_surj) |> fun hinj => ⟨hinj, hα_surj⟩)
  let β : Equiv.Perm ι := Equiv.ofBijective β₀ ((Finite.injective_iff_surjective.mpr hβ_surj) |> fun hinj => ⟨hinj, hβ_surj⟩)
  refine ⟨α, β, a, b, ha_norm, hb_norm, ?_, ?_⟩
  · intro k
    exact hcol_approx k
  -- Step 3: Skew-Hermitian Gram defect `∑ i j, ‖(V + Vᴴ) i j‖^2 ≤ 1000 * n * t`
  · let P : Matrix ι ι ℂ := fun i k => if i = α k then a k else 0
    let Q : Matrix ι ι ℂ := fun i k => b k * U i (β k)
    let V : Matrix ι ι ℂ := Pᴴ * Q
    have hP_unit : Pᴴ * P = 1 := by
      ext k l
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (α k)]
      · rw [Matrix.conjTranspose_apply]
        dsimp [P]
        by_cases hkl : k = l
        · subst hkl
          simp only [↓reduceIte, Matrix.one_apply_eq]
          rw [← Complex.star_def, star_mul_eq_norm_sq, ha_norm k]
          norm_num
        · have hne : α k ≠ α l := fun h => hkl (α.injective h)
          simp [hne, Matrix.one_apply_ne hkl]
      · intro i _ hi
        rw [Matrix.conjTranspose_apply]
        simp [P, hi]
      · intro hmem
        exact absurd (Finset.mem_univ (α k)) hmem
    have hQ_unit : Qᴴ * Q = 1 := by
      ext k l
      rw [Matrix.mul_apply]
      have hsum : ∑ i : ι, Qᴴ k i * Q i l =
          star (b k) * b l * (Uᴴ * U) (β k) (β l) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
        dsimp [Q]
        simp
        ring
      rw [hsum, hU]
      by_cases hkl : k = l
      · subst hkl
        simp only [Matrix.one_apply_eq, mul_one]
        rw [star_mul_eq_norm_sq, hb_norm k]
        norm_num
      · have hne : β k ≠ β l := fun h => hkl (β.injective h)
        simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne hkl]
    let c2 : ℂ := (Real.sqrt 2 : ℂ)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hc2_ne : c2 ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne'
    have hc2_star : star c2 = c2 := by simp [c2]
    have hc2_sq : c2 * c2 = 2 := by
      dsimp [c2]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    let M : Matrix ι ι ℂ := (c2⁻¹) • (P + Q)
    let R : Matrix ι ι ℂ := M - B
    have hM_entry : ∀ i k : ι, M i k = (P i k + Q i k) / c2 := by
      intro i k
      simp [M, div_eq_inv_mul]
      ring
    have hM_gram : Mᴴ * M = 1 + ((2 : ℂ)⁻¹) • (V + Vᴴ) := by
      have hM_adj : Mᴴ = (c2⁻¹) • (Pᴴ + Qᴴ) := by
        ext i j
        simp [M, Matrix.conjTranspose_apply, hc2_star]
        ring
      rw [hM_adj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hinv : c2⁻¹ * c2⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, hc2_sq]
      rw [hinv, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP_unit, hQ_unit]
      have hQP : Qᴴ * P = Vᴴ := by
        simp [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hQP]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, V]
      ring
    have hV_id : V + Vᴴ = c2 • (Pᴴ * R) + c2 • (Qᴴ * R) + (2 : ℂ) • (Rᴴ * B) := by
      have hdiff : Mᴴ * M - 1 = Mᴴ * R + Rᴴ * B := by
        have hM_eq : M = B + R := by simp [R]
        calc
          Mᴴ * M - 1 = Mᴴ * M - Bᴴ * B := by rw [hB]
          _ = Mᴴ * (M - B) + (Mᴴ - Bᴴ) * B := by
                rw [Matrix.mul_sub, Matrix.sub_mul]
                abel
          _ = Mᴴ * R + Rᴴ * B := by
                have hR_adj : Rᴴ = Mᴴ - Bᴴ := by simp [R]
                rw [← hR_adj]
      have h2 : V + Vᴴ = (2 : ℂ) • (Mᴴ * M - 1) := by
        rw [hM_gram]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h2, hdiff, smul_add]
      have hM_adj : Mᴴ = (c2⁻¹) • (Pᴴ + Qᴴ) := by
        ext i j
        simp [M, Matrix.conjTranspose_apply, hc2_star]
        ring
      rw [hM_adj, Matrix.smul_mul, Matrix.add_mul, smul_smul, smul_add]
      have h2inv : (2 : ℂ) * c2⁻¹ = c2 := by
        field_simp [hc2_ne]
        rw [sq]
        exact hc2_sq.symm
      rw [h2inv, add_assoc]
    have hR_frob : ∑ i : ι, ∑ j : ι, ‖R i j‖ ^ 2 ≤ 40 * (Fintype.card ι : ℝ) * t := by
      rw [Finset.sum_comm]
      calc
        ∑ k : ι, ∑ i : ι, ‖R i k‖ ^ 2
            = ∑ k : ι, ∑ i : ι, ‖B i k - (P i k + Q i k) / c2‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
              have hneg : R i k = -(B i k - (P i k + Q i k) / c2) := by
                simp [R, hM_entry]
              rw [hneg, norm_neg]
        _ ≤ ∑ _k : ι, (40 * t) := Finset.sum_le_sum fun k _ => hcol_approx k
        _ = 40 * (Fintype.card ι : ℝ) * t := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
    have hPR_frob : ∑ i : ι, ∑ j : ι, ‖(Pᴴ * R) i j‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, ‖R i j‖ ^ 2 := frobSq_conjTranspose_mul_left P R hP_unit
    have hQR_frob : ∑ i : ι, ∑ j : ι, ‖(Qᴴ * R) i j‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, ‖R i j‖ ^ 2 := frobSq_conjTranspose_mul_left Q R hQ_unit
    have hRB_frob : ∑ i : ι, ∑ j : ι, ‖(Rᴴ * B) i j‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, ‖R i j‖ ^ 2 := by
      rw [← frobSq_conjTranspose (Rᴴ * B)]
      have hconj : (Rᴴ * B)ᴴ = Bᴴ * R := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hconj]
      exact frobSq_conjTranspose_mul_left B R hB
    have hnorm_c2 : ‖c2‖ ^ 2 = 2 := by
      dsimp [c2]
      rw [Complex.norm_real, Real.norm_of_nonneg hsqrt2_pos.le,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hVV_frob : ∑ i : ι, ∑ j : ι, ‖(V + Vᴴ) i j‖ ^ 2 ≤
        24 * ∑ i : ι, ∑ j : ι, ‖R i j‖ ^ 2 := by
      calc
        ∑ i : ι, ∑ j : ι, ‖(V + Vᴴ) i j‖ ^ 2
            ≤ ∑ i : ι, ∑ j : ι, 3 * (‖(c2 • (Pᴴ * R)) i j‖ ^ 2 +
                ‖(c2 • (Qᴴ * R)) i j‖ ^ 2 + ‖((2 : ℂ) • (Rᴴ * B)) i j‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [hV_id]
              exact norm_add_three_sq_le _ _ _
        _ = 3 * (2 * (∑ i : ι, ∑ j : ι, ‖(Pᴴ * R) i j‖ ^ 2) +
                2 * (∑ i : ι, ∑ j : ι, ‖(Qᴴ * R) i j‖ ^ 2) +
                4 * (∑ i : ι, ∑ j : ι, ‖(Rᴴ * B) i j‖ ^ 2)) := by
              have hterm : ∀ i j : ι,
                  ‖(c2 • (Pᴴ * R)) i j‖ ^ 2 + ‖(c2 • (Qᴴ * R)) i j‖ ^ 2 +
                    ‖((2 : ℂ) • (Rᴴ * B)) i j‖ ^ 2 =
                  2 * ‖(Pᴴ * R) i j‖ ^ 2 + 2 * ‖(Qᴴ * R) i j‖ ^ 2 +
                    4 * ‖(Rᴴ * B) i j‖ ^ 2 := by
                intro i j
                simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, hnorm_c2]
                norm_num
              simp_rw [hterm]
              simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 24 * ∑ i : ι, ∑ j : ι, ‖R i j‖ ^ 2 := by
              rw [hPR_frob, hQR_frob, hRB_frob]
              ring
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Modulus-asymmetry obstruction: if every permutation pairing `(α, β)` leaves a squared
modulus-asymmetry defect strictly exceeding `1000 * n * t`, then no unitary `B` can bring
`max ‖pinchOp 1 - pinchOp B‖ ‖pinchOp U - pinchOp B‖ ^ 2` down to `3 / 4 + t`. -/
theorem common_basis_gap_of_modulus_asymmetry
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hU_entry : ∀ i j : ι, ‖U i j‖ ≤ t ^ 2)
    (hasym : ∀ α β : Equiv.Perm ι,
      1000 * (Fintype.card ι : ℝ) * t <
        ∑ i : ι, ∑ j : ι, (‖U (α i) (β j)‖ - ‖U (α j) (β i)‖) ^ 2)
    (B : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) :
    3 / 4 + t <
      max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp U - pinchOp B‖ ^ 2 := by
  by_contra hle
  push Not at hle
  obtain ⟨α, β, a, b, ha_norm, hb_norm, _, hskew⟩ :=
    common_basis_skew_rigidity U B hU hB ht0 ht1 hU_entry hle
  let P : Matrix ι ι ℂ := fun i k => if i = α k then a k else 0
  let Q : Matrix ι ι ℂ := fun i k => b k * U i (β k)
  let V : Matrix ι ι ℂ := Pᴴ * Q
  have hV_entry : ∀ i j : ι, V i j = star (a i) * b j * U (α i) (β j) := by
    intro i j
    dsimp [V]
    rw [Matrix.mul_apply, Finset.sum_eq_single (α i)]
    · rw [Matrix.conjTranspose_apply]
      simp [P, Q, mul_assoc]
    · intro k _ hk
      rw [Matrix.conjTranspose_apply]
      simp [P, hk]
    · intro hmem
      exact absurd (Finset.mem_univ (α i)) hmem
  have hV_norm : ∀ i j : ι, ‖V i j‖ = ‖U (α i) (β j)‖ := by
    intro i j
    rw [hV_entry, norm_mul, norm_mul, norm_star, ha_norm i, hb_norm j, one_mul, one_mul]
  have hmod_le : ∑ i : ι, ∑ j : ι, (‖U (α i) (β j)‖ - ‖U (α j) (β i)‖) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, ‖(V + Vᴴ) i j‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hrev : |‖V i j‖ - ‖Vᴴ i j‖| ≤ ‖(V + Vᴴ) i j‖ := by
      have h1 := abs_norm_sub_norm_le (V i j) (-(Vᴴ i j))
      simpa [norm_neg, sub_neg_eq_add] using h1
    have hVh : ‖Vᴴ i j‖ = ‖U (α j) (β i)‖ := by
      simp [Matrix.conjTranspose_apply, hV_norm j i]
    rw [hV_norm i j, hVh] at hrev
    have hsq : |‖U (α i) (β j)‖ - ‖U (α j) (β i)‖| ^ 2 ≤ ‖(V + Vᴴ) i j‖ ^ 2 := by
      nlinarith [abs_nonneg (‖U (α i) (β j)‖ - ‖U (α j) (β i)‖), norm_nonneg ((V + Vᴴ) i j)]
    simpa [sq_abs] using hsq
  have hgt := hasym α β
  linarith

end HelperRigidity
