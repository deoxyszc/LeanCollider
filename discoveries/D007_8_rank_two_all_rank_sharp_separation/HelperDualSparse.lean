import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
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

namespace HelperDualSparse

local instance (q : ℕ) [Fact q.Prime] : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩

open scoped BigOperators Matrix InnerProductSpace
open HelperRigidity (atom pinchOp atom_apply pinchOp_apply inner_atom_atom
  inner_atom_self_eq_ite pinchOp_apply_atom_self common_basis_gap_of_modulus_asymmetry)

/-! ### Index types and cardinalities -/

abbrev Idx (q : ℕ) := ZMod q × ZMod q × ZMod q
abbrev Idx2 (q : ℕ) := Idx q × Idx q

lemma card_idx (q : ℕ) [Fact q.Prime] : Fintype.card (Idx q) = q ^ 3 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  simp only [Idx, Fintype.card_prod, ZMod.card]
  ring

lemma card_idx2 (q : ℕ) [Fact q.Prime] : Fintype.card (Idx2 q) = q ^ 6 := by
  rw [Fintype.card_prod, card_idx]
  ring


/-! ### Elementary character and complex helpers -/

private lemma norm_stdAddChar {q : ℕ} [Fact q.Prime] (a : ZMod q) :
    ‖ZMod.stdAddChar (N := q) a‖ = 1 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle a).norm_coe

private lemma conj_stdAddChar {q : ℕ} [Fact q.Prime] (a : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar (N := q) a) = ZMod.stdAddChar (N := q) (-a) := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hnorm : ‖ZMod.stdAddChar (N := q) a‖ = 1 := norm_stdAddChar a
  rw [← Complex.inv_eq_conj hnorm, ← AddChar.map_neg_eq_inv]

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

private lemma sqrt2_mul_sqrt2_complex :
    star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_sq_complex :
    (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ### Section A: Explicit matrices `A0`, `A`, `F`, `W`, `H`, `U`, `B`, `C` -/

/-- Hermitian affine-plane unitary `A₀((x,y,r),(u,v,s)) = q⁻¹ 1_{y+v=xu} χ(ru-sx)`. -/
noncomputable def A0 (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℂ :=
  fun a b =>
    if a.2.1 + b.2.1 = a.1 * b.1 then
      ZMod.stdAddChar (N := q) (a.2.2 * b.1 - b.2.2 * a.1) / (q : ℂ)
    else 0

/-- Tensor square `A = A₀ ⊗ A₀` on `Idx2 q` of order `q⁶`. -/
noncomputable def A (q : ℕ) [Fact q.Prime] : Matrix (Idx2 q) (Idx2 q) ℂ :=
  fun a b => A0 q a.1 b.1 * A0 q a.2 b.2

/-- Standard 3D dot product on `Idx q = (ZMod q)³`. -/
def sympDot {q : ℕ} (x y : Idx q) : ZMod q :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

/-- 6D symplectic Fourier matrix `F((x,y),(u,v)) = q⁻³ χ(x·v - y·u)` on `Idx2 q`. -/
noncomputable def F (q : ℕ) [Fact q.Prime] : Matrix (Idx2 q) (Idx2 q) ℂ :=
  fun a b =>
    ZMod.stdAddChar (N := q) (sympDot a.1 b.2 - sympDot a.2 b.1) / (q : ℂ) ^ 3

/-- Two-endpoint Hilbert-Schmidt pinching repair distance `d(X, Y)`. -/
noncomputable def repairDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U₀ X Y : Matrix ι ι ℂ) : ℝ :=
  max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp X‖ ‖pinchOp U₀ - pinchOp Y‖

/-! ### Hermitian & Unitary proofs -/

theorem A0_conjTranspose (q : ℕ) [Fact q.Prime] : (A0 q)ᴴ = A0 q := by
  ext ⟨x, y, r⟩ ⟨u, v, s⟩
  simp only [Matrix.conjTranspose_apply, A0]
  have hcond : (v + y = u * x) ↔ (y + v = x * u) := by
    rw [add_comm v y, mul_comm u x]
  by_cases h : y + v = x * u
  · have h' : v + y = u * x := hcond.mpr h
    simp only [h, h', ↓reduceIte, star_div₀, Complex.star_def, conj_stdAddChar, map_natCast]
    congr 2
    ring
  · have h' : ¬(v + y = u * x) := fun hc => h (hcond.mp hc)
    simp [h, h']

theorem A0_unitary (q : ℕ) [Fact q.Prime] : (A0 q)ᴴ * A0 q = 1 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext ⟨u, v, s⟩ ⟨u', v', s'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A0, Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod q,
      (∑ y : ZMod q, ∑ r : ZMod q,
        star (if y + v = x * u then ZMod.stdAddChar (N := q) (r * u - s * x) / (q : ℂ) else 0) *
        (if y + v' = x * u' then ZMod.stdAddChar (N := q) (r * u' - s' * x) / (q : ℂ) else 0)) =
      if x * u - v + v' = x * u' then
        (ZMod.stdAddChar (N := q) ((s - s') * x) / (q : ℂ) ^ 2) *
          ∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (u' - u))
      else 0 := by
    intro x
    rw [Finset.sum_eq_single (x * u - v)]
    · have h1 : (x * u - v) + v = x * u := sub_add_cancel _ _
      simp only [h1, ↓reduceIte]
      by_cases h2 : x * u - v + v' = x * u'
      · simp only [h2, ↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Complex.star_def, map_div₀, map_natCast, conj_stdAddChar]
        have hadd :
            ZMod.stdAddChar (N := q) (-(r * u - s * x)) *
              ZMod.stdAddChar (N := q) (r * u' - s' * x) =
            ZMod.stdAddChar (N := q) ((s - s') * x) *
              ZMod.stdAddChar (N := q) (r * (u' - u)) := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1; ring
        calc (ZMod.stdAddChar (N := q) (-(r * u - s * x)) / (q : ℂ)) *
              (ZMod.stdAddChar (N := q) (r * u' - s' * x) / (q : ℂ))
            = (ZMod.stdAddChar (N := q) (-(r * u - s * x)) *
                ZMod.stdAddChar (N := q) (r * u' - s' * x)) / (q : ℂ) ^ 2 := by ring
          _ = (ZMod.stdAddChar (N := q) ((s - s') * x) *
                ZMod.stdAddChar (N := q) (r * (u' - u))) / (q : ℂ) ^ 2 := by rw [hadd]
          _ = (ZMod.stdAddChar (N := q) ((s - s') * x) / (q : ℂ) ^ 2) *
                ZMod.stdAddChar (N := q) (r * (u' - u)) := by ring
      · simp [h2]
    · intro y _ hy
      have hne : y + v ≠ x * u := fun h => hy (eq_sub_of_add_eq h)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  by_cases hu : u = u'
  · subst hu
    have hrsum : (∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (u - u))) = (q : ℂ) := by
      simp [sub_self, ZMod.card]
    simp only [hrsum]
    by_cases hv : v = v'
    · subst hv
      have hcond : ∀ x : ZMod q, x * u - v + v = x * u := fun x => sub_add_cancel _ _
      simp only [hcond, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      have hterm : ∀ x : ZMod q,
          (ZMod.stdAddChar (N := q) ((s - s') * x) / (q : ℂ) ^ 2) * (q : ℂ) =
          (1 / (q : ℂ)) * ZMod.stdAddChar (N := q) (x * (s - s')) := by
        intro x; rw [mul_comm (s - s') x]; field_simp
      simp_rw [hterm, ← Finset.mul_sum]
      rw [AddChar.sum_mulShift (s - s') (ZMod.isPrimitive_stdAddChar q)]
      by_cases hs : s = s'
      · subst hs; simp [sub_self, ZMod.card, hq_ne]
      · have hs' : s - s' ≠ 0 := sub_ne_zero.mpr hs
        simp [hs', hs]
    · have hcond : ∀ x : ZMod q, x * u - v + v' ≠ x * u := fun x h => by
        apply hv
        have : -v + v' = 0 := by linear_combination h
        linear_combination -this
      simp only [hcond, ↓reduceIte, Finset.sum_const_zero]
      have hne : (u, v, s) ≠ (u, v', s') := fun h => hv (Prod.mk.inj (Prod.mk.inj h).2).1
      simp [Matrix.one_apply_ne hne]
  · have hu' : u' - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
    have hrsum : (∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (u' - u))) = 0 := by
      rw [AddChar.sum_mulShift (u' - u) (ZMod.isPrimitive_stdAddChar q)]
      simp [hu']
    simp only [hrsum, mul_zero, ite_self, Finset.sum_const_zero]
    have hne : (u, v, s) ≠ (u', v', s') := fun h => hu (Prod.mk.inj h).1
    simp [Matrix.one_apply_ne hne]

lemma A0_diag_im (q : ℕ) [Fact q.Prime] (a : Idx q) : (A0 q a a).im = 0 := by
  rcases a with ⟨x, y, r⟩
  simp only [A0]
  split_ifs
  · have h0 : r * x - r * x = 0 := sub_self _
    rw [h0, AddChar.map_zero_eq_one]
    simp
  · simp

lemma norm_A0_le (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖A0 q a b‖ ≤ 1 / (q : ℝ) := by
  simp only [A0]
  split_ifs
  · rw [norm_div, norm_stdAddChar, Complex.norm_natCast]
  · rw [norm_zero]; positivity

lemma sum_norm_col_A0 (q : ℕ) [Fact q.Prime] (b : Idx q) :
    ∑ a : Idx q, ‖A0 q a b‖ = (q : ℝ) := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases b with ⟨u, v, s⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod q,
      ∑ p : ZMod q × ZMod q, ‖A0 q (x, p) (u, v, s)‖ = 1 := by
    intro x
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x * u - v)]
    · have h1 : x * u - v + v = x * u := sub_add_cancel _ _
      simp only [A0, h1, ↓reduceIte, norm_div, norm_stdAddChar, Complex.norm_natCast,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hq_ne]
    · intro y _ hy
      have hne : y + v ≠ x * u := fun h => hy (eq_sub_of_add_eq h)
      simp [A0, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

theorem A_conjTranspose (q : ℕ) [Fact q.Prime] : (A q)ᴴ = A q := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  have h1 := congrFun (congrFun (A0_conjTranspose q) a1) b1
  have h2 := congrFun (congrFun (A0_conjTranspose q) a2) b2
  simp only [Matrix.conjTranspose_apply, A] at h1 h2 ⊢
  rw [star_mul, mul_comm, h1, h2]

theorem A_unitary (q : ℕ) [Fact q.Prime] : (A q)ᴴ * A q = 1 := by
  have h0 := A0_unitary q
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfactor : ∀ x1 : Idx q,
      (∑ x2 : Idx q, (A q)ᴴ (a1, a2) (x1, x2) * A q (x1, x2) (b1, b2)) =
      ((A0 q)ᴴ a1 x1 * A0 q x1 b1) * ((A0 q)ᴴ * A0 q) a2 b2 := by
    intro x1
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    simp only [Matrix.conjTranspose_apply, A, star_mul]
    ring
  simp_rw [hfactor, ← Finset.sum_mul, ← Matrix.mul_apply, h0]
  by_cases h1 : a1 = b1
  · subst h1
    by_cases h2 : a2 = b2
    · subst h2; simp
    · simp [Matrix.one_apply_ne h2, Matrix.one_apply_ne (show (a1, a2) ≠ (a1, b2) by simpa)]
  · simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne (show (a1, a2) ≠ (b1, b2) by simp [h1])]

lemma A_diag_im (q : ℕ) [Fact q.Prime] (a : Idx2 q) : (A q a a).im = 0 := by
  simp [A, Complex.mul_im, A0_diag_im]

lemma norm_A_le (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    ‖A q a b‖ ≤ 1 / (q : ℝ) ^ 2 := by
  have h1 := norm_A0_le q a.1 b.1
  have h2 := norm_A0_le q a.2 b.2
  calc ‖A q a b‖ = ‖A0 q a.1 b.1‖ * ‖A0 q a.2 b.2‖ := norm_mul _ _
    _ ≤ (1 / (q : ℝ)) * (1 / (q : ℝ)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 1 / (q : ℝ) ^ 2 := by ring

lemma sum_norm_col_A (q : ℕ) [Fact q.Prime] (b : Idx2 q) :
    ∑ a : Idx2 q, ‖A q a b‖ = (q : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a1 : Idx q,
      ∑ a2 : Idx q, ‖A q (a1, a2) b‖ = ‖A0 q a1 b.1‖ * (q : ℝ) := by
    intro a1
    simp_rw [A, norm_mul, ← Finset.mul_sum, sum_norm_col_A0]
  simp_rw [hterm, ← Finset.sum_mul, sum_norm_col_A0]
  ring

lemma sum_norm_row_A (q : ℕ) [Fact q.Prime] (a : Idx2 q) :
    ∑ b : Idx2 q, ‖A q a b‖ = (q : ℝ) ^ 2 := by
  have h := sum_norm_col_A q a
  refine (Finset.sum_congr rfl fun b _ => ?_).trans h
  have hconj := congrFun (congrFun (A_conjTranspose q) a) b
  simp only [Matrix.conjTranspose_apply] at hconj
  rw [← hconj, norm_star]

theorem F_conjTranspose (q : ℕ) [Fact q.Prime] : (F q)ᴴ = F q := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.conjTranspose_apply, F, star_div₀, Complex.star_def, conj_stdAddChar,
    map_pow, map_natCast]
  congr 2
  simp only [sympDot]
  ring

private lemma sum_stdAddChar_sympDot (q : ℕ) [Fact q.Prime] (c : Idx q) :
    ∑ x : Idx q, ZMod.stdAddChar (N := q) (sympDot x c) =
      if c = 0 then (q : ℂ) ^ 3 else 0 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  rcases c with ⟨c1, c2, c3⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, sympDot, AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift c3 (ZMod.isPrimitive_stdAddChar q)]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift c2 (ZMod.isPrimitive_stdAddChar q)]
  simp_rw [← Finset.sum_mul]
  rw [AddChar.sum_mulShift c1 (ZMod.isPrimitive_stdAddChar q)]
  by_cases h1 : c1 = 0
  · subst h1
    by_cases h2 : c2 = 0
    · subst h2
      by_cases h3 : c3 = 0
      · subst h3
        simp only [↓reduceIte, ZMod.card, Prod.mk_eq_zero, and_self]
        ring
      · simp [h3]
    · simp [h2]
  · simp [h1]

theorem F_unitary (q : ℕ) [Fact q.Prime] : (F q)ᴴ * F q = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext ⟨u, v⟩ ⟨u', v'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ x y : Idx q,
      (F q)ᴴ (u, v) (x, y) * F q (x, y) (u', v') =
      (1 / (q : ℂ) ^ 6) *
        (ZMod.stdAddChar (N := q) (sympDot x (v' - v)) *
         ZMod.stdAddChar (N := q) (sympDot y (u - u'))) := by
    intro x y
    simp only [Matrix.conjTranspose_apply, F, star_div₀, Complex.star_def, conj_stdAddChar,
      map_pow, map_natCast]
    have hadd :
        ZMod.stdAddChar (N := q) (-(sympDot x v - sympDot y u)) *
          ZMod.stdAddChar (N := q) (sympDot x v' - sympDot y u') =
        ZMod.stdAddChar (N := q) (sympDot x (v' - v)) *
          ZMod.stdAddChar (N := q) (sympDot y (u - u')) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [sympDot, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [div_mul_div_comm, hadd]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_stdAddChar_sympDot q (u - u'), sum_stdAddChar_sympDot q (v' - v)]
  by_cases hu : u = u'
  · subst hu
    by_cases hv : v = v'
    · subst hv
      simp only [sub_self, ↓reduceIte, Matrix.one_apply_eq]
      field_simp [hq_ne]
    · have hv' : v' - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      simp [hv', Matrix.one_apply_ne (show (u, v) ≠ (u, v') by simpa)]
  · have hu' : u - u' ≠ 0 := sub_ne_zero.mpr hu
    simp [hu', Matrix.one_apply_ne (show (u, v) ≠ (u', v') by simp [hu])]

lemma F_diag_im (q : ℕ) [Fact q.Prime] (a : Idx2 q) : (F q a a).im = 0 := by
  rcases a with ⟨x, y⟩
  have h0 : sympDot x y - sympDot y x = 0 := by
    simp only [sympDot]; ring
  simp only [F, h0, AddChar.map_zero_eq_one]
  have hcast : ((q : ℂ) ^ 3) = (((q : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_im]
  simp

lemma norm_F (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    ‖F q a b‖ = 1 / (q : ℝ) ^ 3 := by
  simp only [F, norm_div, norm_stdAddChar, norm_pow, Complex.norm_natCast]

/-! ### Section C: Spectral / quadratic bounds for `P0`, `M0`, `MA` -/

noncomputable def P0 (q : ℕ) : Matrix (Idx q) (Idx q) ℝ :=
  fun a b => if a.2.1 + b.2.1 = a.1 * b.1 then 1 / (q : ℝ) ^ 2 else 0

lemma norm_sq_A0_eq_P0 (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖A0 q a b‖ ^ 2 = P0 q a b := by
  simp only [A0, P0]
  split_ifs
  · rw [norm_div, norm_stdAddChar, Complex.norm_natCast, one_div, inv_pow, one_div]
  · simp

lemma P0_transpose (q : ℕ) : (P0 q)ᵀ = P0 q := by
  ext ⟨x, y, r⟩ ⟨u, v, s⟩
  simp only [Matrix.transpose_apply, P0]
  have hcond : (v + y = u * x) ↔ (y + v = x * u) := by
    rw [add_comm v y, mul_comm u x]
  by_cases h : y + v = x * u
  · simp [h, hcond.mpr h]
  · simp [h, show ¬(v + y = u * x) from fun hc => h (hcond.mp hc)]

lemma sum_P0_row (q : ℕ) [Fact q.Prime] (a : Idx q) :
    ∑ b : Idx q, P0 q a b = 1 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases a with ⟨x, y, r⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : ZMod q, ∑ p : ZMod q × ZMod q, P0 q (x, y, r) (u, p) = 1 / (q : ℝ) := by
    intro u
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x * u - y)]
    · have h1 : y + (x * u - y) = x * u := add_sub_cancel _ _
      simp only [P0, h1, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hq_ne]
    · intro v _ hv
      have hne : y + v ≠ x * u := fun h => hv (by linear_combination h)
      simp [P0, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hq_ne]

lemma sum_P0_col (q : ℕ) [Fact q.Prime] (b : Idx q) :
    ∑ a : Idx q, P0 q a b = 1 := by
  have h := sum_P0_row q b
  refine (Finset.sum_congr rfl fun a _ => ?_).trans h
  have hT := congrFun (congrFun (P0_transpose q) b) a
  simpa [Matrix.transpose_apply] using hT

noncomputable def E0 (q : ℕ) : Matrix (Idx q) (Idx q) ℝ :=
  Matrix.of fun _ _ => 1 / (q : ℝ) ^ 3

noncomputable def K0 (q : ℕ) : Matrix (Idx q) (Idx q) ℝ :=
  P0 q - E0 q

noncomputable def M0 (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℝ :=
  P0 q * (P0 q)ᵀ - E0 q

lemma E0_transpose (q : ℕ) : (E0 q)ᵀ = E0 q := by ext a b; rfl

lemma E0_mul_E0 (q : ℕ) [Fact q.Prime] : E0 q * E0 q = E0 q := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext a b
  rw [Matrix.mul_apply]
  simp only [E0, Matrix.of_apply, Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul]
  push_cast
  field_simp [hq_ne]

lemma P0_mul_E0 (q : ℕ) [Fact q.Prime] : P0 q * E0 q = E0 q := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [E0, Matrix.of_apply, ← Finset.sum_mul, sum_P0_row, one_mul]

lemma E0_mul_P0 (q : ℕ) [Fact q.Prime] : E0 q * P0 q = E0 q := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [E0, Matrix.of_apply, ← Finset.mul_sum, sum_P0_col, mul_one]

lemma K0_mul_E0 (q : ℕ) [Fact q.Prime] : K0 q * E0 q = 0 := by
  simp [K0, Matrix.sub_mul, P0_mul_E0, E0_mul_E0]

lemma E0_mul_K0 (q : ℕ) [Fact q.Prime] : E0 q * K0 q = 0 := by
  simp [K0, Matrix.mul_sub, E0_mul_P0, E0_mul_E0]

lemma K0_transpose (q : ℕ) : (K0 q)ᵀ = K0 q := by
  simp [K0, P0_transpose, E0_transpose]

lemma K0_mul_K0 (q : ℕ) [Fact q.Prime] : K0 q * K0 q = M0 q := by
  simp [K0, M0, P0_transpose, Matrix.sub_mul, Matrix.mul_sub, P0_mul_E0, E0_mul_P0, E0_mul_E0]

lemma M0_entry (q : ℕ) [Fact q.Prime] (a c : Idx q) :
    M0 q a c =
      if a.1 = c.1 then
        if a.2.1 = c.2.1 then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)
      else 0 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases a with ⟨x, y, r⟩
  rcases c with ⟨x', y', r'⟩
  simp only [M0, E0, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type]
  have hinner : ∀ u : ZMod q,
      ∑ v : ZMod q, ∑ s : ZMod q, P0 q (x, y, r) (u, v, s) * P0 q (x', y', r') (u, v, s) =
      if x * u - y = x' * u - y' then 1 / (q : ℝ) ^ 3 else 0 := by
    intro u
    rw [Finset.sum_eq_single (x * u - y)]
    · have h1 : y + (x * u - y) = x * u := add_sub_cancel _ _
      by_cases h2 : x * u - y = x' * u - y'
      · have h3 : y' + (x * u - y) = x' * u := by linear_combination h2
        simp only [P0, h1, h3, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        simp only [h2, ↓reduceIte]
        field_simp [hq_ne]
      · have h3 : y' + (x * u - y) ≠ x' * u := fun h => h2 (by linear_combination h)
        simp [P0, h2, h3]
    · intro v _ hv
      have hne : y + v ≠ x * u := fun h => hv (by linear_combination h)
      simp [P0, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  by_cases hx : x = x'
  · subst hx
    by_cases hy : y = y'
    · subst hy
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hq_ne]
    · have hne : ∀ u : ZMod q, x * u - y ≠ x * u - y' := fun u h => hy (by linear_combination -h)
      simp [hne, hy]
  · have hxdiff : x - x' ≠ 0 := sub_ne_zero.mpr hx
    let u0 : ZMod q := (x - x')⁻¹ * (y - y')
    rw [Finset.sum_eq_single u0]
    · have hu0 : x * u0 - y = x' * u0 - y' := by
        have hmul : (x - x') * u0 = y - y' := by
          dsimp [u0]; rw [← mul_assoc, mul_inv_cancel₀ hxdiff, one_mul]
        linear_combination hmul
      simp [hu0, hx]
    · intro u _ hu
      have hne : x * u - y ≠ x' * u - y' := by
        intro h
        apply hu
        have hmul : (x - x') * u = y - y' := by linear_combination h
        dsimp [u0]
        rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hxdiff, one_mul]
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ u0) hmem

lemma M0_transpose (q : ℕ) [Fact q.Prime] : (M0 q)ᵀ = M0 q := by
  simp [M0, P0_transpose, E0_transpose]

lemma M0_mul_E0 (q : ℕ) [Fact q.Prime] : M0 q * E0 q = 0 := by
  rw [← K0_mul_K0, Matrix.mul_assoc, K0_mul_E0, Matrix.mul_zero]

lemma E0_mul_M0 (q : ℕ) [Fact q.Prime] : E0 q * M0 q = 0 := by
  rw [← K0_mul_K0, ← Matrix.mul_assoc, E0_mul_K0, Matrix.zero_mul]

lemma M0_mul_M0 (q : ℕ) [Fact q.Prime] : M0 q * M0 q = (1 / (q : ℝ)) • M0 q := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext ⟨x, y, r⟩ ⟨x', y', r'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, smul_eq_mul, M0_entry]
  by_cases hx : x = x'
  · subst hx
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      simp only [↓reduceIte]
      have hterm : ∀ y'' : ZMod q,
          ∑ _r'' : ZMod q,
            (if y = y'' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) *
            (if y'' = y' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) =
          (q : ℝ) *
            ((if y = y'' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) *
             (if y'' = y' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3))) := by
        intro y''
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      have hsplit : ∀ y'' : ZMod q,
          (if y = y'' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) =
            (if y = y'' then 1 / (q : ℝ) ^ 2 else 0) - 1 / (q : ℝ) ^ 3 := by
        intro y''; split_ifs <;> ring
      have hsplit2 : ∀ y'' : ZMod q,
          (if y'' = y' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) =
            (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0) - 1 / (q : ℝ) ^ 3 := by
        intro y''; split_ifs <;> ring
      simp_rw [hsplit, hsplit2]
      have hexp : ∀ y'' : ZMod q,
          ((if y = y'' then 1 / (q : ℝ) ^ 2 else 0) - 1 / (q : ℝ) ^ 3) *
          ((if y'' = y' then 1 / (q : ℝ) ^ 2 else 0) - 1 / (q : ℝ) ^ 3) =
          (if y = y'' then 1 / (q : ℝ) ^ 2 else 0) * (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0)
          - (1 / (q : ℝ) ^ 3) * (if y = y'' then 1 / (q : ℝ) ^ 2 else 0)
          - (1 / (q : ℝ) ^ 3) * (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0)
          + 1 / (q : ℝ) ^ 6 := fun y'' => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs1 : ∑ y'' : ZMod q, (if y = y'' then 1 / (q : ℝ) ^ 2 else 0) = 1 / (q : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exact absurd (Finset.mem_univ y) hmem
      have hs2 : ∑ y'' : ZMod q, (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0) = 1 / (q : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single y']
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ y') hmem
      have hs3 : ∑ _y'' : ZMod q, (1 / (q : ℝ) ^ 6) = 1 / (q : ℝ) ^ 5 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp [hq_ne]
      have hs0 : ∑ y'' : ZMod q,
          (if y = y'' then 1 / (q : ℝ) ^ 2 else 0) * (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0) =
          if y = y' then 1 / (q : ℝ) ^ 4 else 0 := by
        rw [Finset.sum_eq_single y]
        · by_cases hy : y = y' <;> simp [hy]; ring
        · intro y'' _ hy''; simp [Ne.symm hy'']
        · intro hmem; exact absurd (Finset.mem_univ y) hmem
      rw [hs0, hs1, hs2, hs3]
      by_cases hy : y = y'
      · subst hy; simp only [↓reduceIte]; field_simp [hq_ne]; ring
      · simp only [hy, ↓reduceIte]; field_simp [hq_ne]; ring
    · intro x'' _ hx''; simp [Ne.symm hx'']
    · intro hmem; exact absurd (Finset.mem_univ x) hmem
  · simp only [hx, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : x = x''
    · subst h1; simp [hx]
    · simp [h1]

/-- Real Kronecker product of two matrices on `Idx q`. -/
def kronR {q : ℕ} (X Y : Matrix (Idx q) (Idx q) ℝ) : Matrix (Idx2 q) (Idx2 q) ℝ :=
  fun a b => X a.1 b.1 * Y a.2 b.2

lemma kronR_mul {q : ℕ} [Fact q.Prime] (X₁ Y₁ X₂ Y₂ : Matrix (Idx q) (Idx q) ℝ) :
    kronR X₁ Y₁ * kronR X₂ Y₂ = kronR (X₁ * X₂) (Y₁ * Y₂) := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronR, Matrix.mul_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x2 _ => by ring

lemma kronR_transpose {q : ℕ} (X Y : Matrix (Idx q) (Idx q) ℝ) :
    (kronR X Y)ᵀ = kronR Xᵀ Yᵀ := by
  ext a b; rfl

noncomputable def MA (q : ℕ) : Matrix (Idx2 q) (Idx2 q) ℝ :=
  kronR (P0 q) (P0 q)

noncomputable def E2 (q : ℕ) : Matrix (Idx2 q) (Idx2 q) ℝ :=
  kronR (E0 q) (E0 q)

lemma norm_sq_A_eq_MA (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    ‖A q a b‖ ^ 2 = MA q a b := by
  simp only [A, MA, kronR, norm_mul, mul_pow, norm_sq_A0_eq_P0]

lemma MA_transpose (q : ℕ) : (MA q)ᵀ = MA q := by
  rw [MA, kronR_transpose, P0_transpose]

lemma E2_entry (q : ℕ) (a b : Idx2 q) : E2 q a b = 1 / (q : ℝ) ^ 6 := by
  simp only [E2, kronR, E0, Matrix.of_apply]
  ring

private lemma quad_le_of_symm_idem {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) (hST : Sᵀ = S) (hSS : S * S = S) (v : ι → ℝ) :
    ∑ i : ι, v i * (S.mulVec v) i ≤ ∑ i : ι, v i ^ 2 := by
  have h0 : 0 ≤ ∑ i : ι, (v i - (S.mulVec v) i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSq : ∑ i : ι, ((S.mulVec v) i) ^ 2 = ∑ i : ι, v i * (S.mulVec v) i := by
    calc ∑ i : ι, ((S.mulVec v) i) ^ 2
        = ∑ i : ι, (S.mulVec v) i * (S.mulVec v) i := by
          refine Finset.sum_congr rfl fun i _ => sq _
      _ = ∑ i : ι, (∑ j : ι, S i j * v j) * (∑ k : ι, S i k * v k) := by
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, ∑ k : ι, v j * v k * (∑ i : ι, S j i * S i k) := by
          have h1 : ∀ i : ι, (∑ j : ι, S i j * v j) * (∑ k : ι, S i k * v k) =
              ∑ j : ι, ∑ k : ι, v j * v k * (S j i * S i k) := by
            intro i
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hji : S j i = S i j := congrFun (congrFun hST i) j
            rw [hji]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ j : ι, ∑ k : ι, v j * v k * S j k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hmul : ∑ i : ι, S j i * S i k = (S * S) j k := (Matrix.mul_apply (M := S) (N := S)).symm
          rw [hmul, hSS]
      _ = ∑ j : ι, v j * (S.mulVec v) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  have hexp : ∑ i : ι, (v i - (S.mulVec v) i) ^ 2 =
      (∑ i : ι, v i ^ 2) - ∑ i : ι, v i * (S.mulVec v) i := by
    have hterm : ∀ i : ι, (v i - (S.mulVec v) i) ^ 2 =
        v i ^ 2 - 2 * (v i * (S.mulVec v) i) + ((S.mulVec v) i) ^ 2 := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hSq]
    ring
  linarith

private lemma quad_nonneg_of_symm_idem {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) (hST : Sᵀ = S) (hSS : S * S = S) (v : ι → ℝ) :
    0 ≤ ∑ i : ι, v i * (S.mulVec v) i := by
  have hSq : ∑ i : ι, ((S.mulVec v) i) ^ 2 = ∑ i : ι, v i * (S.mulVec v) i := by
    calc ∑ i : ι, ((S.mulVec v) i) ^ 2
        = ∑ i : ι, (S.mulVec v) i * (S.mulVec v) i :=
          Finset.sum_congr rfl fun i _ => sq _
      _ = ∑ i : ι, (∑ j : ι, S i j * v j) * (∑ k : ι, S i k * v k) := by
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, ∑ k : ι, v j * v k * (∑ i : ι, S j i * S i k) := by
          have h1 : ∀ i : ι, (∑ j : ι, S i j * v j) * (∑ k : ι, S i k * v k) =
              ∑ j : ι, ∑ k : ι, v j * v k * (S j i * S i k) := by
            intro i
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hji : S j i = S i j := congrFun (congrFun hST i) j
            rw [hji]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ j : ι, ∑ k : ι, v j * v k * S j k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hmul : ∑ i : ι, S j i * S i k = (S * S) j k := (Matrix.mul_apply (M := S) (N := S)).symm
          rw [hmul, hSS]
      _ = ∑ j : ι, v j * (S.mulVec v) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  rw [← hSq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma MA_centered_sq (q : ℕ) [Fact q.Prime] :
    (MA q - E2 q) * (MA q - E2 q) =
      kronR (M0 q) (E0 q) + kronR (E0 q) (M0 q) + kronR (M0 q) (M0 q) := by
  have hdecomp : MA q - E2 q =
      kronR (K0 q) (E0 q) + kronR (E0 q) (K0 q) + kronR (K0 q) (K0 q) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [MA, E2, K0, kronR, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [hdecomp]
  simp only [Matrix.add_mul, Matrix.mul_add, kronR_mul, K0_mul_K0, K0_mul_E0, E0_mul_K0, E0_mul_E0]
  have hzero0 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by
    ext a b; simp [kronR]
  have hzero5 : kronR (M0 q) (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by ext a b; simp [kronR]
  have hzero6 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) (M0 q) = 0 := by ext a b; simp [kronR]
  rw [hzero0, hzero5, hzero6]
  abel

lemma MA_mul_MA_sub_E2 (q : ℕ) [Fact q.Prime] :
    MA q * MA q - E2 q = (MA q - E2 q) * (MA q - E2 q) := by
  have hME : MA q * E2 q = E2 q := by rw [MA, E2, kronR_mul, P0_mul_E0]
  have hEM : E2 q * MA q = E2 q := by rw [MA, E2, kronR_mul, E0_mul_P0]
  have hEE : E2 q * E2 q = E2 q := by rw [E2, kronR_mul, E0_mul_E0]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hME, hEM, hEE]
  abel

theorem quad_MA_centered_sq_le (q : ℕ) [Fact q.Prime] (v : Idx2 q → ℝ) :
    ∑ a : Idx2 q, ((MA q - E2 q).mulVec v a) ^ 2 ≤ (1 / (q : ℝ)) * ∑ a : Idx2 q, v a ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  let Q0 : Matrix (Idx q) (Idx q) ℝ := (q : ℝ) • M0 q
  have hQ0_T : Q0ᵀ = Q0 := by simp [Q0, M0_transpose]
  have hQ0_sq : Q0 * Q0 = Q0 := by
    simp only [Q0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, M0_mul_M0]
    ext a b; simp [Matrix.smul_apply, smul_eq_mul, hq_ne]
  have hQ0_E0 : Q0 * E0 q = 0 := by simp [Q0, M0_mul_E0]
  have hE0_Q0 : E0 q * Q0 = 0 := by simp [Q0, E0_mul_M0]
  let S1 : Matrix (Idx2 q) (Idx2 q) ℝ := kronR Q0 (E0 q)
  let S2 : Matrix (Idx2 q) (Idx2 q) ℝ := kronR (E0 q) Q0
  let S3 : Matrix (Idx2 q) (Idx2 q) ℝ := kronR Q0 Q0
  let S : Matrix (Idx2 q) (Idx2 q) ℝ := S1 + S2 + S3
  have hS3_T : S3ᵀ = S3 := by rw [kronR_transpose, hQ0_T]
  have hS3_sq : S3 * S3 = S3 := by rw [kronR_mul, hQ0_sq]
  have hS_T : Sᵀ = S := by
    simp only [S, S1, S2, S3, Matrix.transpose_add, kronR_transpose, hQ0_T, E0_transpose]
  have hS_sq : S * S = S := by
    have hz1 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by
      ext a b; simp [kronR]
    have hz2 : kronR Q0 (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by ext a b; simp [kronR]
    have hz3 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) Q0 = 0 := by ext a b; simp [kronR]
    simp only [S, S1, S2, S3, Matrix.add_mul, Matrix.mul_add, kronR_mul, hQ0_sq, E0_mul_E0,
      hQ0_E0, hE0_Q0, hz1, hz2, hz3]
    abel
  have hD_T : (MA q - E2 q)ᵀ = MA q - E2 q := by
    rw [Matrix.transpose_sub, MA_transpose, E2, kronR_transpose, E0_transpose]
  have hLHS : ∑ a : Idx2 q, ((MA q - E2 q).mulVec v a) ^ 2 =
      ∑ a : Idx2 q, v a * (((MA q - E2 q) * (MA q - E2 q)).mulVec v a) := by
    calc ∑ a : Idx2 q, ((MA q - E2 q).mulVec v a) ^ 2
        = ∑ a : Idx2 q, ((MA q - E2 q).mulVec v a) * ((MA q - E2 q).mulVec v a) :=
          Finset.sum_congr rfl fun a _ => sq _
      _ = ∑ a : Idx2 q, (∑ b : Idx2 q, (MA q - E2 q) a b * v b) *
            (∑ c : Idx2 q, (MA q - E2 q) a c * v c) := by
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ b : Idx2 q, ∑ c : Idx2 q, v b * v c *
            (∑ a : Idx2 q, (MA q - E2 q) b a * (MA q - E2 q) a c) := by
          have h1 : ∀ a : Idx2 q,
              (∑ b : Idx2 q, (MA q - E2 q) a b * v b) *
              (∑ c : Idx2 q, (MA q - E2 q) a c * v c) =
              ∑ b : Idx2 q, ∑ c : Idx2 q, v b * v c * ((MA q - E2 q) b a * (MA q - E2 q) a c) := by
            intro a
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hba : (MA q - E2 q) b a = (MA q - E2 q) a b := congrFun (congrFun hD_T a) b
            rw [hba]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ b : Idx2 q, v b * (((MA q - E2 q) * (MA q - E2 q)).mulVec v b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
  rw [hLHS, MA_centered_sq]
  have hrel : kronR (M0 q) (E0 q) + kronR (E0 q) (M0 q) + kronR (M0 q) (M0 q) =
      (1 / (q : ℝ)) • S - (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • S3 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [S, S1, S2, S3, Q0, kronR, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp [hq_ne]
    ring
  rw [hrel]
  have hsplit : ∑ a : Idx2 q,
      v a * (((1 / (q : ℝ)) • S - (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • S3).mulVec v a) =
      (1 / (q : ℝ)) * (∑ a : Idx2 q, v a * (S.mulVec v a)) -
      (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) * (∑ a : Idx2 q, v a * (S3.mulVec v a)) := by
    have hterm : ∀ a : Idx2 q,
        v a * (((1 / (q : ℝ)) • S - (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • S3).mulVec v a) =
        (1 / (q : ℝ)) * (v a * (S.mulVec v a)) -
        (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) * (v a * (S3.mulVec v a)) := by
      intro a
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hS_le := quad_le_of_symm_idem S hS_T hS_sq v
  have hS3_ge := quad_nonneg_of_symm_idem S3 hS3_T hS3_sq v
  have hcoef_nonneg : 0 ≤ 1 / (q : ℝ) - 1 / (q : ℝ) ^ 2 := by
    have : 1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
      rw [one_div_le_one_div (sq_pos_of_pos hq_pos) hq_pos]
      nlinarith
    linarith
  have hdrop : 0 ≤ (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) * (∑ a : Idx2 q, v a * (S3.mulVec v a)) :=
    mul_nonneg hcoef_nonneg hS3_ge
  have hmul : (1 / (q : ℝ)) * (∑ a : Idx2 q, v a * (S.mulVec v a)) ≤
      (1 / (q : ℝ)) * (∑ a : Idx2 q, v a ^ 2) :=
    mul_le_mul_of_nonneg_left hS_le (by positivity)
  linarith

theorem quad_MA_ge (q : ℕ) [Fact q.Prime] (v : Idx2 q → ℝ) :
    -(1 / Real.sqrt (q : ℝ)) * ∑ a : Idx2 q, v a ^ 2 ≤
      ∑ a : Idx2 q, v a * ((MA q).mulVec v a) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hE2_nonneg : 0 ≤ ∑ a : Idx2 q, v a * ((E2 q).mulVec v a) := by
    have heq : ∑ a : Idx2 q, v a * ((E2 q).mulVec v a) =
        (1 / (q : ℝ) ^ 6) * (∑ a : Idx2 q, v a) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, E2_entry, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [heq]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun a => (MA q - E2 q).mulVec v a)
  have hnorm_sq := quad_MA_centered_sq_le q v
  have hprod_le : (∑ a : Idx2 q, v a * (MA q - E2 q).mulVec v a) ^ 2 ≤
      ((1 / Real.sqrt (q : ℝ)) * ∑ a : Idx2 q, v a ^ 2) ^ 2 := by
    calc (∑ a : Idx2 q, v a * (MA q - E2 q).mulVec v a) ^ 2
        ≤ (∑ a : Idx2 q, v a ^ 2) * (∑ a : Idx2 q, ((MA q - E2 q).mulVec v a) ^ 2) := hcs
      _ ≤ (∑ a : Idx2 q, v a ^ 2) * ((1 / (q : ℝ)) * ∑ a : Idx2 q, v a ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sq (Finset.sum_nonneg fun a _ => sq_nonneg _)
      _ = ((1 / Real.sqrt (q : ℝ)) * ∑ a : Idx2 q, v a ^ 2) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]; ring
  have hbound : -(1 / Real.sqrt (q : ℝ)) * ∑ a : Idx2 q, v a ^ 2 ≤
      ∑ a : Idx2 q, v a * (MA q - E2 q).mulVec v a := by
    have hR : 0 ≤ (1 / Real.sqrt (q : ℝ)) * ∑ a : Idx2 q, v a ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    nlinarith [sq_nonneg (∑ a : Idx2 q, v a * (MA q - E2 q).mulVec v a)]
  have hsplit : ∑ a : Idx2 q, v a * ((MA q).mulVec v a) =
      (∑ a : Idx2 q, v a * ((MA q - E2 q).mulVec v a)) +
      (∑ a : Idx2 q, v a * ((E2 q).mulVec v a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.sub_mulVec, Pi.sub_apply]
    ring
  linarith

/-! ### Section D: General orthogonal projection lemmas and almost-commutation of `E_I, E_U` -/

private lemma pinchOp_inner_self_adj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (z w : EuclideanSpace ℂ (ι × ι)) :
    ⟪z, pinchOp X w⟫_ℂ = ⟪pinchOp X z, w⟫_ℂ := by
  simp only [pinchOp_apply, inner_sum, sum_inner, inner_smul_right, inner_smul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (atom X i) z, mul_comm]
  simp

private lemma pinchOp_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    pinchOp X (pinchOp X z) = pinchOp X z := by
  conv_lhs => rw [pinchOp_apply X z]
  conv_rhs => rw [pinchOp_apply X z]
  change (pinchOp X).toLinearMap (∑ i : ι, ⟪atom X i, z⟫_ℂ • atom X i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change pinchOp X (⟪atom X i, z⟫_ℂ • atom X i) = _
  rw [map_smul (pinchOp X), pinchOp_apply_atom_self X hX i]

private lemma inner_atom_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (i : ι) (z : EuclideanSpace ℂ (ι × ι)) :
    ⟪atom X i, pinchOp X z⟫_ℂ = ⟪atom X i, z⟫_ℂ := by
  rw [pinchOp_inner_self_adj, pinchOp_apply_atom_self X hX i]

private lemma norm_sq_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    ‖pinchOp X z‖ ^ 2 = ∑ i : ι, ‖⟪atom X i, z⟫_ℂ‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : ((‖pinchOp X z‖ ^ 2 : ℝ) : ℂ) = ⟪pinchOp X z, pinchOp X z⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (pinchOp X z)).symm
  rw [h1, Complex.ofReal_sum]
  rw [pinchOp_inner_self_adj, pinchOp_idem X hX z]
  conv_lhs => rw [pinchOp_apply X z]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma norm_sq_sub_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    ‖z - pinchOp X z‖ ^ 2 + ‖pinchOp X z‖ ^ 2 = ‖z‖ ^ 2 := by
  have horth : ⟪z - pinchOp X z, pinchOp X z⟫_ℂ = 0 := by
    rw [inner_sub_left, pinchOp_inner_self_adj X (pinchOp X z) z, pinchOp_idem X hX z,
      pinchOp_inner_self_adj X z z, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z - pinchOp X z) (pinchOp X z) horth
  simp only [← sq, sub_add_cancel] at hpyth
  exact hpyth.symm

/-- Normalized identity vector `|I⟩ / √|ι|` in `EuclideanSpace ℂ (ι × ι)`. -/
private noncomputable def idVec (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι × ι) :=
  (1 / (Real.sqrt (Fintype.card ι : ℝ) : ℂ)) • ∑ i : ι, atom (1 : Matrix ι ι ℂ) i

private lemma sum_atom_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) :
    ∑ i : ι, atom X i = ∑ i : ι, atom (1 : Matrix ι ι ℂ) i := by
  have hXX : X * Xᴴ = 1 := mul_eq_one_comm.mp hX
  ext ⟨k, l⟩
  change (∑ i : ι, atom X i).ofLp (k, l) = (∑ i : ι, atom (1 : Matrix ι ι ℂ) i).ofLp (k, l)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, atom_apply]
  have h1 : (∑ i : ι, X k i * star (X l i)) = (X * Xᴴ) k l := by
    rw [Matrix.mul_apply]; rfl
  have h2 : (∑ i : ι, (1 : Matrix ι ι ℂ) k i * star ((1 : Matrix ι ι ℂ) l i)) =
      (1 : Matrix ι ι ℂ) k l := by
    rw [Finset.sum_eq_single k]
    · by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl, Ne.symm hkl]
    · intro i _ hik; simp [Matrix.one_apply_ne (Ne.symm hik)]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  rw [h1, hXX, h2]

private lemma inner_atom_idVec {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (i : ι) :
    ⟪atom X i, idVec ι⟫_ℂ = 1 / (Real.sqrt (Fintype.card ι : ℝ) : ℂ) := by
  rw [idVec, ← sum_atom_eq X hX, inner_smul_right, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_atom_self_eq_ite X hX i i]; simp
  · intro j _ hji; rw [inner_atom_self_eq_ite X hX i j]; simp [Ne.symm hji]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma inner_idVec_self {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    ⟪idVec ι, idVec ι⟫_ℂ = 1 := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show ⟪idVec ι, idVec ι⟫_ℂ =
      ⟪(1 / (Real.sqrt (Fintype.card ι : ℝ) : ℂ)) • ∑ i : ι, atom (1 : Matrix ι ι ℂ) i, idVec ι⟫_ℂ from rfl,
    inner_smul_left, sum_inner]
  have hterm : ∀ i : ι, ⟪atom (1 : Matrix ι ι ℂ) i, idVec ι⟫_ℂ =
      1 / (Real.sqrt (Fintype.card ι : ℝ) : ℂ) :=
    inner_atom_idVec 1 (by simp)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : (Real.sqrt (Fintype.card ι : ℝ) : ℂ) * (Real.sqrt (Fintype.card ι : ℝ) : ℂ) =
      (Fintype.card ι : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hn_pos.le
  rw [map_div₀, map_one, Complex.conj_ofReal]
  field_simp [show (Real.sqrt (Fintype.card ι : ℝ) : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne']
  rw [sq, hsq]

private lemma pinchOp_idVec {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) :
    pinchOp X (idVec ι) = idVec ι := by
  rw [pinchOp_apply]
  simp_rw [inner_atom_idVec X hX, ← Finset.smul_sum, sum_atom_eq X hX]
  rfl

/-- Depolarizing rank-one projection `z ↦ ⟪idVec, z⟫ • idVec`. -/
private noncomputable def depol (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (innerSL ℂ (idVec ι)).smulRight (idVec ι)

private lemma depol_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (z : EuclideanSpace ℂ (ι × ι)) :
    depol ι z = ⟪idVec ι, z⟫_ℂ • idVec ι := rfl

private lemma depol_inner_self_adj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z w : EuclideanSpace ℂ (ι × ι)) :
    ⟪z, depol ι w⟫_ℂ = ⟪depol ι z, w⟫_ℂ := by
  simp only [depol_apply, inner_smul_right, inner_smul_left]
  rw [← inner_conj_symm (idVec ι) z, mul_comm]
  simp

private lemma depol_idem {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (z : EuclideanSpace ℂ (ι × ι)) :
    depol ι (depol ι z) = depol ι z := by
  rw [depol_apply, depol_apply, inner_smul_right, inner_idVec_self, mul_one]

private lemma pinchOp_depol {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    pinchOp X (depol ι z) = depol ι z := by
  rw [depol_apply, map_smul, pinchOp_idVec X hX]

private lemma depol_pinchOp {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    depol ι (pinchOp X z) = depol ι z := by
  rw [depol_apply, depol_apply, pinchOp_inner_self_adj, pinchOp_idVec X hX]

/-- Centered pinching projection `E_X - depol`. -/
private noncomputable def centered {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  pinchOp X - depol ι

private lemma centered_inner_self_adj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (z w : EuclideanSpace ℂ (ι × ι)) :
    ⟪z, centered X w⟫_ℂ = ⟪centered X z, w⟫_ℂ := by
  simp only [centered, ContinuousLinearMap.sub_apply, inner_sub_right, inner_sub_left,
    pinchOp_inner_self_adj, depol_inner_self_adj]

private lemma centered_idem {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    centered X (centered X z) = centered X z := by
  simp only [centered, ContinuousLinearMap.sub_apply, map_sub,
    pinchOp_idem X hX, pinchOp_depol X hX, depol_pinchOp X hX, depol_idem]
  abel

private lemma norm_sq_sub_centered {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    ‖z - centered X z‖ ^ 2 + ‖centered X z‖ ^ 2 = ‖z‖ ^ 2 := by
  have horth : ⟪z - centered X z, centered X z⟫_ℂ = 0 := by
    rw [inner_sub_left, centered_inner_self_adj X (centered X z) z, centered_idem X hX z,
      centered_inner_self_adj X z z, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z - centered X z) (centered X z) horth
  simp only [← sq, sub_add_cancel] at hpyth
  exact hpyth.symm

private lemma depol_centered {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    depol ι (centered X z) = 0 := by
  simp [centered, depol_pinchOp X hX, depol_idem]

private lemma sum_inner_atom_centered {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    ∑ i : ι, ⟪atom X i, centered X z⟫_ℂ = 0 := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs_ne : (Real.sqrt (Fintype.card ι : ℝ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne'
  have h0 : ⟪idVec ι, centered X z⟫_ℂ = 0 := by
    have h1 := depol_centered X hX z
    rw [depol_apply] at h1
    have h2 : ⟪idVec ι, ⟪idVec ι, centered X z⟫_ℂ • idVec ι⟫_ℂ = 0 := by rw [h1, inner_zero_right]
    rw [inner_smul_right, inner_idVec_self, mul_one] at h2
    exact h2
  rw [idVec, ← sum_atom_eq X hX, inner_smul_left, sum_inner] at h0
  have hstar_ne : star (1 / (Real.sqrt (Fintype.card ι : ℝ) : ℂ)) ≠ 0 := by
    simp [hs_ne]
  exact (mul_eq_zero.mp h0).resolve_left hstar_ne

private lemma pinchOp_centered {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    pinchOp X (centered X z) = centered X z := by
  simp [centered, pinchOp_idem X hX, pinchOp_depol X hX]

private lemma pinchOp_comm_eq_centered_comm {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    pinchOp X * pinchOp Y - pinchOp Y * pinchOp X =
      centered X * centered Y - centered Y * centered X := by
  ext z
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    centered, map_sub, pinchOp_depol X hX, pinchOp_depol Y hY,
    depol_pinchOp X hX, depol_pinchOp Y hY, depol_idem]
  abel

/-- Norm bound for the commutator of two orthogonal projections from `‖Q (P z)‖² ≤ α ‖P z‖²`. -/
private lemma commutator_norm_le_of_cross_bound {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    {α : ℝ} (hα : 0 ≤ α)
    (hcross : ∀ z : EuclideanSpace ℂ (ι × ι),
      ‖centered Y (centered X z)‖ ^ 2 ≤ α * ‖centered X z‖ ^ 2) :
    ‖pinchOp X * pinchOp Y - pinchOp Y * pinchOp X‖ ≤ Real.sqrt α := by
  rw [pinchOp_comm_eq_centered_comm X Y hX hY]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg α)
  intro z
  set P := centered X
  set Q := centered Y
  have hPz : ∀ w, P (P w) = P w := centered_idem X hX
  have hQz : ∀ w, Q (Q w) = Q w := centered_idem Y hY
  have hP_adj : ∀ u v, ⟪u, P v⟫_ℂ = ⟪P u, v⟫_ℂ := centered_inner_self_adj X
  have hQ_adj : ∀ u v, ⟪u, Q v⟫_ℂ = ⟪Q u, v⟫_ℂ := centered_inner_self_adj Y
  -- Decompose `(P Q - Q P) z = P (Q (z - P z)) - (Q (P z) - P (Q (P z)))`
  set u := P (Q (z - P z))
  set v := Q (P z) - P (Q (P z))
  have hdecomp : (P * Q - Q * P) z = u - v := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, u, v,
      map_sub]
    abel
  have horth : ⟪u, -v⟫_ℂ = 0 := by
    rw [inner_neg_right]
    suffices h : ⟪u, v⟫_ℂ = 0 by simp [h]
    dsimp [u, v]
    rw [← hP_adj, map_sub P, hPz, sub_self, inner_zero_right]
  have hpyth : ‖(P * Q - Q * P) z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (-v) horth
    simp only [← sq, norm_neg] at h
    rw [hdecomp, sub_eq_add_neg, h]
  -- Bound `‖v‖² ≤ ‖Q (P z)‖² ≤ α ‖P z‖²`
  have hv_le : ‖v‖ ^ 2 ≤ α * ‖P z‖ ^ 2 := by
    have h1 := norm_sq_sub_centered X hX (Q (P z))
    have h2 : ‖v‖ ^ 2 ≤ ‖Q (P z)‖ ^ 2 := by
      dsimp [v]; linarith [sq_nonneg ‖P (Q (P z))‖]
    exact h2.trans (hcross z)
  -- Bound `‖u‖² ≤ α ‖z - P z‖²`
  have hu_le : ‖u‖ ^ 2 ≤ α * ‖z - P z‖ ^ 2 := by
    set w := z - P z
    have hu_sq : (‖u‖ ^ 2 : ℝ) = (⟪Q (P (Q w)), w⟫_ℂ).re := by
      have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm
      have h2 : ⟪u, u⟫_ℂ = ⟪Q (P (Q w)), w⟫_ℂ := by
        dsimp [u]
        rw [hP_adj, hPz, hQ_adj]
      have h3 := congrArg Complex.re (h1.trans h2)
      exact (Complex.ofReal_re (‖u‖ ^ 2)).symm.trans h3
    have hcs : ‖u‖ ^ 2 ≤ ‖Q (P (Q w))‖ * ‖w‖ := by
      rw [hu_sq]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hQPQ : ‖Q (P (Q w))‖ ^ 2 ≤ α * ‖u‖ ^ 2 := hcross (Q w)
    have h4 : ‖u‖ ^ 4 ≤ α * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      calc ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖Q (P (Q w))‖ * ‖w‖) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs 2
        _ = ‖Q (P (Q w))‖ ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ (α * ‖u‖ ^ 2) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hQPQ (sq_nonneg _)
        _ = α * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by ring
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; simp; positivity
    · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hu0
      nlinarith
  have hsum_sq : ‖(P * Q - Q * P) z‖ ^ 2 ≤ (Real.sqrt α * ‖z‖) ^ 2 := by
    have hpyth_z := norm_sq_sub_centered X hX z
    rw [mul_pow, Real.sq_sqrt hα]
    nlinarith
  nlinarith [norm_nonneg ((P * Q - Q * P) z), mul_nonneg (Real.sqrt_nonneg α) (norm_nonneg z)]

/-! ### Section F: Two-channel repair upper bound `d(B, C)² ≤ 1 - (1 - 1/√q)² / 4` -/

/-- Elementary operator-norm upper bound on `‖E_X - E_Y‖²` from a quadratic lower bound on the
symmetric overlap matrix `M i j = ‖(Xᴴ * Y) i j‖²`. -/
private lemma pinchOp_sub_norm_sq_le_of_quad_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsym : ∀ i j : ι, ‖(Xᴴ * Y) i j‖ ^ 2 = ‖(Xᴴ * Y) j i‖ ^ 2)
    (hquad : ∀ v : ι → ℝ,
      c * ∑ i : ι, v i ^ 2 ≤ ∑ i : ι, v i * (∑ j : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v j)) :
    ‖pinchOp X - pinchOp Y‖ ^ 2 ≤ 1 - c ^ 2 := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  suffices hle : ‖pinchOp X - pinchOp Y‖ ≤ Real.sqrt (1 - c ^ 2) by
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [Real.sq_sqrt h1c] at this
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  set P := pinchOp X
  set Q := pinchOp Y
  -- Helper: `c² ∑ v² ≤ ∑_j (∑_i M i j v i)²`
  have hM_sq : ∀ v : ι → ℝ,
      c ^ 2 * ∑ i : ι, v i ^ 2 ≤ ∑ j : ι, (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v i) ^ 2 := by
    intro v
    have hq := hquad v
    have hq' : c * ∑ i : ι, v i ^ 2 ≤ ∑ j : ι, v j * (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v i) := by
      convert hq using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsym i j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v
      (fun j => ∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v i)
    have hnn : 0 ≤ c * ∑ i : ι, v i ^ 2 := mul_nonneg hc0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hsq : (c * ∑ i : ι, v i ^ 2) ^ 2 ≤
        (∑ i : ι, v i ^ 2) * (∑ j : ι, (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v i) ^ 2) :=
      (pow_le_pow_left₀ hnn hq' 2).trans hcs
    by_cases hv0 : ∑ i : ι, v i ^ 2 = 0
    · rw [hv0, mul_zero]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    · have hv_pos : 0 < ∑ i : ι, v i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hv0)
      nlinarith
  -- From `hM_sq`, deduce `c² ‖P w‖² ≤ ‖Q (P w)‖²` and `c² ‖Q w‖² ≤ ‖P (Q w)‖²`
  have hQP : ∀ w : EuclideanSpace ℂ (ι × ι), c ^ 2 * ‖P w‖ ^ 2 ≤ ‖Q (P w)‖ ^ 2 := by
    intro w
    rw [norm_sq_pinchOp Y hY (P w), norm_sq_pinchOp X hX w]
    let a : ι → ℂ := fun i => ⟪atom X i, w⟫_ℂ
    have hinner : ∀ j : ι, ⟪atom Y j, P w⟫_ℂ = ∑ i : ι, ((‖(Xᴴ * Y) i j‖ ^ 2 : ℝ) : ℂ) * a i := by
      intro j
      dsimp [P]
      rw [pinchOp_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, inner_atom_atom]
      have hEntry : (Yᴴ * X) j i = star ((Xᴴ * Y) i j) := by
        have h1 : (Yᴴ * X) = (Xᴴ * Y)ᴴ := by simp [Matrix.conjTranspose_mul]
        rw [h1, Matrix.conjTranspose_apply]
      rw [hEntry, norm_star, mul_comm]
    simp_rw [hinner]
    let vRe : ι → ℝ := fun i => (a i).re
    let vIm : ι → ℝ := fun i => (a i).im
    have hnorm_j : ∀ j : ι,
        ‖∑ i : ι, ((‖(Xᴴ * Y) i j‖ ^ 2 : ℝ) : ℂ) * a i‖ ^ 2 =
        (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * vRe i) ^ 2 +
        (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * vIm i) ^ 2 := by
      intro j
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (∑ i : ι, ((‖(Xᴴ * Y) i j‖ ^ 2 : ℝ) : ℂ) * a i).re =
          ∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * vRe i := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
      have him : (∑ i : ι, ((‖(Xᴴ * Y) i j‖ ^ 2 : ℝ) : ℂ) * a i).im =
          ∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * vIm i := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rfl
      rw [hre, him]; ring
    simp_rw [hnorm_j, Finset.sum_add_distrib]
    have ha_sum : ∑ i : ι, ‖a i‖ ^ 2 = (∑ i : ι, vRe i ^ 2) + (∑ i : ι, vIm i ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [vRe, vIm]; ring
    rw [ha_sum, mul_add]
    exact add_le_add (hM_sq vRe) (hM_sq vIm)
  have hPQ : ∀ w : EuclideanSpace ℂ (ι × ι), c ^ 2 * ‖Q w‖ ^ 2 ≤ ‖P (Q w)‖ ^ 2 := by
    intro w
    rw [norm_sq_pinchOp X hX (Q w), norm_sq_pinchOp Y hY w]
    let b : ι → ℂ := fun j => ⟪atom Y j, w⟫_ℂ
    have hinner : ∀ i : ι, ⟪atom X i, Q w⟫_ℂ = ∑ j : ι, ((‖(Xᴴ * Y) j i‖ ^ 2 : ℝ) : ℂ) * b j := by
      intro i
      dsimp [Q]
      rw [pinchOp_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, inner_atom_atom, hsym i j, mul_comm]
    simp_rw [hinner]
    let vRe : ι → ℝ := fun j => (b j).re
    let vIm : ι → ℝ := fun j => (b j).im
    have hnorm_i : ∀ i : ι,
        ‖∑ j : ι, ((‖(Xᴴ * Y) j i‖ ^ 2 : ℝ) : ℂ) * b j‖ ^ 2 =
        (∑ j : ι, ‖(Xᴴ * Y) j i‖ ^ 2 * vRe j) ^ 2 +
        (∑ j : ι, ‖(Xᴴ * Y) j i‖ ^ 2 * vIm j) ^ 2 := by
      intro i
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (∑ j : ι, ((‖(Xᴴ * Y) j i‖ ^ 2 : ℝ) : ℂ) * b j).re =
          ∑ j : ι, ‖(Xᴴ * Y) j i‖ ^ 2 * vRe j := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
      have him : (∑ j : ι, ((‖(Xᴴ * Y) j i‖ ^ 2 : ℝ) : ℂ) * b j).im =
          ∑ j : ι, ‖(Xᴴ * Y) j i‖ ^ 2 * vIm j := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rfl
      rw [hre, him]; ring
    simp_rw [hnorm_i, Finset.sum_add_distrib]
    have hb_sum : ∑ j : ι, ‖b j‖ ^ 2 = (∑ j : ι, vRe j ^ 2) + (∑ j : ι, vIm j ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [vRe, vIm]; ring
    rw [hb_sum, mul_add]
    exact add_le_add (hM_sq vRe) (hM_sq vIm)
  -- Orthogonal decomposition `(P - Q) z = P (z - Q z) - (Q z - P (Q z))`
  set u := P (z - Q z)
  set v := Q z - P (Q z)
  have hdecomp : (P - Q) z = u - v := by
    simp only [ContinuousLinearMap.sub_apply, u, v, map_sub]; abel
  have horth : ⟪u, -v⟫_ℂ = 0 := by
    rw [inner_neg_right]
    suffices h : ⟪u, v⟫_ℂ = 0 by simp [h]
    dsimp [u, v]
    rw [← pinchOp_inner_self_adj X, map_sub (pinchOp X), pinchOp_idem X hX, sub_self, inner_zero_right]
  have hpyth : ‖(P - Q) z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (-v) horth
    simp only [← sq, norm_neg] at h
    rw [hdecomp, sub_eq_add_neg, h]
  have hv_le : ‖v‖ ^ 2 ≤ (1 - c ^ 2) * ‖Q z‖ ^ 2 := by
    have h1 := norm_sq_sub_pinchOp X hX (Q z)
    have h2 := hPQ z
    dsimp [v]; nlinarith
  have hu_le : ‖u‖ ^ 2 ≤ (1 - c ^ 2) * ‖z - Q z‖ ^ 2 := by
    set w := z - Q z
    have hQw0 : Q w = 0 := by dsimp [w]; rw [map_sub (pinchOp Y), pinchOp_idem Y hY, sub_self]
    have hPw_orth : ‖u - Q u‖ ^ 2 ≤ (1 - c ^ 2) * ‖u‖ ^ 2 := by
      have h1 := norm_sq_sub_pinchOp Y hY u
      have h2 := hQP w
      nlinarith
    have hu_sq : (‖u‖ ^ 2 : ℝ) = (⟪u - Q u, w⟫_ℂ).re := by
      have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm
      have h2 : ⟪u, u⟫_ℂ = ⟪u - Q u, w⟫_ℂ := by
        rw [inner_sub_left, ← pinchOp_inner_self_adj Y, hQw0, inner_zero_right, sub_zero]
        dsimp [u]
        rw [pinchOp_inner_self_adj X, pinchOp_idem X hX]
      have h3 := congrArg Complex.re (h1.trans h2)
      exact (Complex.ofReal_re (‖u‖ ^ 2)).symm.trans h3
    have hcs : ‖u‖ ^ 2 ≤ ‖u - Q u‖ * ‖w‖ := by
      rw [hu_sq]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h4 : ‖u‖ ^ 4 ≤ (1 - c ^ 2) * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      calc ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖u - Q u‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
        _ = ‖u - Q u‖ ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ ((1 - c ^ 2) * ‖u‖ ^ 2) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hPw_orth (sq_nonneg _)
        _ = (1 - c ^ 2) * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by ring
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; simp; positivity
    · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hu0
      nlinarith
  have hsum_sq : ‖(P - Q) z‖ ^ 2 ≤ (Real.sqrt (1 - c ^ 2) * ‖z‖) ^ 2 := by
    have hpyth_z := norm_sq_sub_pinchOp Y hY z
    rw [mul_pow, Real.sq_sqrt h1c]
    nlinarith
  nlinarith [norm_nonneg ((P - Q) z), mul_nonneg (Real.sqrt_nonneg (1 - c ^ 2)) (norm_nonneg z)]


/-! ### Dual-sparse twisted family on `N = 2 q^9` -/

abbrev Idx3 (q : ℕ) := Idx q × Idx2 q
abbrev DualSparseIdx (q : ℕ) := Bool × Idx3 q

lemma card_idx3 (q : ℕ) [Fact q.Prime] : Fintype.card (Idx3 q) = q ^ 9 := by
  rw [Fintype.card_prod, card_idx, card_idx2]
  ring

lemma card_dualSparseIdx (q : ℕ) [Fact q.Prime] :
    Fintype.card (DualSparseIdx q) = 2 * q ^ 9 := by
  rw [Fintype.card_prod, Fintype.card_bool, card_idx3]

private lemma sum_dualSparseIdx {q : ℕ} [Fact q.Prime] {α : Type*} [AddCommMonoid α]
    (f : DualSparseIdx q → α) :
    ∑ i : DualSparseIdx q, f i = (∑ a : Idx3 q, f (true, a)) + (∑ a : Idx3 q, f (false, a)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]

/-- Narrow half `S = A₀ ⊗ A = A₀ ⊗ A₀ ⊗ A₀` on `Idx3 q` of order `q^9`. -/
noncomputable def S (q : ℕ) [Fact q.Prime] : Matrix (Idx3 q) (Idx3 q) ℂ :=
  fun a b => A0 q a.1 b.1 * A q a.2 b.2

/-- Broad half `T = A₀ ⊗ F` on `Idx3 q` of order `q^9`. -/
noncomputable def T (q : ℕ) [Fact q.Prime] : Matrix (Idx3 q) (Idx3 q) ℂ :=
  fun a b => A0 q a.1 b.1 * F q a.2 b.2

/-- Block-diagonal Hermitian unitary `W = diag(S, T)` of order `2 q^9`. -/
noncomputable def W (q : ℕ) [Fact q.Prime] : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ :=
  fun i j =>
    if i.1 = j.1 then (if i.1 then S q i.2 j.2 else T q i.2 j.2) else 0

/-- Hadamard involution `H = H₂ ⊗ I_(q^9)` of order `2 q^9`. -/
noncomputable def H (q : ℕ) : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ :=
  fun i j =>
    if i.2 = j.2 then
      if i.1 = false ∧ j.1 = false then -1 / (Real.sqrt 2 : ℂ) else 1 / (Real.sqrt 2 : ℂ)
    else 0

/-- Target unitary `U = W * H` of order `2 q^9`. -/
noncomputable def U (q : ℕ) [Fact q.Prime] : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ :=
  W q * H q

/-- First repair unitary `B = (I + iW) / √2` of order `2 q^9`. -/
noncomputable def B (q : ℕ) [Fact q.Prime] : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ :=
  ((1 / (Real.sqrt 2 : ℂ)) •
    ((1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) + Complex.I • W q))

/-- Second repair unitary `C = B * H` of order `2 q^9`. -/
noncomputable def C (q : ℕ) [Fact q.Prime] : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ :=
  B q * H q

/-! ### Hermitian, Unitary, and norm properties of `S, T, W, H, U, B, C` -/

theorem S_conjTranspose (q : ℕ) [Fact q.Prime] : (S q)ᴴ = S q := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.conjTranspose_apply, S, star_mul']
  have h1 : star (A0 q b1 a1) = A0 q a1 b1 := congrFun (congrFun (A0_conjTranspose q) a1) b1
  have h2 : star (A q b2 a2) = A q a2 b2 := congrFun (congrFun (A_conjTranspose q) a2) b2
  rw [h1, h2, mul_comm]

theorem S_unitary (q : ℕ) [Fact q.Prime] : (S q)ᴴ * S q = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ x1 : Idx q, ∀ x2 : Idx2 q,
      (S q)ᴴ (a1, a2) (x1, x2) * S q (x1, x2) (b1, b2) =
      ((A0 q)ᴴ a1 x1 * A0 q x1 b1) * ((A q)ᴴ a2 x2 * A q x2 b2) := by
    intro x1 x2
    simp only [Matrix.conjTranspose_apply, S, star_mul']
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : ∑ x1 : Idx q, (A0 q)ᴴ a1 x1 * A0 q x1 b1 = (1 : Matrix (Idx q) (Idx q) ℂ) a1 b1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (A0_unitary q) a1) b1
  have h2 : ∑ x2 : Idx2 q, (A q)ᴴ a2 x2 * A q x2 b2 = (1 : Matrix (Idx2 q) (Idx2 q) ℂ) a2 b2 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (A_unitary q) a2) b2
  rw [h1, h2]
  by_cases h1eq : a1 = b1 <;> by_cases h2eq : a2 = b2 <;>
    simp [Matrix.one_apply, h1eq, h2eq]

lemma S_diag_im (q : ℕ) [Fact q.Prime] (a : Idx3 q) : (S q a a).im = 0 := by
  simp [S, Complex.mul_im, A0_diag_im, A_diag_im]

lemma norm_S_le (q : ℕ) [Fact q.Prime] (a b : Idx3 q) :
    ‖S q a b‖ ≤ 1 / (q : ℝ) ^ 3 := by
  have h1 := norm_A0_le q a.1 b.1
  have h2 := norm_A_le q a.2 b.2
  rw [S, norm_mul]
  calc ‖A0 q a.1 b.1‖ * ‖A q a.2 b.2‖
      ≤ (1 / (q : ℝ)) * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 1 / (q : ℝ) ^ 3 := by ring

lemma sum_norm_col_S (q : ℕ) [Fact q.Prime] (b : Idx3 q) :
    ∑ a : Idx3 q, ‖S q a b‖ = (q : ℝ) ^ 3 := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a1 : Idx q, ∑ a2 : Idx2 q, ‖S q (a1, a2) b‖ =
      ‖A0 q a1 b.1‖ * ∑ a2 : Idx2 q, ‖A q a2 b.2‖ := by
    intro a1
    simp_rw [S, norm_mul, ← Finset.mul_sum]
  simp_rw [hterm, sum_norm_col_A, ← Finset.sum_mul, sum_norm_col_A0]
  ring

theorem T_conjTranspose (q : ℕ) [Fact q.Prime] : (T q)ᴴ = T q := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.conjTranspose_apply, T, star_mul']
  have h1 : star (A0 q b1 a1) = A0 q a1 b1 := congrFun (congrFun (A0_conjTranspose q) a1) b1
  have h2 : star (F q b2 a2) = F q a2 b2 := congrFun (congrFun (F_conjTranspose q) a2) b2
  rw [h1, h2, mul_comm]

theorem T_unitary (q : ℕ) [Fact q.Prime] : (T q)ᴴ * T q = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ x1 : Idx q, ∀ x2 : Idx2 q,
      (T q)ᴴ (a1, a2) (x1, x2) * T q (x1, x2) (b1, b2) =
      ((A0 q)ᴴ a1 x1 * A0 q x1 b1) * ((F q)ᴴ a2 x2 * F q x2 b2) := by
    intro x1 x2
    simp only [Matrix.conjTranspose_apply, T, star_mul']
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : ∑ x1 : Idx q, (A0 q)ᴴ a1 x1 * A0 q x1 b1 = (1 : Matrix (Idx q) (Idx q) ℂ) a1 b1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (A0_unitary q) a1) b1
  have h2 : ∑ x2 : Idx2 q, (F q)ᴴ a2 x2 * F q x2 b2 = (1 : Matrix (Idx2 q) (Idx2 q) ℂ) a2 b2 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (F_unitary q) a2) b2
  rw [h1, h2]
  by_cases h1eq : a1 = b1 <;> by_cases h2eq : a2 = b2 <;>
    simp [Matrix.one_apply, h1eq, h2eq]

lemma T_diag_im (q : ℕ) [Fact q.Prime] (a : Idx3 q) : (T q a a).im = 0 := by
  simp [T, Complex.mul_im, A0_diag_im, F_diag_im]

lemma norm_T_le (q : ℕ) [Fact q.Prime] (a b : Idx3 q) :
    ‖T q a b‖ ≤ 1 / (q : ℝ) ^ 4 := by
  have h1 := norm_A0_le q a.1 b.1
  rw [T, norm_mul, norm_F]
  calc ‖A0 q a.1 b.1‖ * (1 / (q : ℝ) ^ 3)
      ≤ (1 / (q : ℝ)) * (1 / (q : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 / (q : ℝ) ^ 4 := by ring

lemma sum_norm_col_T (q : ℕ) [Fact q.Prime] (b : Idx3 q) :
    ∑ a : Idx3 q, ‖T q a b‖ = (q : ℝ) ^ 4 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a1 : Idx q, ∑ a2 : Idx2 q, ‖T q (a1, a2) b‖ =
      ‖A0 q a1 b.1‖ * (q : ℝ) ^ 3 := by
    intro a1
    simp_rw [T, norm_mul, norm_F, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      card_idx2, nsmul_eq_mul]
    push_cast; field_simp [hq_ne]
  simp_rw [hterm, ← Finset.sum_mul, sum_norm_col_A0]
  ring

theorem W_conjTranspose (q : ℕ) [Fact q.Prime] : (W q)ᴴ = W q := by
  ext ⟨r, a⟩ ⟨s, b⟩
  simp only [Matrix.conjTranspose_apply, W]
  cases r <;> cases s
  · simp only [↓reduceIte, Bool.false_eq_true]
    exact congrFun (congrFun (T_conjTranspose q) a) b
  · simp
  · simp
  · simp only [↓reduceIte]
    exact congrFun (congrFun (S_conjTranspose q) a) b

theorem W_unitary (q : ℕ) [Fact q.Prime] : (W q)ᴴ * W q = 1 := by
  ext ⟨r, a⟩ ⟨s, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases r <;> cases s
  · have hzero : ∑ x : Idx3 q, (W q)ᴴ (false, a) (true, x) * W q (true, x) (false, b) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.conjTranspose_apply, W]
    rw [hzero, zero_add]
    have hT := congrFun (congrFun (T_unitary q) a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.one_apply] using hT
  · have h1 : ∑ x : Idx3 q, (W q)ᴴ (false, a) (true, x) * W q (true, x) (true, b) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.conjTranspose_apply, W]
    have h2 : ∑ x : Idx3 q, (W q)ᴴ (false, a) (false, x) * W q (false, x) (true, b) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.conjTranspose_apply, W]
    rw [h1, h2, add_zero]
    simp [Matrix.one_apply]
  · have h1 : ∑ x : Idx3 q, (W q)ᴴ (true, a) (true, x) * W q (true, x) (false, b) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.conjTranspose_apply, W]
    have h2 : ∑ x : Idx3 q, (W q)ᴴ (true, a) (false, x) * W q (false, x) (false, b) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.conjTranspose_apply, W]
    rw [h1, h2, add_zero]
    simp [Matrix.one_apply]
  · have hzero : ∑ x : Idx3 q, (W q)ᴴ (true, a) (false, x) * W q (false, x) (true, b) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.conjTranspose_apply, W]
    rw [hzero, add_zero]
    have hS := congrFun (congrFun (S_unitary q) a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.one_apply] using hS

theorem W_mul_W (q : ℕ) [Fact q.Prime] : W q * W q = 1 := by
  simpa [W_conjTranspose] using W_unitary q

theorem H_conjTranspose (q : ℕ) : (H q)ᴴ = H q := by
  ext ⟨r, a⟩ ⟨s, b⟩
  simp only [Matrix.conjTranspose_apply, H]
  by_cases hab : a = b
  · subst hab
    cases r <;> cases s <;>
      simp [Complex.star_def, Complex.conj_ofReal]
  · simp [hab, Ne.symm hab]

theorem H_unitary (q : ℕ) [Fact q.Prime] : (H q)ᴴ * H q = 1 := by
  have h2 : star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := sqrt2_mul_sqrt2_complex
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsne : star (Real.sqrt 2 : ℂ) ≠ 0 := star_ne_zero.mpr hne
  ext ⟨r, a⟩ ⟨s, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hab : a = b
  · subst hab
    have hT : ∑ x : Idx3 q, (H q)ᴴ (r, a) (true, x) * H q (true, x) (s, a) =
        (H q)ᴴ (r, a) (true, a) * H q (true, a) (s, a) := by
      rw [Finset.sum_eq_single a]
      · intro x _ hx; simp [Matrix.conjTranspose_apply, H, hx]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    have hF : ∑ x : Idx3 q, (H q)ᴴ (r, a) (false, x) * H q (false, x) (s, a) =
        (H q)ᴴ (r, a) (false, a) * H q (false, a) (s, a) := by
      rw [Finset.sum_eq_single a]
      · intro x _ hx; simp [Matrix.conjTranspose_apply, H, hx]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    rw [hT, hF]
    cases r <;> cases s <;>
      simp only [Matrix.conjTranspose_apply, H, Matrix.one_apply, Prod.mk.injEq, and_true,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, true_and, and_false, false_and,
        star_div₀, star_neg, star_one] <;>
      (field_simp [hne, hsne]; rw [h2]; ring)
  · have hT : ∑ x : Idx3 q, (H q)ᴴ (r, a) (true, x) * H q (true, x) (s, b) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxa : x = a
      · subst hxa; simp [Matrix.conjTranspose_apply, H, hab]
      · simp [Matrix.conjTranspose_apply, H, hxa]
    have hF : ∑ x : Idx3 q, (H q)ᴴ (r, a) (false, x) * H q (false, x) (s, b) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxa : x = a
      · subst hxa; simp [Matrix.conjTranspose_apply, H, hab]
      · simp [Matrix.conjTranspose_apply, H, hxa]
    rw [hT, hF, add_zero]
    simp [Matrix.one_apply, hab]

theorem H_mul_H (q : ℕ) [Fact q.Prime] : H q * H q = 1 := by
  simpa [H_conjTranspose] using H_unitary q

theorem U_unitary (q : ℕ) [Fact q.Prime] : (U q)ᴴ * U q = 1 := by
  calc (U q)ᴴ * U q = (H q)ᴴ * ((W q)ᴴ * W q) * H q := by
        simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (H q)ᴴ * H q := by rw [W_unitary, Matrix.mul_one]
    _ = 1 := H_unitary q

theorem B_unitary (q : ℕ) [Fact q.Prime] : (B q)ᴴ * B q = 1 := by
  have hBconj : (B q)ᴴ = (1 / (Real.sqrt 2 : ℂ)) •
      ((1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) - Complex.I • W q) := by
    ext i j
    simp only [B, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, star_mul', star_div₀, star_one,
      star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    have hW : (starRingEnd ℂ) (W q j i) = W q i j := congrFun (congrFun (W_conjTranspose q) i) j
    by_cases hij : i = j
    · subst hij; simp [hW]; ring
    · simp [hij, Ne.symm hij, hW]
  rw [hBconj, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcoef : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    rw [div_mul_div_comm, one_mul, sqrt2_sq_complex]
  have hprod : ((1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) - Complex.I • W q) *
      ((1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) + Complex.I • W q) =
      (2 : ℂ) • (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, W_mul_W]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) i j * Complex.I_sq
  rw [hcoef, hprod, smul_smul]
  norm_num

theorem C_unitary (q : ℕ) [Fact q.Prime] : (C q)ᴴ * C q = 1 := by
  calc (C q)ᴴ * C q = (H q)ᴴ * ((B q)ᴴ * B q) * H q := by
        simp [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (H q)ᴴ * H q := by rw [B_unitary, Matrix.mul_one]
    _ = 1 := H_unitary q

theorem B_conjTranspose_mul_C (q : ℕ) [Fact q.Prime] : (B q)ᴴ * C q = H q := by
  calc (B q)ᴴ * C q = ((B q)ᴴ * B q) * H q := by simp [C, Matrix.mul_assoc]
    _ = H q := by rw [B_unitary, Matrix.one_mul]

lemma U_apply (q : ℕ) [Fact q.Prime] (r s : Bool) (a b : Idx3 q) :
    U q (r, a) (s, b) =
      if r then S q a b / (Real.sqrt 2 : ℂ)
      else (if s then T q a b / (Real.sqrt 2 : ℂ) else -T q a b / (Real.sqrt 2 : ℂ)) := by
  rw [U, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases r
  · have hT : ∑ x : Idx3 q, W q (false, a) (true, x) * H q (true, x) (s, b) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [W]
    rw [hT, zero_add, Finset.sum_eq_single b]
    · cases s <;> simp [W, H, div_eq_mul_inv]
    · intro x _ hx; simp [H, hx]
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  · have hF : ∑ x : Idx3 q, W q (true, a) (false, x) * H q (false, x) (s, b) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [W]
    rw [hF, add_zero, Finset.sum_eq_single b]
    · cases s <;> simp [W, H, div_eq_mul_inv]
    · intro x _ hx; simp [H, hx]
    · intro hmem; exact absurd (Finset.mem_univ b) hmem

lemma C_apply_true (q : ℕ) [Fact q.Prime] (k : DualSparseIdx q) (a : Idx3 q) :
    C q k (true, a) = (B q k (true, a) + B q k (false, a)) / (Real.sqrt 2 : ℂ) := by
  rw [C, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
  · simp [H]; ring
  · intro x _ hx; simp [H, hx]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem
  · intro x _ hx; simp [H, hx]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

lemma C_apply_false (q : ℕ) [Fact q.Prime] (k : DualSparseIdx q) (a : Idx3 q) :
    C q k (false, a) = (B q k (true, a) - B q k (false, a)) / (Real.sqrt 2 : ℂ) := by
  rw [C, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
  · simp [H]; ring
  · intro x _ hx; simp [H, hx]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem
  · intro x _ hx; simp [H, hx]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

/-! ### Commutation `[E_B, E_C] = 0` -/

lemma atom_C_add_eq_atom_B_add (q : ℕ) [Fact q.Prime] (a : Idx3 q) :
    atom (C q) (true, a) + atom (C q) (false, a) =
      atom (B q) (true, a) + atom (B q) (false, a) := by
  have h2 : (Real.sqrt 2 : ℂ) * star (Real.sqrt 2 : ℂ) = 2 := by
    rw [mul_comm]; exact sqrt2_mul_sqrt2_complex
  ext ⟨k, l⟩
  change atom (C q) (true, a) (k, l) + atom (C q) (false, a) (k, l) =
    atom (B q) (true, a) (k, l) + atom (B q) (false, a) (k, l)
  simp only [atom_apply, C_apply_true, C_apply_false, star_div₀, star_add, star_sub]
  rw [div_mul_div_comm, div_mul_div_comm, h2]
  ring

theorem pinchOp_B_comm_C (q : ℕ) [Fact q.Prime] :
    pinchOp (B q) * pinchOp (C q) = pinchOp (C q) * pinchOp (B q) := by
  have hBC : (B q)ᴴ * C q = H q := B_conjTranspose_mul_C q
  have hCB : (C q)ᴴ * B q = H q := by
    calc (C q)ᴴ * B q = ((B q)ᴴ * C q)ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = (H q)ᴴ := by rw [hBC]
      _ = H q := H_conjTranspose q
  have hH_norm_sq : ∀ (r s : Bool) (a b : Idx3 q),
      ‖H q (r, a) (s, b)‖ ^ 2 = if a = b then (1 / 2 : ℝ) else 0 := by
    intro r s a b
    by_cases hab : a = b
    · subst hab
      cases r <;> cases s <;>
        simp [H, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [H, hab]
  have hformula : ∀ (X Y : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ),
      Xᴴ * Y = H q →
      ∀ x : EuclideanSpace ℂ (DualSparseIdx q × DualSparseIdx q),
        pinchOp X (pinchOp Y x) =
          ∑ a : Idx3 q,
            (((1 / 2 : ℝ) : ℂ) * ⟪atom Y (true, a) + atom Y (false, a), x⟫_ℂ) •
              (atom X (true, a) + atom X (false, a)) := by
    intro X Y hXY x
    rw [pinchOp_apply X, pinchOp_apply Y, Fintype.sum_prod_type]
    have houter : ∀ r : Bool, ∀ a : Idx3 q,
        ⟪atom X (r, a), ∑ j : DualSparseIdx q, ⟪atom Y j, x⟫_ℂ • atom Y j⟫_ℂ =
          ((1 / 2 : ℝ) : ℂ) * ⟪atom Y (true, a) + atom Y (false, a), x⟫_ℂ := by
      intro r a
      rw [inner_sum, Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ s : Bool, ∀ b : Idx3 q,
          ⟪atom X (r, a), ⟪atom Y (s, b), x⟫_ℂ • atom Y (s, b)⟫_ℂ =
            if a = b then ((1 / 2 : ℝ) : ℂ) * ⟪atom Y (s, b), x⟫_ℂ else 0 := by
        intro s b
        rw [inner_smul_right, inner_atom_atom, hXY, hH_norm_sq]
        split_ifs <;> simp [mul_comm]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
      · simp only [↓reduceIte, inner_add_left]
        ring
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    simp_rw [houter, Fintype.sum_bool, ← Finset.sum_add_distrib, ← smul_add]
  refine ContinuousLinearMap.ext fun x => ?_
  change pinchOp (B q) (pinchOp (C q) x) = pinchOp (C q) (pinchOp (B q) x)
  rw [hformula (B q) (C q) hBC x, hformula (C q) (B q) hCB x]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [atom_C_add_eq_atom_B_add q a]

/-! ### Spectral / centered-mixing bounds for `PS`, `PT`, and `U` -/

def kronR3 {q : ℕ} (X : Matrix (Idx q) (Idx q) ℝ) (Y : Matrix (Idx2 q) (Idx2 q) ℝ) :
    Matrix (Idx3 q) (Idx3 q) ℝ :=
  fun a b => X a.1 b.1 * Y a.2 b.2

lemma kronR3_mul {q : ℕ} [Fact q.Prime]
    (X1 X2 : Matrix (Idx q) (Idx q) ℝ) (Y1 Y2 : Matrix (Idx2 q) (Idx2 q) ℝ) :
    kronR3 X1 Y1 * kronR3 X2 Y2 = kronR3 (X1 * X2) (Y1 * Y2) := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronR3, Matrix.mul_apply]
  have h : ∀ c1 : Idx q, ∑ c2 : Idx2 q, X1 a1 c1 * Y1 a2 c2 * (X2 c1 b1 * Y2 c2 b2) =
      (X1 a1 c1 * X2 c1 b1) * ∑ c2 : Idx2 q, Y1 a2 c2 * Y2 c2 b2 := by
    intro c1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c2 _ => by ring
  simp_rw [h, ← Finset.sum_mul]

lemma kronR3_transpose {q : ℕ} (X : Matrix (Idx q) (Idx q) ℝ) (Y : Matrix (Idx2 q) (Idx2 q) ℝ) :
    (kronR3 X Y)ᵀ = kronR3 Xᵀ Yᵀ := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩; rfl

noncomputable def PS (q : ℕ) : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 (P0 q) (MA q)
noncomputable def PT (q : ℕ) : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 (P0 q) (E2 q)
noncomputable def E3 (q : ℕ) : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 (E0 q) (E2 q)

lemma norm_sq_S_eq_PS (q : ℕ) [Fact q.Prime] (a b : Idx3 q) :
    ‖S q a b‖ ^ 2 = PS q a b := by
  rw [S, norm_mul, mul_pow, norm_sq_A0_eq_P0, norm_sq_A_eq_MA]; rfl

lemma norm_sq_T_eq_PT (q : ℕ) [Fact q.Prime] (a b : Idx3 q) :
    ‖T q a b‖ ^ 2 = PT q a b := by
  rw [T, norm_mul, mul_pow, norm_sq_A0_eq_P0, norm_F, PT, kronR3, E2_entry]
  ring

lemma PS_transpose (q : ℕ) : (PS q)ᵀ = PS q := by
  rw [PS, kronR3_transpose, P0_transpose, MA_transpose]

lemma PT_transpose (q : ℕ) : (PT q)ᵀ = PT q := by
  rw [PT, kronR3_transpose, P0_transpose, E2, kronR_transpose, E0_transpose]

lemma E3_entry (q : ℕ) (a b : Idx3 q) : E3 q a b = 1 / (q : ℝ) ^ 9 := by
  simp only [E3, kronR3, E0, E2_entry, Matrix.of_apply]; ring

lemma E3_transpose (q : ℕ) : (E3 q)ᵀ = E3 q := by
  ext a b; simp [Matrix.transpose_apply, E3_entry]

theorem quad_PT_centered_sq_le (q : ℕ) [Fact q.Prime] (v : Idx3 q → ℝ) :
    ∑ a : Idx3 q, ((PT q - E3 q).mulVec v a) ^ 2 ≤ (1 / (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  let Q0 : Matrix (Idx q) (Idx q) ℝ := (q : ℝ) • M0 q
  have hQ0_T : Q0ᵀ = Q0 := by simp [Q0, M0_transpose]
  have hQ0_sq : Q0 * Q0 = Q0 := by
    simp only [Q0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, M0_mul_M0]
    ext a b; simp [Matrix.smul_apply, smul_eq_mul, hq_ne]
  have hE2_T : (E2 q)ᵀ = E2 q := by rw [E2, kronR_transpose, E0_transpose]
  have hE2_sq : E2 q * E2 q = E2 q := by rw [E2, kronR_mul, E0_mul_E0]
  let R : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 Q0 (E2 q)
  have hR_T : Rᵀ = R := by rw [kronR3_transpose, hQ0_T, hE2_T]
  have hR_sq : R * R = R := by rw [kronR3_mul, hQ0_sq, hE2_sq]
  have hD_eq : PT q - E3 q = kronR3 (K0 q) (E2 q) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [PT, E3, K0, kronR3, Matrix.sub_apply]; ring
  have hD_T : (PT q - E3 q)ᵀ = PT q - E3 q := by
    rw [Matrix.transpose_sub, PT_transpose, E3_transpose]
  have hD_sq : (PT q - E3 q) * (PT q - E3 q) = (1 / (q : ℝ)) • R := by
    rw [hD_eq, kronR3_mul, K0_mul_K0, hE2_sq]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [R, Q0, kronR3, Matrix.smul_apply, smul_eq_mul]
    field_simp [hq_ne]
  have hLHS : ∑ a : Idx3 q, ((PT q - E3 q).mulVec v a) ^ 2 =
      ∑ a : Idx3 q, v a * (((PT q - E3 q) * (PT q - E3 q)).mulVec v a) := by
    calc ∑ a : Idx3 q, ((PT q - E3 q).mulVec v a) ^ 2
        = ∑ a : Idx3 q, ((PT q - E3 q).mulVec v a) * ((PT q - E3 q).mulVec v a) :=
          Finset.sum_congr rfl fun a _ => sq _
      _ = ∑ a : Idx3 q, (∑ b : Idx3 q, (PT q - E3 q) a b * v b) *
            (∑ c : Idx3 q, (PT q - E3 q) a c * v c) := by
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ b : Idx3 q, ∑ c : Idx3 q, v b * v c *
            (∑ a : Idx3 q, (PT q - E3 q) b a * (PT q - E3 q) a c) := by
          have h1 : ∀ a : Idx3 q,
              (∑ b : Idx3 q, (PT q - E3 q) a b * v b) *
              (∑ c : Idx3 q, (PT q - E3 q) a c * v c) =
              ∑ b : Idx3 q, ∑ c : Idx3 q, v b * v c * ((PT q - E3 q) b a * (PT q - E3 q) a c) := by
            intro a
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hba : (PT q - E3 q) b a = (PT q - E3 q) a b := congrFun (congrFun hD_T a) b
            rw [hba]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ b : Idx3 q, v b * (((PT q - E3 q) * (PT q - E3 q)).mulVec v b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
  rw [hLHS, hD_sq]
  have hpull : ∑ a : Idx3 q, v a * (((1 / (q : ℝ)) • R).mulVec v a) =
      (1 / (q : ℝ)) * ∑ a : Idx3 q, v a * (R.mulVec v a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpull]
  exact mul_le_mul_of_nonneg_left (quad_le_of_symm_idem R hR_T hR_sq v) (by positivity)

theorem quad_PS_centered_sq_le (q : ℕ) [Fact q.Prime] (v : Idx3 q → ℝ) :
    ∑ a : Idx3 q, ((PS q - E3 q).mulVec v a) ^ 2 ≤ (1 / (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  let Q0 : Matrix (Idx q) (Idx q) ℝ := (q : ℝ) • M0 q
  have hQ0_T : Q0ᵀ = Q0 := by simp [Q0, M0_transpose]
  have hQ0_sq : Q0 * Q0 = Q0 := by
    simp only [Q0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, M0_mul_M0]
    ext a b; simp [Matrix.smul_apply, smul_eq_mul, hq_ne]
  have hQ0_E0 : Q0 * E0 q = 0 := by simp [Q0, M0_mul_E0]
  have hE0_Q0 : E0 q * Q0 = 0 := by simp [Q0, E0_mul_M0]
  have hE2_T : (E2 q)ᵀ = E2 q := by rw [E2, kronR_transpose, E0_transpose]
  have hE2_sq : E2 q * E2 q = E2 q := by rw [E2, kronR_mul, E0_mul_E0]
  let SA : Matrix (Idx2 q) (Idx2 q) ℝ := kronR Q0 (E0 q) + kronR (E0 q) Q0 + kronR Q0 Q0
  let S3 : Matrix (Idx2 q) (Idx2 q) ℝ := kronR Q0 Q0
  have hS3_T : S3ᵀ = S3 := by rw [kronR_transpose, hQ0_T]
  have hS3_sq : S3 * S3 = S3 := by rw [kronR_mul, hQ0_sq]
  have hSA_T : SAᵀ = SA := by
    simp only [SA, Matrix.transpose_add, kronR_transpose, hQ0_T, E0_transpose]
  have hSA_sq : SA * SA = SA := by
    have hz1 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by
      ext a b; simp [kronR]
    have hz2 : kronR Q0 (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by ext a b; simp [kronR]
    have hz3 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) Q0 = 0 := by ext a b; simp [kronR]
    simp only [SA, Matrix.add_mul, Matrix.mul_add, kronR_mul, hQ0_sq, E0_mul_E0,
      hQ0_E0, hE0_Q0, hz1, hz2, hz3]
    abel
  have hSA_E2 : SA * E2 q = 0 := by
    have hz1 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by
      ext a b; simp [kronR]
    have hz2 : kronR (E0 q) (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by ext a b; simp [kronR]
    have hz3 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) (E0 q) = 0 := by ext a b; simp [kronR]
    simp only [SA, E2, Matrix.add_mul, kronR_mul, hQ0_E0, E0_mul_E0, hz1, hz2, hz3, add_zero]
  have hE2_SA : E2 q * SA = 0 := by
    have hz1 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by
      ext a b; simp [kronR]
    have hz2 : kronR (E0 q) (0 : Matrix (Idx q) (Idx q) ℝ) = 0 := by ext a b; simp [kronR]
    have hz3 : kronR (0 : Matrix (Idx q) (Idx q) ℝ) (E0 q) = 0 := by ext a b; simp [kronR]
    simp only [SA, E2, Matrix.mul_add, kronR_mul, hE0_Q0, E0_mul_E0, hz1, hz2, hz3, add_zero]
  let KA : Matrix (Idx2 q) (Idx2 q) ℝ := MA q - E2 q
  have hKA_E2 : KA * E2 q = 0 := by
    dsimp [KA]
    rw [Matrix.sub_mul, MA, E2, kronR_mul, P0_mul_E0, kronR_mul, E0_mul_E0, sub_self]
  have hE2_KA : E2 q * KA = 0 := by
    dsimp [KA]
    rw [Matrix.mul_sub, MA, E2, kronR_mul, E0_mul_P0, kronR_mul, E0_mul_E0, sub_self]
  have hKA_sq : KA * KA = (1 / (q : ℝ)) • SA - (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • S3 := by
    dsimp [KA]
    rw [MA_centered_sq]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [SA, S3, Q0, kronR, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hq_ne]; ring
  have hD_decomp : PS q - E3 q =
      kronR3 (K0 q) (E2 q) + kronR3 (E0 q) KA + kronR3 (K0 q) KA := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [PS, E3, K0, KA, kronR3, Matrix.sub_apply, Matrix.add_apply]; ring
  have hD_sq_raw : (PS q - E3 q) * (PS q - E3 q) =
      kronR3 (M0 q) (E2 q) + kronR3 (E0 q) (KA * KA) + kronR3 (M0 q) (KA * KA) := by
    rw [hD_decomp]
    have hz1 : kronR3 (0 : Matrix (Idx q) (Idx q) ℝ) (0 : Matrix (Idx2 q) (Idx2 q) ℝ) = 0 := by
      ext a b; simp [kronR3]
    have hz2 : kronR3 (M0 q) (0 : Matrix (Idx2 q) (Idx2 q) ℝ) = 0 := by ext a b; simp [kronR3]
    have hz3 : kronR3 (0 : Matrix (Idx q) (Idx q) ℝ) (KA * KA) = 0 := by ext a b; simp [kronR3]
    simp only [Matrix.add_mul, Matrix.mul_add, kronR3_mul, K0_mul_K0, K0_mul_E0, E0_mul_K0,
      E0_mul_E0, hKA_E2, hE2_KA, hE2_sq, hz1, hz2, hz3]
    abel
  let R1 : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 Q0 (E2 q)
  let R2 : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 (E0 q) SA
  let R3 : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 Q0 SA
  let R : Matrix (Idx3 q) (Idx3 q) ℝ := R1 + R2 + R3
  let N1 : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 (E0 q) S3
  let N2 : Matrix (Idx3 q) (Idx3 q) ℝ := kronR3 Q0 S3
  have hR_T : Rᵀ = R := by
    simp only [R, R1, R2, R3, Matrix.transpose_add, kronR3_transpose, hQ0_T, hE2_T, E0_transpose, hSA_T]
  have hR_sq : R * R = R := by
    have hz1 : kronR3 (0 : Matrix (Idx q) (Idx q) ℝ) (0 : Matrix (Idx2 q) (Idx2 q) ℝ) = 0 := by
      ext a b; simp [kronR3]
    have hz2 : kronR3 Q0 (0 : Matrix (Idx2 q) (Idx2 q) ℝ) = 0 := by ext a b; simp [kronR3]
    have hz3 : kronR3 (0 : Matrix (Idx q) (Idx q) ℝ) SA = 0 := by ext a b; simp [kronR3]
    simp only [R, R1, R2, R3, Matrix.add_mul, Matrix.mul_add, kronR3_mul, hQ0_sq, hE2_sq,
      E0_mul_E0, hSA_sq, hQ0_E0, hE0_Q0, hSA_E2, hE2_SA, hz1, hz2, hz3]
    abel
  have hR3_T : R3ᵀ = R3 := by rw [kronR3_transpose, hQ0_T, hSA_T]
  have hR3_sq : R3 * R3 = R3 := by rw [kronR3_mul, hQ0_sq, hSA_sq]
  have hN1_T : N1ᵀ = N1 := by rw [kronR3_transpose, E0_transpose, hS3_T]
  have hN1_sq : N1 * N1 = N1 := by rw [kronR3_mul, E0_mul_E0, hS3_sq]
  have hN2_T : N2ᵀ = N2 := by rw [kronR3_transpose, hQ0_T, hS3_T]
  have hN2_sq : N2 * N2 = N2 := by rw [kronR3_mul, hQ0_sq, hS3_sq]
  have hD_sq_rel : (PS q - E3 q) * (PS q - E3 q) =
      (1 / (q : ℝ)) • R -
      (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • N1 -
      (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • R3 -
      (1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3) • N2 := by
    rw [hD_sq_raw, hKA_sq]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [R, R1, R2, R3, N1, N2, Q0, kronR3, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [hq_ne]; ring
  have hD_T : (PS q - E3 q)ᵀ = PS q - E3 q := by
    rw [Matrix.transpose_sub, PS_transpose, E3_transpose]
  have hLHS : ∑ a : Idx3 q, ((PS q - E3 q).mulVec v a) ^ 2 =
      ∑ a : Idx3 q, v a * (((PS q - E3 q) * (PS q - E3 q)).mulVec v a) := by
    calc ∑ a : Idx3 q, ((PS q - E3 q).mulVec v a) ^ 2
        = ∑ a : Idx3 q, ((PS q - E3 q).mulVec v a) * ((PS q - E3 q).mulVec v a) :=
          Finset.sum_congr rfl fun a _ => sq _
      _ = ∑ a : Idx3 q, (∑ b : Idx3 q, (PS q - E3 q) a b * v b) *
            (∑ c : Idx3 q, (PS q - E3 q) a c * v c) := by
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ b : Idx3 q, ∑ c : Idx3 q, v b * v c *
            (∑ a : Idx3 q, (PS q - E3 q) b a * (PS q - E3 q) a c) := by
          have h1 : ∀ a : Idx3 q,
              (∑ b : Idx3 q, (PS q - E3 q) a b * v b) *
              (∑ c : Idx3 q, (PS q - E3 q) a c * v c) =
              ∑ b : Idx3 q, ∑ c : Idx3 q, v b * v c * ((PS q - E3 q) b a * (PS q - E3 q) a c) := by
            intro a
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hba : (PS q - E3 q) b a = (PS q - E3 q) a b := congrFun (congrFun hD_T a) b
            rw [hba]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ b : Idx3 q, v b * (((PS q - E3 q) * (PS q - E3 q)).mulVec v b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
  rw [hLHS, hD_sq_rel]
  have hsplit : ∑ a : Idx3 q,
      v a * (((1 / (q : ℝ)) • R - (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • N1 -
        (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • R3 -
        (1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3) • N2).mulVec v a) =
      (1 / (q : ℝ)) * (∑ a : Idx3 q, v a * (R.mulVec v a)) -
      (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) * (∑ a : Idx3 q, v a * (N1.mulVec v a)) -
      (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) * (∑ a : Idx3 q, v a * (R3.mulVec v a)) -
      (1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3) * (∑ a : Idx3 q, v a * (N2.mulVec v a)) := by
    have hterm : ∀ a : Idx3 q,
        v a * (((1 / (q : ℝ)) • R - (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • N1 -
          (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) • R3 -
          (1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3) • N2).mulVec v a) =
        (1 / (q : ℝ)) * (v a * (R.mulVec v a)) -
        (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) * (v a * (N1.mulVec v a)) -
        (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) * (v a * (R3.mulVec v a)) -
        (1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3) * (v a * (N2.mulVec v a)) := by
      intro a
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hR_le := quad_le_of_symm_idem R hR_T hR_sq v
  have hN1_ge := quad_nonneg_of_symm_idem N1 hN1_T hN1_sq v
  have hR3_ge := quad_nonneg_of_symm_idem R3 hR3_T hR3_sq v
  have hN2_ge := quad_nonneg_of_symm_idem N2 hN2_T hN2_sq v
  have hc1 : 0 ≤ 1 / (q : ℝ) - 1 / (q : ℝ) ^ 2 := by
    have : 1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
      rw [one_div_le_one_div (sq_pos_of_pos hq_pos) hq_pos]; nlinarith
    linarith
  have hc2 : 0 ≤ 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 := by
    have : 1 / (q : ℝ) ^ 3 ≤ 1 / (q : ℝ) ^ 2 := by
      rw [one_div_le_one_div (pow_pos hq_pos 3) (sq_pos_of_pos hq_pos)]; nlinarith [sq_nonneg (q : ℝ)]
    linarith
  have hd1 := mul_nonneg hc1 hN1_ge
  have hd2 := mul_nonneg hc1 hR3_ge
  have hd3 := mul_nonneg hc2 hN2_ge
  have hmul : (1 / (q : ℝ)) * (∑ a : Idx3 q, v a * (R.mulVec v a)) ≤
      (1 / (q : ℝ)) * (∑ a : Idx3 q, v a ^ 2) :=
    mul_le_mul_of_nonneg_left hR_le (by positivity)
  linarith

theorem quad_PS_ge (q : ℕ) [Fact q.Prime] (v : Idx3 q → ℝ) :
    -(1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2 ≤
      ∑ a : Idx3 q, v a * ((PS q).mulVec v a) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hE3_nonneg : 0 ≤ ∑ a : Idx3 q, v a * ((E3 q).mulVec v a) := by
    have heq : ∑ a : Idx3 q, v a * ((E3 q).mulVec v a) =
        (1 / (q : ℝ) ^ 9) * (∑ a : Idx3 q, v a) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, E3_entry, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [heq]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun a => (PS q - E3 q).mulVec v a)
  have hnorm_sq := quad_PS_centered_sq_le q v
  have hprod_le : (∑ a : Idx3 q, v a * (PS q - E3 q).mulVec v a) ^ 2 ≤
      ((1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2) ^ 2 := by
    calc (∑ a : Idx3 q, v a * (PS q - E3 q).mulVec v a) ^ 2
        ≤ (∑ a : Idx3 q, v a ^ 2) * (∑ a : Idx3 q, ((PS q - E3 q).mulVec v a) ^ 2) := hcs
      _ ≤ (∑ a : Idx3 q, v a ^ 2) * ((1 / (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sq (Finset.sum_nonneg fun a _ => sq_nonneg _)
      _ = ((1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]; ring
  have hbound : -(1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2 ≤
      ∑ a : Idx3 q, v a * (PS q - E3 q).mulVec v a := by
    have hR : 0 ≤ (1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    nlinarith [sq_nonneg (∑ a : Idx3 q, v a * (PS q - E3 q).mulVec v a)]
  have hsplit : ∑ a : Idx3 q, v a * ((PS q).mulVec v a) =
      (∑ a : Idx3 q, v a * ((PS q - E3 q).mulVec v a)) +
      (∑ a : Idx3 q, v a * ((E3 q).mulVec v a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.sub_mulVec, Pi.sub_apply]; ring
  linarith

theorem quad_PT_ge (q : ℕ) [Fact q.Prime] (v : Idx3 q → ℝ) :
    -(1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2 ≤
      ∑ a : Idx3 q, v a * ((PT q).mulVec v a) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hE3_nonneg : 0 ≤ ∑ a : Idx3 q, v a * ((E3 q).mulVec v a) := by
    have heq : ∑ a : Idx3 q, v a * ((E3 q).mulVec v a) =
        (1 / (q : ℝ) ^ 9) * (∑ a : Idx3 q, v a) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, E3_entry, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [heq]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun a => (PT q - E3 q).mulVec v a)
  have hnorm_sq := quad_PT_centered_sq_le q v
  have hprod_le : (∑ a : Idx3 q, v a * (PT q - E3 q).mulVec v a) ^ 2 ≤
      ((1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2) ^ 2 := by
    calc (∑ a : Idx3 q, v a * (PT q - E3 q).mulVec v a) ^ 2
        ≤ (∑ a : Idx3 q, v a ^ 2) * (∑ a : Idx3 q, ((PT q - E3 q).mulVec v a) ^ 2) := hcs
      _ ≤ (∑ a : Idx3 q, v a ^ 2) * ((1 / (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sq (Finset.sum_nonneg fun a _ => sq_nonneg _)
      _ = ((1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]; ring
  have hbound : -(1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2 ≤
      ∑ a : Idx3 q, v a * (PT q - E3 q).mulVec v a := by
    have hR : 0 ≤ (1 / Real.sqrt (q : ℝ)) * ∑ a : Idx3 q, v a ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    nlinarith [sq_nonneg (∑ a : Idx3 q, v a * (PT q - E3 q).mulVec v a)]
  have hsplit : ∑ a : Idx3 q, v a * ((PT q).mulVec v a) =
      (∑ a : Idx3 q, v a * ((PT q - E3 q).mulVec v a)) +
      (∑ a : Idx3 q, v a * ((E3 q).mulVec v a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.sub_mulVec, Pi.sub_apply]; ring
  linarith

/-! ### Centered mixing and almost-commutation of `E_I, E_U` -/

lemma norm_U_sq_entry (q : ℕ) [Fact q.Prime] (r s : Bool) (a b : Idx3 q) :
    ‖U q (r, a) (s, b)‖ ^ 2 =
      if r then (1 / 2 : ℝ) * PS q a b else (1 / 2 : ℝ) * PT q a b := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [U_apply]
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_neg, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, hsqrt2_sq, norm_sq_T_eq_PT]
      ring
    · simp only [↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, hsqrt2_sq, norm_sq_T_eq_PT]
      ring
  · simp only [↓reduceIte]
    cases s <;>
    · simp only [↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, hsqrt2_sq, norm_sq_S_eq_PS]
      ring

/-- Centered mixing bound `‖(|U|² - J_N) v‖₂² ≤ (1/q) ‖v‖₂²` for all `v : DualSparseIdx q → ℝ`. -/
theorem centered_mixing_U (q : ℕ) [Fact q.Prime] (v : DualSparseIdx q → ℝ) :
    ∑ i : DualSparseIdx q,
      (∑ j : DualSparseIdx q,
        (‖U q i j‖ ^ 2 - 1 / (Fintype.card (DualSparseIdx q) : ℝ)) * v j) ^ 2 ≤
      (1 / (q : ℝ)) * ∑ j : DualSparseIdx q, v j ^ 2 := by
  have hcard : (Fintype.card (DualSparseIdx q) : ℝ) = 2 * (q : ℝ) ^ 9 := by
    rw [card_dualSparseIdx]; push_cast; ring
  let p : Idx3 q → ℝ := fun b => v (true, b) + v (false, b)
  have htrue : ∀ a : Idx3 q,
      ∑ j : DualSparseIdx q,
        (‖U q (true, a) j‖ ^ 2 - 1 / (Fintype.card (DualSparseIdx q) : ℝ)) * v j =
      (1 / 2 : ℝ) * ((PS q - E3 q).mulVec p a) := by
    intro a
    rw [sum_dualSparseIdx]
    simp only [norm_U_sq_entry, ↓reduceIte, hcard, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      E3_entry, Finset.mul_sum, p]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hfalse : ∀ a : Idx3 q,
      ∑ j : DualSparseIdx q,
        (‖U q (false, a) j‖ ^ 2 - 1 / (Fintype.card (DualSparseIdx q) : ℝ)) * v j =
      (1 / 2 : ℝ) * ((PT q - E3 q).mulVec p a) := by
    intro a
    rw [sum_dualSparseIdx]
    simp only [norm_U_sq_entry, Bool.false_eq_true, ↓reduceIte, hcard, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, E3_entry, Finset.mul_sum, p]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [sum_dualSparseIdx]
  simp_rw [htrue, hfalse, mul_pow, ← Finset.mul_sum]
  have hPS := quad_PS_centered_sq_le q p
  have hPT := quad_PT_centered_sq_le q p
  have hp_le : ∑ b : Idx3 q, p b ^ 2 ≤ 2 * ∑ j : DualSparseIdx q, v j ^ 2 := by
    rw [sum_dualSparseIdx, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    dsimp [p]; nlinarith [sq_nonneg (v (true, b) - v (false, b))]
  have hq_nn : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  nlinarith

private lemma centered_U_centered_one_norm_sq_le (q : ℕ) [Fact q.Prime]
    (z : EuclideanSpace ℂ (DualSparseIdx q × DualSparseIdx q)) :
    ‖centered (U q) (centered (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) z)‖ ^ 2 ≤
      (1 / (q : ℝ)) * ‖centered (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) z‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  set w := centered (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) z
  have hQw : centered (U q) w = pinchOp (U q) w := by
    change pinchOp (U q) w - depol (DualSparseIdx q) w = pinchOp (U q) w
    rw [depol_centered (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) (by simp), sub_zero]
  rw [hQw, norm_sq_pinchOp (U q) (U_unitary q) w]
  have hPw : pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) w = w :=
    pinchOp_centered 1 (by simp) z
  have hsum0 : ∑ i : DualSparseIdx q,
      ⟪atom (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) i, w⟫_ℂ = 0 :=
    sum_inner_atom_centered 1 (by simp) z
  let c : DualSparseIdx q → ℂ := fun i =>
    ⟪atom (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) i, w⟫_ℂ
  have hw_norm : ‖w‖ ^ 2 = ∑ i : DualSparseIdx q, ‖c i‖ ^ 2 := by
    conv_lhs => rw [← hPw]
    exact norm_sq_pinchOp 1 (by simp) w
  have hinner_j : ∀ s : Bool, ∀ b : Idx3 q,
      ⟪atom (U q) (s, b), w⟫_ℂ =
        (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PS q a b - E3 q a b) : ℝ) : ℂ) * c (true, a)) +
        (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PT q a b - E3 q a b) : ℝ) : ℂ) * c (false, a)) := by
    intro s b
    conv_lhs => rw [← hPw, pinchOp_apply]
    rw [inner_sum]
    have hterm : ∀ i : DualSparseIdx q,
        ⟪atom (U q) (s, b), c i • atom (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) i⟫_ℂ =
        ((‖U q i (s, b)‖ ^ 2 : ℝ) : ℂ) * c i := by
      intro i
      rw [inner_smul_right, inner_atom_atom]
      have hEntry : ((U q)ᴴ * (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)) (s, b) i =
          star (U q i (s, b)) := by
        simp [Matrix.conjTranspose_apply]
      rw [hEntry, norm_star, mul_comm]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    have hshift : ∑ i : DualSparseIdx q, ((‖U q i (s, b)‖ ^ 2 : ℝ) : ℂ) * c i =
        ∑ i : DualSparseIdx q, (((‖U q i (s, b)‖ ^ 2 - (1 / 2 : ℝ) * E3 q i.2 b) : ℝ) : ℂ) * c i := by
      have hconst : ∑ i : DualSparseIdx q, (((1 / 2 : ℝ) * E3 q i.2 b : ℝ) : ℂ) * c i = 0 := by
        have hEconst : ∀ i : DualSparseIdx q, E3 q i.2 b = 1 / (q : ℝ) ^ 9 := fun i => E3_entry q i.2 b
        simp_rw [hEconst, ← Finset.mul_sum]
        have hsum_c : ∑ i : DualSparseIdx q, c i = 0 := hsum0
        rw [hsum_c, mul_zero]
      rw [← sub_zero (∑ i : DualSparseIdx q, ((‖U q i (s, b)‖ ^ 2 : ℝ) : ℂ) * c i), ← hconst,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [hshift, sum_dualSparseIdx]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_U_sq_entry]; simp only [↓reduceIte]; push_cast; ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_U_sq_entry]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  rw [sum_dualSparseIdx]
  simp_rw [hinner_j]
  let vTRe : Idx3 q → ℝ := fun a => (c (true, a)).re
  let vTIm : Idx3 q → ℝ := fun a => (c (true, a)).im
  let vFRe : Idx3 q → ℝ := fun a => (c (false, a)).re
  let vFIm : Idx3 q → ℝ := fun a => (c (false, a)).im
  have hnorm_b : ∀ b : Idx3 q,
      ‖(∑ a : Idx3 q, (((1 / 2 : ℝ) * (PS q a b - E3 q a b) : ℝ) : ℂ) * c (true, a)) +
       (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PT q a b - E3 q a b) : ℝ) : ℂ) * c (false, a))‖ ^ 2 ≤
      (1 / 2 : ℝ) * (((PS q - E3 q).mulVec vTRe b) ^ 2 + ((PS q - E3 q).mulVec vTIm b) ^ 2 +
        ((PT q - E3 q).mulVec vFRe b) ^ 2 + ((PT q - E3 q).mulVec vFIm b) ^ 2) := by
    intro b
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre1 : (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PS q a b - E3 q a b) : ℝ) : ℂ) * c (true, a)).re =
        (1 / 2 : ℝ) * ((PS q - E3 q).mulVec vTRe b) := by
      rw [Complex.re_sum]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsym : PS q a b = PS q b a := congrFun (congrFun (PS_transpose q) b) a
      have hEsym : E3 q a b = E3 q b a := by simp [E3_entry]
      rw [hsym, hEsym]; dsimp [vTRe]; ring
    have him1 : (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PS q a b - E3 q a b) : ℝ) : ℂ) * c (true, a)).im =
        (1 / 2 : ℝ) * ((PS q - E3 q).mulVec vTIm b) := by
      rw [Complex.im_sum]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsym : PS q a b = PS q b a := congrFun (congrFun (PS_transpose q) b) a
      have hEsym : E3 q a b = E3 q b a := by simp [E3_entry]
      rw [hsym, hEsym]; dsimp [vTIm]; ring
    have hre2 : (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PT q a b - E3 q a b) : ℝ) : ℂ) * c (false, a)).re =
        (1 / 2 : ℝ) * ((PT q - E3 q).mulVec vFRe b) := by
      rw [Complex.re_sum]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsym : PT q a b = PT q b a := congrFun (congrFun (PT_transpose q) b) a
      have hEsym : E3 q a b = E3 q b a := by simp [E3_entry]
      rw [hsym, hEsym]; dsimp [vFRe]; ring
    have him2 : (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PT q a b - E3 q a b) : ℝ) : ℂ) * c (false, a)).im =
        (1 / 2 : ℝ) * ((PT q - E3 q).mulVec vFIm b) := by
      rw [Complex.im_sum]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsym : PT q a b = PT q b a := congrFun (congrFun (PT_transpose q) b) a
      have hEsym : E3 q a b = E3 q b a := by simp [E3_entry]
      rw [hsym, hEsym]; dsimp [vFIm]; ring
    rw [Complex.add_re, Complex.add_im, hre1, him1, hre2, him2]
    nlinarith [sq_nonneg ((PS q - E3 q).mulVec vTRe b - (PT q - E3 q).mulVec vFRe b),
               sq_nonneg ((PS q - E3 q).mulVec vTIm b - (PT q - E3 q).mulVec vFIm b)]
  have hsum_le : ∑ b : Idx3 q,
      ‖(∑ a : Idx3 q, (((1 / 2 : ℝ) * (PS q a b - E3 q a b) : ℝ) : ℂ) * c (true, a)) +
       (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PT q a b - E3 q a b) : ℝ) : ℂ) * c (false, a))‖ ^ 2 ≤
      (1 / 2 : ℝ) * ((1 / (q : ℝ)) * ‖w‖ ^ 2) := by
    calc ∑ b : Idx3 q,
          ‖(∑ a : Idx3 q, (((1 / 2 : ℝ) * (PS q a b - E3 q a b) : ℝ) : ℂ) * c (true, a)) +
           (∑ a : Idx3 q, (((1 / 2 : ℝ) * (PT q a b - E3 q a b) : ℝ) : ℂ) * c (false, a))‖ ^ 2
        ≤ ∑ b : Idx3 q,
            (1 / 2 : ℝ) * (((PS q - E3 q).mulVec vTRe b) ^ 2 + ((PS q - E3 q).mulVec vTIm b) ^ 2 +
              ((PT q - E3 q).mulVec vFRe b) ^ 2 + ((PT q - E3 q).mulVec vFIm b) ^ 2) :=
          Finset.sum_le_sum fun b _ => hnorm_b b
      _ = (1 / 2 : ℝ) * ((∑ b : Idx3 q, ((PS q - E3 q).mulVec vTRe b) ^ 2) +
          (∑ b : Idx3 q, ((PS q - E3 q).mulVec vTIm b) ^ 2) +
          (∑ b : Idx3 q, ((PT q - E3 q).mulVec vFRe b) ^ 2) +
          (∑ b : Idx3 q, ((PT q - E3 q).mulVec vFIm b) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (1 / 2 : ℝ) * ((1 / (q : ℝ)) * (∑ a : Idx3 q, vTRe a ^ 2) +
          (1 / (q : ℝ)) * (∑ a : Idx3 q, vTIm a ^ 2) +
          (1 / (q : ℝ)) * (∑ a : Idx3 q, vFRe a ^ 2) +
          (1 / (q : ℝ)) * (∑ a : Idx3 q, vFIm a ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          linarith [quad_PS_centered_sq_le q vTRe, quad_PS_centered_sq_le q vTIm,
            quad_PT_centered_sq_le q vFRe, quad_PT_centered_sq_le q vFIm]
      _ = (1 / 2 : ℝ) * ((1 / (q : ℝ)) * ‖w‖ ^ 2) := by
          rw [hw_norm, sum_dualSparseIdx]
          have hT : (∑ a : Idx3 q, vTRe a ^ 2) + (∑ a : Idx3 q, vTIm a ^ 2) =
              ∑ a : Idx3 q, ‖c (true, a)‖ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [vTRe, vTIm]; ring
          have hF : (∑ a : Idx3 q, vFRe a ^ 2) + (∑ a : Idx3 q, vFIm a ^ 2) =
              ∑ a : Idx3 q, ‖c (false, a)‖ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [vFRe, vFIm]; ring
          rw [← hT, ← hF]; ring
  have h2 := add_le_add hsum_le hsum_le
  linarith

theorem commutator_E_I_E_U_le (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
      pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ ≤
    1 / Real.sqrt (q : ℝ) := by
  have hle := commutator_norm_le_of_cross_bound 1 (U q) (by simp) (U_unitary q) (by positivity)
    (centered_U_centered_one_norm_sq_le q)
  rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at hle

theorem commutator_E_I_E_U_pos (q : ℕ) [Fact q.Prime] :
    0 < ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
      pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt
  by_contra hle
  push Not at hle
  have hnorm0 : ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
      pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  have hcomm0 : centered (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * centered (U q) =
      centered (U q) * centered (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) := by
    rw [pinchOp_comm_eq_centered_comm 1 (U q) (by simp) (U_unitary q)] at hnorm0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  set P := centered (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)
  set Q := centered (U q)
  let a0 : Idx3 q := ((0, 0, 0), ((0, 0, 0), (0, 0, 0)))
  set z0 := atom (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) (true, a0)
  set w := P z0
  set u := Q w
  have hPu : P u = u := by
    dsimp [u, w]
    have h1 : (P * Q) (P z0) = (Q * P) (P z0) := by rw [hcomm0]
    simp only [ContinuousLinearMap.mul_apply] at h1
    rw [h1, centered_idem 1 (by simp)]
  have hQu : Q u = u := centered_idem (U q) (U_unitary q) w
  have hu_le : ‖Q (P u)‖ ^ 2 ≤ (1 / (q : ℝ)) * ‖P u‖ ^ 2 :=
    centered_U_centered_one_norm_sq_le q u
  rw [hPu, hQu] at hu_le
  have h1_lt : 1 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; exact hq_gt1
  have hu0 : u = 0 := by
    have hnsq : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
  have hval : ⟪atom (U q) (true, a0), u⟫_ℂ =
      (((1 / 2 : ℝ) * (1 / (q : ℝ) ^ 6 - 1 / (q : ℝ) ^ 9) : ℝ) : ℂ) := by
    have hQw : u = pinchOp (U q) w := by
      change pinchOp (U q) w - depol (DualSparseIdx q) w = pinchOp (U q) w
      rw [depol_centered (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) (by simp), sub_zero]
    rw [hQw, inner_atom_pinchOp (U q) (U_unitary q)]
    have hw_eq : w = z0 - depol (DualSparseIdx q) z0 := by
      change pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) z0 - depol (DualSparseIdx q) z0 =
        z0 - depol (DualSparseIdx q) z0
      rw [pinchOp_apply_atom_self (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) (by simp)]
    rw [hw_eq, inner_sub_right, depol_apply, inner_smul_right,
      inner_atom_idVec (U q) (U_unitary q),
      ← inner_conj_symm (idVec (DualSparseIdx q)) z0,
      inner_atom_idVec 1 (by simp)]
    have h1 : ⟪atom (U q) (true, a0), z0⟫_ℂ = ((‖U q (true, a0) (true, a0)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_atom_atom]
      have hEntry : ((U q)ᴴ * (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)) (true, a0) (true, a0) =
          star (U q (true, a0) (true, a0)) := by
        simp [Matrix.mul_one, Matrix.conjTranspose_apply]
      rw [hEntry, norm_star]
    rw [h1, norm_U_sq_entry]
    simp only [↓reduceIte, PS, kronR3, MA, kronR, P0, a0, add_zero, mul_zero]
    have hcard : (Fintype.card (DualSparseIdx q) : ℝ) = 2 * (q : ℝ) ^ 9 := by
      rw [card_dualSparseIdx]; push_cast; ring
    have hcard_pos : (0 : ℝ) < (Fintype.card (DualSparseIdx q) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsq : (Real.sqrt (Fintype.card (DualSparseIdx q) : ℝ) : ℂ) *
        (Real.sqrt (Fintype.card (DualSparseIdx q) : ℝ) : ℂ) =
        ((2 * (q : ℝ) ^ 9 : ℝ) : ℂ) := by
      rw [← hcard]; exact_mod_cast Real.mul_self_sqrt hcard_pos.le
    simp only [Complex.star_def, Complex.conj_ofReal, map_div₀, map_one]
    have hprod : (1 / (Real.sqrt (Fintype.card (DualSparseIdx q) : ℝ) : ℂ)) *
        (1 / (Real.sqrt (Fintype.card (DualSparseIdx q) : ℝ) : ℂ)) =
        ((1 / (2 * (q : ℝ) ^ 9) : ℝ) : ℂ) := by
      rw [div_mul_div_comm, one_mul, hsq]; push_cast; ring
    rw [hprod]
    push_cast; ring
  rw [hu0, inner_zero_right] at hval
  have hreal := congrArg Complex.re hval
  simp only [Complex.zero_re, Complex.ofReal_re] at hreal
  have hq6_lt : (q : ℝ) ^ 6 < (q : ℝ) ^ 9 := by
    have hq3 : (1 : ℝ) < (q : ℝ) ^ 3 := by nlinarith [sq_nonneg (q : ℝ)]
    have hq6 : (0 : ℝ) < (q : ℝ) ^ 6 := by positivity
    nlinarith
  have hpos : 0 < (1 / 2 : ℝ) * (1 / (q : ℝ) ^ 6 - 1 / (q : ℝ) ^ 9) := by
    have : 1 / (q : ℝ) ^ 9 < 1 / (q : ℝ) ^ 6 :=
      one_div_lt_one_div_of_lt (by positivity) hq6_lt
    linarith
  linarith

/-! ### Common-basis rigidity lower bound `d(U; D, D)² > 3/4 + 1/10000` -/

lemma norm_U_le (q : ℕ) [Fact q.Prime] (i j : DualSparseIdx q) :
    ‖U q i j‖ ≤ 1 / (Real.sqrt 2 * (q : ℝ) ^ 3) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  have hq34 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := by nlinarith [pow_nonneg hq_pos.le 3]
  rcases i with ⟨r, a⟩; rcases j with ⟨s, b⟩
  rw [U_apply]
  cases r
  · cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_neg, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc ‖T q a b‖ / Real.sqrt 2
          ≤ (1 / (q : ℝ) ^ 4) / Real.sqrt 2 :=
            div_le_div_of_nonneg_right (norm_T_le q a b) (Real.sqrt_nonneg 2)
        _ = 1 / (Real.sqrt 2 * (q : ℝ) ^ 4) := by ring
        _ ≤ 1 / (Real.sqrt 2 * (q : ℝ) ^ 3) := by
            rw [one_div_le_one_div (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_left hq34 (Real.sqrt_nonneg 2)
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc ‖T q a b‖ / Real.sqrt 2
          ≤ (1 / (q : ℝ) ^ 4) / Real.sqrt 2 :=
            div_le_div_of_nonneg_right (norm_T_le q a b) (Real.sqrt_nonneg 2)
        _ = 1 / (Real.sqrt 2 * (q : ℝ) ^ 4) := by ring
        _ ≤ 1 / (Real.sqrt 2 * (q : ℝ) ^ 3) := by
            rw [one_div_le_one_div (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_left hq34 (Real.sqrt_nonneg 2)
  · cases s <;>
    · simp only [↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc ‖S q a b‖ / Real.sqrt 2
          ≤ (1 / (q : ℝ) ^ 3) / Real.sqrt 2 :=
            div_le_div_of_nonneg_right (norm_S_le q a b) (Real.sqrt_nonneg 2)
        _ = 1 / (Real.sqrt 2 * (q : ℝ) ^ 3) := by ring

lemma sum_norm_col_U (q : ℕ) [Fact q.Prime] (j : DualSparseIdx q) :
    ∑ i : DualSparseIdx q, ‖U q i j‖ = ((q : ℝ) ^ 3 + (q : ℝ) ^ 4) / Real.sqrt 2 := by
  rcases j with ⟨s, b⟩
  rw [sum_dualSparseIdx]
  have hT : ∑ a : Idx3 q, ‖U q (true, a) (s, b)‖ = (q : ℝ) ^ 3 / Real.sqrt 2 := by
    cases s <;>
      simp only [U_apply, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), ← Finset.sum_div, sum_norm_col_S]
  have hF : ∑ a : Idx3 q, ‖U q (false, a) (s, b)‖ = (q : ℝ) ^ 4 / Real.sqrt 2 := by
    cases s <;>
      simp only [U_apply, Bool.false_eq_true, ↓reduceIte, norm_neg, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), ← Finset.sum_div, sum_norm_col_T]
  rw [hT, hF]; ring

theorem common_basis_gap_dualSparse (q : ℕ) [Fact q.Prime] (hq : 10 ^ 8 ≤ q)
    (D : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) (hD : Dᴴ * D = 1) :
    3 / 4 + (1 / 10000 : ℝ) < repairDist (U q) D D ^ 2 := by
  have hq_real : (10 ^ 8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcard : (Fintype.card (DualSparseIdx q) : ℝ) = 2 * (q : ℝ) ^ 9 := by
    rw [card_dualSparseIdx]; push_cast; ring
  unfold repairDist
  apply common_basis_gap_of_modulus_asymmetry (U q) (U_unitary q)
    (t := 1 / 10000) (by norm_num) (by norm_num)
  · intro i j
    calc ‖U q i j‖ ≤ 1 / (Real.sqrt 2 * (q : ℝ) ^ 3) := norm_U_le q i j
      _ ≤ (1 / 10000 : ℝ) ^ 2 := by
          have h1 : (10 ^ 8 : ℝ) ≤ Real.sqrt 2 * (q : ℝ) ^ 3 := by
            have : (10 ^ 8 : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg (q : ℝ)]
            nlinarith
          have h2 : (1 / 10000 : ℝ) ^ 2 = 1 / (10 ^ 8 : ℝ) := by norm_num
          rw [h2]
          exact one_div_le_one_div_of_le (by norm_num) h1
  · intro α β
    have hrow_defect : ∀ i : DualSparseIdx q, (α i).1 = false →
        1 - 1 / (q : ℝ) ≤
          ∑ j : DualSparseIdx q, (‖U q (α i) (β j)‖ - ‖U q (α j) (β i)‖) ^ 2 := by
      intro i hfalse
      have hrow_le : ∀ j : DualSparseIdx q, ‖U q (α i) (β j)‖ ≤ 1 / (Real.sqrt 2 * (q : ℝ) ^ 4) := by
        intro j
        rcases hαi : α i with ⟨r, a⟩
        rw [hαi] at hfalse; dsimp at hfalse; subst hfalse
        rcases β j with ⟨s, b⟩
        rw [U_apply]
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, norm_neg, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          calc ‖T q a b‖ / Real.sqrt 2
              ≤ (1 / (q : ℝ) ^ 4) / Real.sqrt 2 :=
                div_le_div_of_nonneg_right (norm_T_le q a b) (Real.sqrt_nonneg 2)
            _ = 1 / (Real.sqrt 2 * (q : ℝ) ^ 4) := by ring
        · simp only [Bool.false_eq_true, ↓reduceIte, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          calc ‖T q a b‖ / Real.sqrt 2
              ≤ (1 / (q : ℝ) ^ 4) / Real.sqrt 2 :=
                div_le_div_of_nonneg_right (norm_T_le q a b) (Real.sqrt_nonneg 2)
            _ = 1 / (Real.sqrt 2 * (q : ℝ) ^ 4) := by ring
      have hsq_row : ∑ j : DualSparseIdx q, ‖U q (α i) (β j)‖ ^ 2 = 1 := by
        rw [Equiv.sum_comp β (fun k => ‖U q (α i) k‖ ^ 2)]
        have hU' : U q * (U q)ᴴ = 1 := by
          calc U q * (U q)ᴴ = W q * (H q * (H q)ᴴ) * (W q)ᴴ := by
                simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [H_conjTranspose, H_mul_H, Matrix.mul_one, W_conjTranspose, W_mul_W]
        apply Complex.ofReal_injective
        rw [Complex.ofReal_sum, Complex.ofReal_one]
        have h1 : ∀ k : DualSparseIdx q, ((‖U q (α i) k‖ ^ 2 : ℝ) : ℂ) =
            U q (α i) k * star (U q (α i) k) := fun k => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h1]
        have hrow := congrFun (congrFun hU' (α i)) (α i)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hrow
      have hsq_col : ∑ j : DualSparseIdx q, ‖U q (α j) (β i)‖ ^ 2 = 1 := by
        rw [Equiv.sum_comp α (fun k => ‖U q k (β i)‖ ^ 2)]
        apply Complex.ofReal_injective
        rw [Complex.ofReal_sum, Complex.ofReal_one]
        have h1 : ∀ k : DualSparseIdx q, ((‖U q k (β i)‖ ^ 2 : ℝ) : ℂ) =
            star (U q k (β i)) * U q k (β i) := fun k => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h1]
        have hcol := congrFun (congrFun (U_unitary q) (β i)) (β i)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hcol
      have hcross : ∑ j : DualSparseIdx q, ‖U q (α i) (β j)‖ * ‖U q (α j) (β i)‖ ≤
          (1 + 1 / (q : ℝ)) / 2 := by
        calc ∑ j : DualSparseIdx q, ‖U q (α i) (β j)‖ * ‖U q (α j) (β i)‖
            ≤ ∑ j : DualSparseIdx q, (1 / (Real.sqrt 2 * (q : ℝ) ^ 4)) * ‖U q (α j) (β i)‖ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrow_le j) (norm_nonneg _)
          _ = (1 / (Real.sqrt 2 * (q : ℝ) ^ 4)) * ∑ j : DualSparseIdx q, ‖U q (α j) (β i)‖ :=
              (Finset.mul_sum ..).symm
          _ = (1 / (Real.sqrt 2 * (q : ℝ) ^ 4)) * (((q : ℝ) ^ 3 + (q : ℝ) ^ 4) / Real.sqrt 2) := by
              rw [Equiv.sum_comp α (fun k => ‖U q k (β i)‖), sum_norm_col_U]
          _ = ((q : ℝ) ^ 3 + (q : ℝ) ^ 4) / (Real.sqrt 2 ^ 2 * (q : ℝ) ^ 4) := by ring
          _ = (1 + 1 / (q : ℝ)) / 2 := by rw [hsqrt2_sq]; field_simp [hq_ne]; ring
      have hexp : ∑ j : DualSparseIdx q, (‖U q (α i) (β j)‖ - ‖U q (α j) (β i)‖) ^ 2 =
          (∑ j : DualSparseIdx q, ‖U q (α i) (β j)‖ ^ 2) +
          (∑ j : DualSparseIdx q, ‖U q (α j) (β i)‖ ^ 2) -
          2 * (∑ j : DualSparseIdx q, ‖U q (α i) (β j)‖ * ‖U q (α j) (β i)‖) := by
        have hterm : ∀ j : DualSparseIdx q,
            (‖U q (α i) (β j)‖ - ‖U q (α j) (β i)‖) ^ 2 =
            ‖U q (α i) (β j)‖ ^ 2 + ‖U q (α j) (β i)‖ ^ 2 -
            2 * (‖U q (α i) (β j)‖ * ‖U q (α j) (β i)‖) := fun j => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hsq_row, hsq_col]
      linarith
    have hsum_ge : (q : ℝ) ^ 9 * (1 - 1 / (q : ℝ)) ≤
        ∑ i : DualSparseIdx q, ∑ j : DualSparseIdx q, (‖U q (α i) (β j)‖ - ‖U q (α j) (β i)‖) ^ 2 := by
      calc (q : ℝ) ^ 9 * (1 - 1 / (q : ℝ))
          = ∑ _a : Idx3 q, (1 - 1 / (q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, card_idx3, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ a : Idx3 q,
              ∑ j : DualSparseIdx q,
                (‖U q (α (α.symm (false, a))) (β j)‖ - ‖U q (α j) (β (α.symm (false, a)))‖) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            exact hrow_defect (α.symm (false, a)) (by simp)
        _ ≤ ∑ k : DualSparseIdx q,
              ∑ j : DualSparseIdx q,
                (‖U q (α (α.symm k)) (β j)‖ - ‖U q (α j) (β (α.symm k))‖) ^ 2 := by
            rw [sum_dualSparseIdx]
            have hT_nn : 0 ≤ ∑ a : Idx3 q, ∑ j : DualSparseIdx q,
                (‖U q (α (α.symm (true, a))) (β j)‖ - ‖U q (α j) (β (α.symm (true, a)))‖) ^ 2 :=
              Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _
            linarith
        _ = ∑ i : DualSparseIdx q,
              ∑ j : DualSparseIdx q, (‖U q (α i) (β j)‖ - ‖U q (α j) (β i)‖) ^ 2 := by
            exact Equiv.sum_comp α.symm
              (fun i => ∑ j : DualSparseIdx q, (‖U q (α i) (β j)‖ - ‖U q (α j) (β i)‖) ^ 2)
    have hlt : 1000 * (Fintype.card (DualSparseIdx q) : ℝ) * (1 / 10000 : ℝ) <
        (q : ℝ) ^ 9 * (1 - 1 / (q : ℝ)) := by
      rw [hcard]
      have h1q : 1 / (q : ℝ) ≤ 1 / 2 := by
        rw [one_div_le_one_div hq_pos (by norm_num)]; linarith
      have hq9_pos : (0 : ℝ) < (q : ℝ) ^ 9 := by positivity
      nlinarith
    linarith
  · exact hD

/-! ### Two-channel repair upper bound `d(U; B, C)² ≤ 1 - (1 - 1/√q)² / 4` -/

private lemma norm_sq_B_entry (q : ℕ) [Fact q.Prime] (i j : DualSparseIdx q) :
    ‖B q i j‖ ^ 2 = (1 / 2 : ℝ) * ((if i = j then 1 else 0) + ‖W q i j‖ ^ 2) := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [B, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    mul_pow, div_pow, one_pow, hsqrt2_sq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have him : (W q i i).im = 0 := by
      rcases i with ⟨r, a⟩
      cases r
      · simp [W, T_diag_im]
      · simp [W, S_diag_im]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [him]
  · simp only [hij, ↓reduceIte, zero_add, norm_mul, Complex.norm_I, one_mul]

theorem pinchOp_I_sub_B_sq_le (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) - pinchOp (B q)‖ ^ 2 ≤
      1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hq_pos.le]; linarith
  have hinv_le1 : 1 / Real.sqrt (q : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr hq_pos)]; exact hsqrt_ge1
  let c : ℝ := (1 - 1 / Real.sqrt (q : ℝ)) / 2
  have hc_sq : 1 - c ^ 2 = 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by dsimp [c]; ring
  rw [← hc_sq]
  apply pinchOp_sub_norm_sq_le_of_quad_ge 1 (B q) (by simp) (B_unitary q)
    (by dsimp [c]; linarith) (by dsimp [c]; have : 0 ≤ 1 / Real.sqrt (q : ℝ) := (by positivity); linarith)
  · intro i j
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, norm_sq_B_entry]
    have hW : W q j i = star (W q i j) := by
      have h := congrFun (congrFun (W_conjTranspose q) j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hW, norm_star]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro v
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, norm_sq_B_entry]
    let vT : Idx3 q → ℝ := fun a => v (true, a)
    let vF : Idx3 q → ℝ := fun a => v (false, a)
    have hsum_v : ∑ i : DualSparseIdx q, v i ^ 2 =
        (∑ a : Idx3 q, vT a ^ 2) + (∑ a : Idx3 q, vF a ^ 2) := sum_dualSparseIdx _
    have hRHS : ∑ i : DualSparseIdx q,
          v i * (∑ j : DualSparseIdx q, (1 / 2 : ℝ) * ((if i = j then 1 else 0) + ‖W q i j‖ ^ 2) * v j) =
        (1 / 2 : ℝ) * (∑ a : Idx3 q, vT a ^ 2) +
        (1 / 2 : ℝ) * (∑ a : Idx3 q, vT a * ((PS q).mulVec vT a)) +
        (1 / 2 : ℝ) * (∑ a : Idx3 q, vF a ^ 2) +
        (1 / 2 : ℝ) * (∑ a : Idx3 q, vF a * ((PT q).mulVec vF a)) := by
      rw [sum_dualSparseIdx]
      have hT : ∑ a : Idx3 q,
          v (true, a) * (∑ j : DualSparseIdx q,
            (1 / 2 : ℝ) * ((if (true, a) = j then 1 else 0) + ‖W q (true, a) j‖ ^ 2) * v j) =
          (1 / 2 : ℝ) * (∑ a : Idx3 q, vT a ^ 2) +
          (1 / 2 : ℝ) * (∑ a : Idx3 q, vT a * ((PS q).mulVec vT a)) := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_dualSparseIdx]
        have hzero : ∑ b : Idx3 q,
            (1 / 2 : ℝ) * ((if (true, a) = (false, b) then 1 else 0) + ‖W q (true, a) (false, b)‖ ^ 2) *
              v (false, b) = 0 := by
          refine Finset.sum_eq_zero fun b _ => by simp [W]
        rw [hzero, add_zero]
        have hsplit : ∑ b : Idx3 q,
            (1 / 2 : ℝ) * ((if (true, a) = (true, b) then 1 else 0) + ‖W q (true, a) (true, b)‖ ^ 2) *
              v (true, b) =
            (1 / 2 : ℝ) * vT a + (1 / 2 : ℝ) * ((PS q).mulVec vT a) := by
          have hterm : ∀ b : Idx3 q,
              (1 / 2 : ℝ) * ((if (true, a) = (true, b) then 1 else 0) + ‖W q (true, a) (true, b)‖ ^ 2) *
                v (true, b) =
              (if a = b then (1 / 2 : ℝ) * vT b else 0) + (1 / 2 : ℝ) * (PS q a b * vT b) := by
            intro b
            simp only [Prod.mk.injEq, true_and, W, ↓reduceIte, norm_sq_S_eq_PS]
            split_ifs <;> dsimp [vT] <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : ∑ b : Idx3 q, (if a = b then (1 / 2 : ℝ) * vT b else 0) = (1 / 2 : ℝ) * vT a := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          rw [h1]; rfl
        rw [hsplit]; dsimp [vT]; ring
      have hF : ∑ a : Idx3 q,
          v (false, a) * (∑ j : DualSparseIdx q,
            (1 / 2 : ℝ) * ((if (false, a) = j then 1 else 0) + ‖W q (false, a) j‖ ^ 2) * v j) =
          (1 / 2 : ℝ) * (∑ a : Idx3 q, vF a ^ 2) +
          (1 / 2 : ℝ) * (∑ a : Idx3 q, vF a * ((PT q).mulVec vF a)) := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_dualSparseIdx]
        have hzero : ∑ b : Idx3 q,
            (1 / 2 : ℝ) * ((if (false, a) = (true, b) then 1 else 0) + ‖W q (false, a) (true, b)‖ ^ 2) *
              v (true, b) = 0 := by
          refine Finset.sum_eq_zero fun b _ => by simp [W]
        rw [hzero, zero_add]
        have hsplit : ∑ b : Idx3 q,
            (1 / 2 : ℝ) * ((if (false, a) = (false, b) then 1 else 0) + ‖W q (false, a) (false, b)‖ ^ 2) *
              v (false, b) =
            (1 / 2 : ℝ) * vF a + (1 / 2 : ℝ) * ((PT q).mulVec vF a) := by
          have hterm : ∀ b : Idx3 q,
              (1 / 2 : ℝ) * ((if (false, a) = (false, b) then 1 else 0) + ‖W q (false, a) (false, b)‖ ^ 2) *
                v (false, b) =
              (if a = b then (1 / 2 : ℝ) * vF b else 0) + (1 / 2 : ℝ) * (PT q a b * vF b) := by
            intro b
            simp only [Prod.mk.injEq, true_and, W, Bool.false_eq_true, ↓reduceIte, norm_sq_T_eq_PT]
            split_ifs <;> dsimp [vF] <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : ∑ b : Idx3 q, (if a = b then (1 / 2 : ℝ) * vF b else 0) = (1 / 2 : ℝ) * vF a := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          rw [h1]; rfl
        rw [hsplit]; dsimp [vF]; ring
      rw [hT, hF]; ring
    rw [hsum_v, hRHS]
    have hPS := quad_PS_ge q vT
    have hPT := quad_PT_ge q vF
    dsimp [c]
    nlinarith

private lemma U_conjTranspose_mul_C_entry (q : ℕ) [Fact q.Prime] (r s : Bool) (a b : Idx3 q) :
    ((U q)ᴴ * C q) (r, a) (s, b) =
      if r = s then
        (S q a b + T q a b + (if a = b then 2 * Complex.I else 0)) / (2 * (Real.sqrt 2 : ℂ))
      else
        (S q a b - T q a b) / (2 * (Real.sqrt 2 : ℂ)) := by
  have hUC : (U q)ᴴ * C q = H q * ((1 / (Real.sqrt 2 : ℂ)) • (W q + Complex.I • 1)) * H q := by
    calc (U q)ᴴ * C q
        = (H q)ᴴ * ((W q)ᴴ * B q) * H q := by
            simp [U, C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = H q * (W q * B q) * H q := by rw [H_conjTranspose, W_conjTranspose]
      _ = H q * ((1 / (Real.sqrt 2 : ℂ)) • (W q + Complex.I • 1)) * H q := by
            congr 2
            simp only [B, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, W_mul_W]
  rw [hUC]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := sqrt2_sq_complex
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [Matrix.mul_apply, sum_dualSparseIdx]
  simp only [Matrix.mul_apply, sum_dualSparseIdx,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  have hH_left : ∀ t : Bool,
      ∑ x : Idx3 q, H q (r, a) (t, x) *
        (1 / (Real.sqrt 2 : ℂ) * (W q (t, x) (t, b) + Complex.I * if (t, x) = (t, b) then 1 else 0)) =
      H q (r, a) (t, a) *
        (1 / (Real.sqrt 2 : ℂ) * (W q (t, a) (t, b) + Complex.I * if a = b then 1 else 0)) := by
    intro t
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [H, Ne.symm hxa]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  have hH_cross : ∀ t1 t2 : Bool, t1 ≠ t2 →
      ∑ x : Idx3 q, H q (r, a) (t1, x) *
        (1 / (Real.sqrt 2 : ℂ) * (W q (t1, x) (t2, b) + Complex.I * if (t1, x) = (t2, b) then 1 else 0)) = 0 := by
    intro t1 t2 hne12
    refine Finset.sum_eq_zero fun x _ => ?_
    cases t1 <;> cases t2 <;> simp [W] at hne12 ⊢
  have houter : ∀ t : Bool,
      ∑ x : Idx3 q,
        ((∑ a_1 : Idx3 q,
            H q (r, a) (true, a_1) *
              (1 / (Real.sqrt 2 : ℂ) * (W q (true, a_1) (t, x) + Complex.I * if (true, a_1) = (t, x) then 1 else 0))) +
         (∑ a_1 : Idx3 q,
            H q (r, a) (false, a_1) *
              (1 / (Real.sqrt 2 : ℂ) * (W q (false, a_1) (t, x) + Complex.I * if (false, a_1) = (t, x) then 1 else 0)))) *
          H q (t, x) (s, b) =
        ((∑ a_1 : Idx3 q,
            H q (r, a) (true, a_1) *
              (1 / (Real.sqrt 2 : ℂ) * (W q (true, a_1) (t, b) + Complex.I * if (true, a_1) = (t, b) then 1 else 0))) +
         (∑ a_1 : Idx3 q,
            H q (r, a) (false, a_1) *
              (1 / (Real.sqrt 2 : ℂ) * (W q (false, a_1) (t, b) + Complex.I * if (false, a_1) = (t, b) then 1 else 0)))) *
          H q (t, b) (s, b) := by
    intro t
    rw [Finset.sum_eq_single b]
    · intro x _ hxb; simp [H, hxb]
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  rw [houter true, houter false,
    hH_left true, hH_left false, hH_cross false true (by decide), hH_cross true false (by decide)]
  simp only [add_zero, zero_add, W, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, H,
    Prod.mk.injEq, true_and, and_true, false_and, and_false]
  have h2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq, h2]
  cases r <;> cases s <;>
    (simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, true_and, and_true, false_and, and_false]
     by_cases hab : a = b
     · simp only [hab, ↓reduceIte]; field_simp [hne]; rw [h2']; ring
     · simp only [hab, ↓reduceIte, mul_zero, add_zero]; field_simp [hne]; rw [h2']; ring)

private lemma norm_sq_UC_sum_and_diff (q : ℕ) [Fact q.Prime] (a b : Idx3 q) :
    ‖((U q)ᴴ * C q) (true, a) (true, b)‖ ^ 2 + ‖((U q)ᴴ * C q) (true, a) (false, b)‖ ^ 2 =
      (1 / 2 : ℝ) * (if a = b then 1 else 0) + (1 / 4 : ℝ) * (PS q a b + PT q a b) ∧
    ‖((U q)ᴴ * C q) (true, a) (true, b)‖ ^ 2 - ‖((U q)ᴴ * C q) (true, a) (false, b)‖ ^ 2 =
      (1 / 2 : ℝ) * (if a = b then 1 else 0) + (1 / 2 : ℝ) * (S q a b * star (T q a b)).re := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [U_conjTranspose_mul_C_entry, U_conjTranspose_mul_C_entry]
  simp only [↓reduceIte, Bool.true_eq_false, norm_div, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, mul_pow, hsqrt2_sq]
  have hpar1 : ‖S q a b + T q a b‖ ^ 2 + ‖S q a b - T q a b‖ ^ 2 =
      2 * (‖S q a b‖ ^ 2 + ‖T q a b‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hpar2 : ‖S q a b + T q a b‖ ^ 2 - ‖S q a b - T q a b‖ ^ 2 =
      4 * (S q a b * star (T q a b)).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hdiag_norm : ‖S q a b + T q a b + (if a = b then 2 * Complex.I else 0)‖ ^ 2 =
      ‖S q a b + T q a b‖ ^ 2 + (if a = b then 4 else 0) := by
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have hSim := S_diag_im q a
      have hTim := T_diag_im q a
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, hSim, hTim]
      ring
    · simp [hab]
  rw [hdiag_norm, ← norm_sq_S_eq_PS, ← norm_sq_T_eq_PT]
  constructor
  · split_ifs <;> linarith
  · split_ifs <;> linarith

/-- Cross-term Schur test: `Re(S ⊙ conj T)` has absolute row and column sums `≤ 1 / q`. -/
lemma quad_ST_re_ge (q : ℕ) [Fact q.Prime] (m : Idx3 q → ℝ) :
    -(1 / (q : ℝ)) * ∑ a : Idx3 q, m a ^ 2 ≤
      ∑ a : Idx3 q, ∑ b : Idx3 q, m a * m b * (S q a b * star (T q a b)).re := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  let R : Idx3 q → Idx3 q → ℝ := fun a b => (S q a b * star (T q a b)).re
  have hnorm_ST : ∀ a b : Idx3 q,
      ‖S q a b * star (T q a b)‖ = P0 q a.1 b.1 * (‖A q a.2 b.2‖ * (1 / (q : ℝ) ^ 3)) := by
    intro a b
    rw [S, T, norm_mul, norm_star, norm_mul, norm_mul, norm_F]
    have hA0 : ‖A0 q a.1 b.1‖ * ‖A0 q a.1 b.1‖ = P0 q a.1 b.1 := by
      rw [← sq, norm_sq_A0_eq_P0]
    calc ‖A0 q a.1 b.1‖ * ‖A q a.2 b.2‖ * (‖A0 q a.1 b.1‖ * (1 / (q : ℝ) ^ 3))
        = (‖A0 q a.1 b.1‖ * ‖A0 q a.1 b.1‖) * (‖A q a.2 b.2‖ * (1 / (q : ℝ) ^ 3)) := by ring
      _ = P0 q a.1 b.1 * (‖A q a.2 b.2‖ * (1 / (q : ℝ) ^ 3)) := by rw [hA0]
  have hR_row : ∀ a : Idx3 q, ∑ b : Idx3 q, |R a b| ≤ 1 / (q : ℝ) := by
    intro a
    calc ∑ b : Idx3 q, |R a b|
        ≤ ∑ b : Idx3 q, ‖S q a b * star (T q a b)‖ :=
          Finset.sum_le_sum fun b _ => Complex.abs_re_le_norm _
      _ = ∑ b : Idx3 q, P0 q a.1 b.1 * (‖A q a.2 b.2‖ * (1 / (q : ℝ) ^ 3)) :=
          Finset.sum_congr rfl fun b _ => hnorm_ST a b
      _ = (∑ b1 : Idx q, P0 q a.1 b1) * ((∑ b2 : Idx2 q, ‖A q a.2 b2‖) * (1 / (q : ℝ) ^ 3)) := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 * ((q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 3)) := by rw [sum_P0_row, sum_norm_row_A]
      _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
  have hR_col : ∀ b : Idx3 q, ∑ a : Idx3 q, |R a b| ≤ 1 / (q : ℝ) := by
    intro b
    calc ∑ a : Idx3 q, |R a b|
        ≤ ∑ a : Idx3 q, ‖S q a b * star (T q a b)‖ :=
          Finset.sum_le_sum fun a _ => Complex.abs_re_le_norm _
      _ = ∑ a : Idx3 q, P0 q a.1 b.1 * (‖A q a.2 b.2‖ * (1 / (q : ℝ) ^ 3)) :=
          Finset.sum_congr rfl fun a _ => hnorm_ST a b
      _ = (∑ a1 : Idx q, P0 q a1 b.1) * ((∑ a2 : Idx2 q, ‖A q a2 b.2‖) * (1 / (q : ℝ) ^ 3)) := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 * ((q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 3)) := by rw [sum_P0_col, sum_norm_col_A]
      _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
  have h1 : ∀ a b : Idx3 q,
      -((m a ^ 2 + m b ^ 2) / 2 * |R a b|) ≤ m a * m b * R a b := by
    intro a b
    have habs : |m a * m b * R a b| ≤ (m a ^ 2 + m b ^ 2) / 2 * |R a b| := by
      rw [abs_mul, abs_mul]
      have ham : |m a| * |m b| ≤ (m a ^ 2 + m b ^ 2) / 2 := by
        nlinarith [sq_nonneg (|m a| - |m b|), sq_abs (m a), sq_abs (m b)]
      exact mul_le_mul_of_nonneg_right ham (abs_nonneg _)
    linarith [(abs_le.mp habs).1]
  have hsum1 : ∑ a : Idx3 q, ∑ b : Idx3 q, -((m a ^ 2 + m b ^ 2) / 2 * |R a b|) ≤
      ∑ a : Idx3 q, ∑ b : Idx3 q, m a * m b * R a b :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
  have hsplit_s : ∑ a : Idx3 q, ∑ b : Idx3 q, (m a ^ 2 + m b ^ 2) / 2 * |R a b| =
      (1 / 2 : ℝ) * (∑ a : Idx3 q, m a ^ 2 * ∑ b : Idx3 q, |R a b|) +
      (1 / 2 : ℝ) * (∑ b : Idx3 q, m b ^ 2 * ∑ a : Idx3 q, |R a b|) := by
    have hinner : ∀ a : Idx3 q,
        ∑ b : Idx3 q, (m a ^ 2 + m b ^ 2) / 2 * |R a b| =
        (1 / 2 : ℝ) * (m a ^ 2 * ∑ b : Idx3 q, |R a b|) +
        (1 / 2 : ℝ) * (∑ b : Idx3 q, m b ^ 2 * |R a b|) := by
      intro a
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    calc ∑ a : Idx3 q, ∑ b : Idx3 q, (m a ^ 2 + m b ^ 2) / 2 * |R a b|
        = ∑ a : Idx3 q, ((1 / 2 : ℝ) * (m a ^ 2 * ∑ b : Idx3 q, |R a b|) +
            (1 / 2 : ℝ) * (∑ b : Idx3 q, m b ^ 2 * |R a b|)) :=
          Finset.sum_congr rfl fun a _ => hinner a
      _ = (1 / 2 : ℝ) * (∑ a : Idx3 q, m a ^ 2 * ∑ b : Idx3 q, |R a b|) +
          (1 / 2 : ℝ) * (∑ a : Idx3 q, ∑ b : Idx3 q, m b ^ 2 * |R a b|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * (∑ a : Idx3 q, m a ^ 2 * ∑ b : Idx3 q, |R a b|) +
          (1 / 2 : ℝ) * (∑ b : Idx3 q, m b ^ 2 * ∑ a : Idx3 q, |R a b|) := by
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
  have hrow_s : ∑ a : Idx3 q, m a ^ 2 * ∑ b : Idx3 q, |R a b| ≤
      (1 / (q : ℝ)) * ∑ a : Idx3 q, m a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hR_row a) (sq_nonneg _)
  have hcol_s : ∑ b : Idx3 q, m b ^ 2 * ∑ a : Idx3 q, |R a b| ≤
      (1 / (q : ℝ)) * ∑ b : Idx3 q, m b ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hR_col b) (sq_nonneg _)
  have hneg : ∑ a : Idx3 q, ∑ b : Idx3 q, -((m a ^ 2 + m b ^ 2) / 2 * |R a b|) =
      -(∑ a : Idx3 q, ∑ b : Idx3 q, (m a ^ 2 + m b ^ 2) / 2 * |R a b|) := by
    simp only [Finset.sum_neg_distrib]
  rw [hneg, hsplit_s] at hsum1
  linarith

theorem pinchOp_U_sub_C_sq_le (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (U q) - pinchOp (C q)‖ ^ 2 ≤
      1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hq_pos.le]; linarith
  have hinv_le1 : 1 / Real.sqrt (q : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr hq_pos)]; exact hsqrt_ge1
  have hinvq_le : 1 / (q : ℝ) ≤ 1 / Real.sqrt (q : ℝ) := by
    rw [one_div_le_one_div hq_pos (Real.sqrt_pos.mpr hq_pos)]
    exact Real.sqrt_le_iff.mpr ⟨hq_pos.le, by nlinarith⟩
  let c : ℝ := (1 - 1 / Real.sqrt (q : ℝ)) / 2
  have hc_sq : 1 - c ^ 2 = 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by dsimp [c]; ring
  rw [← hc_sq]
  apply pinchOp_sub_norm_sq_le_of_quad_ge (U q) (C q) (U_unitary q) (C_unitary q)
    (by dsimp [c]; linarith) (by dsimp [c]; have : 0 ≤ 1 / Real.sqrt (q : ℝ) := (by positivity); linarith)
  · intro ⟨r, a⟩ ⟨s, b⟩
    have hS : S q b a = star (S q a b) := by
      have h := congrFun (congrFun (S_conjTranspose q) b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hT : T q b a = star (T q a b) := by
      have h := congrFun (congrFun (T_conjTranspose q) b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [U_conjTranspose_mul_C_entry, U_conjTranspose_mul_C_entry]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, norm_div, div_pow]
      by_cases hab : a = b
      · subst hab; rfl
      · simp only [hab, Ne.symm hab, ↓reduceIte, add_zero]
        rw [hS, hT, ← star_add, norm_star]
    · have hsr : s ≠ r := Ne.symm hrs
      simp only [hrs, hsr, ↓reduceIte, norm_div, div_pow]
      rw [hS, hT, ← star_sub, norm_star]
  · intro v
    let p : Idx3 q → ℝ := fun a => v (true, a) + v (false, a)
    let m : Idx3 q → ℝ := fun a => v (true, a) - v (false, a)
    let Sd : Idx3 q → Idx3 q → ℝ := fun a b => ‖((U q)ᴴ * C q) (true, a) (true, b)‖ ^ 2
    let Dd : Idx3 q → Idx3 q → ℝ := fun a b => ‖((U q)ᴴ * C q) (true, a) (false, b)‖ ^ 2
    have hblock_TT : ∀ a b : Idx3 q, ‖((U q)ᴴ * C q) (true, a) (true, b)‖ ^ 2 = Sd a b := fun _ _ => rfl
    have hblock_TF : ∀ a b : Idx3 q, ‖((U q)ᴴ * C q) (true, a) (false, b)‖ ^ 2 = Dd a b := fun _ _ => rfl
    have hblock_FF : ∀ a b : Idx3 q, ‖((U q)ᴴ * C q) (false, a) (false, b)‖ ^ 2 = Sd a b := by
      intro a b; dsimp [Sd]; rw [U_conjTranspose_mul_C_entry, U_conjTranspose_mul_C_entry]; simp
    have hblock_FT : ∀ a b : Idx3 q, ‖((U q)ᴴ * C q) (false, a) (true, b)‖ ^ 2 = Dd a b := by
      intro a b; dsimp [Dd]; rw [U_conjTranspose_mul_C_entry, U_conjTranspose_mul_C_entry]; simp
    have hsum_pm : (∑ a : Idx3 q, p a ^ 2) + (∑ a : Idx3 q, m a ^ 2) =
        2 * ∑ i : DualSparseIdx q, v i ^ 2 := by
      rw [sum_dualSparseIdx, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by dsimp [p, m]; ring
    have hquad_pm :
        2 * (∑ i : DualSparseIdx q, v i * (∑ j : DualSparseIdx q, ‖((U q)ᴴ * C q) i j‖ ^ 2 * v j)) =
        (∑ a : Idx3 q, ∑ b : Idx3 q, p a * p b * (Sd a b + Dd a b)) +
        (∑ a : Idx3 q, ∑ b : Idx3 q, m a * m b * (Sd a b - Dd a b)) := by
      have hinner : ∀ r : Bool, ∀ a : Idx3 q,
          ∑ j : DualSparseIdx q, ‖((U q)ᴴ * C q) (r, a) j‖ ^ 2 * v j =
          if r then ∑ b : Idx3 q, (Sd a b * v (true, b) + Dd a b * v (false, b))
          else ∑ b : Idx3 q, (Dd a b * v (true, b) + Sd a b * v (false, b)) := by
        intro r a
        rw [sum_dualSparseIdx, ← Finset.sum_add_distrib]
        cases r
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Finset.sum_congr rfl fun b _ => by rw [hblock_FT, hblock_FF]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun b _ => by rw [hblock_TT, hblock_TF]
      rw [sum_dualSparseIdx]
      simp_rw [hinner]
      simp only [↓reduceIte, Bool.false_eq_true, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by dsimp [p, m]; ring
    have hp_ge : c * ∑ a : Idx3 q, p a ^ 2 ≤
        ∑ a : Idx3 q, ∑ b : Idx3 q, p a * p b * (Sd a b + Dd a b) := by
      have hexp : ∑ a : Idx3 q, ∑ b : Idx3 q, p a * p b * (Sd a b + Dd a b) =
          (1 / 2 : ℝ) * (∑ a : Idx3 q, p a ^ 2) +
          (1 / 4 : ℝ) * (∑ a : Idx3 q, p a * ((PS q).mulVec p a)) +
          (1 / 4 : ℝ) * (∑ a : Idx3 q, p a * ((PT q).mulVec p a)) := by
        have hsd : ∀ a b : Idx3 q, Sd a b + Dd a b =
            (1 / 2 : ℝ) * (if a = b then 1 else 0) + (1 / 4 : ℝ) * (PS q a b + PT q a b) :=
          fun a b => (norm_sq_UC_sum_and_diff q a b).1
        simp_rw [hsd]
        have hterm : ∀ a : Idx3 q,
            ∑ b : Idx3 q, p a * p b *
              ((1 / 2 : ℝ) * (if a = b then 1 else 0) + (1 / 4 : ℝ) * (PS q a b + PT q a b)) =
            (1 / 2 : ℝ) * p a ^ 2 +
            (1 / 4 : ℝ) * (p a * ((PS q).mulVec p a)) +
            (1 / 4 : ℝ) * (p a * ((PT q).mulVec p a)) := by
          intro a
          have h1 : ∀ b : Idx3 q,
              p a * p b * ((1 / 2 : ℝ) * (if a = b then 1 else 0) + (1 / 4 : ℝ) * (PS q a b + PT q a b)) =
              (if a = b then (1 / 2 : ℝ) * p a ^ 2 else 0) +
              (1 / 4 : ℝ) * (p a * (PS q a b * p b)) +
              (1 / 4 : ℝ) * (p a * (PT q a b * p b)) := by
            intro b; split_ifs with hab
            · subst hab; ring
            · ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hdiag : ∑ b : Idx3 q, (if a = b then (1 / 2 : ℝ) * p a ^ 2 else 0) =
              (1 / 2 : ℝ) * p a ^ 2 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          rw [hdiag]; rfl
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp]
      have hPS := quad_PS_ge q p
      have hPT := quad_PT_ge q p
      dsimp [c]; nlinarith
    have hm_ge : c * ∑ a : Idx3 q, m a ^ 2 ≤
        ∑ a : Idx3 q, ∑ b : Idx3 q, m a * m b * (Sd a b - Dd a b) := by
      have hexp : ∑ a : Idx3 q, ∑ b : Idx3 q, m a * m b * (Sd a b - Dd a b) =
          (1 / 2 : ℝ) * (∑ a : Idx3 q, m a ^ 2) +
          (1 / 2 : ℝ) * (∑ a : Idx3 q, ∑ b : Idx3 q, m a * m b * (S q a b * star (T q a b)).re) := by
        have hsd : ∀ a b : Idx3 q, Sd a b - Dd a b =
            (1 / 2 : ℝ) * (if a = b then 1 else 0) + (1 / 2 : ℝ) * (S q a b * star (T q a b)).re :=
          fun a b => (norm_sq_UC_sum_and_diff q a b).2
        simp_rw [hsd]
        have hterm : ∀ a : Idx3 q,
            ∑ b : Idx3 q, m a * m b *
              ((1 / 2 : ℝ) * (if a = b then 1 else 0) + (1 / 2 : ℝ) * (S q a b * star (T q a b)).re) =
            (1 / 2 : ℝ) * m a ^ 2 +
            (1 / 2 : ℝ) * ∑ b : Idx3 q, m a * m b * (S q a b * star (T q a b)).re := by
          intro a
          have h1 : ∀ b : Idx3 q,
              m a * m b *
                ((1 / 2 : ℝ) * (if a = b then 1 else 0) + (1 / 2 : ℝ) * (S q a b * star (T q a b)).re) =
              (if a = b then (1 / 2 : ℝ) * m a ^ 2 else 0) +
              (1 / 2 : ℝ) * (m a * m b * (S q a b * star (T q a b)).re) := by
            intro b; split_ifs with hab
            · subst hab; ring
            · ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hdiag : ∑ b : Idx3 q, (if a = b then (1 / 2 : ℝ) * m a ^ 2 else 0) =
              (1 / 2 : ℝ) * m a ^ 2 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          rw [hdiag]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp]
      have hschur := quad_ST_re_ge q m
      rw [neg_mul] at hschur
      have hm_nn : 0 ≤ ∑ a : Idx3 q, m a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have hq_m : (1 / (q : ℝ)) * (∑ a : Idx3 q, m a ^ 2) ≤
          (1 / Real.sqrt (q : ℝ)) * (∑ a : Idx3 q, m a ^ 2) :=
        mul_le_mul_of_nonneg_right hinvq_le hm_nn
      have hc_m : c * (∑ a : Idx3 q, m a ^ 2) =
          (1 / 2 : ℝ) * (∑ a : Idx3 q, m a ^ 2) -
          (1 / 2 : ℝ) * ((1 / Real.sqrt (q : ℝ)) * (∑ a : Idx3 q, m a ^ 2)) := by
        dsimp [c]; ring
      linarith
    have hcomb : c * (∑ a : Idx3 q, p a ^ 2) + c * (∑ a : Idx3 q, m a ^ 2) =
        2 * (c * ∑ i : DualSparseIdx q, v i ^ 2) := by
      rw [← mul_add, hsum_pm]; ring
    linarith

theorem repairDist_B_C_sq_le (q : ℕ) [Fact q.Prime] :
    repairDist (U q) (B q) (C q) ^ 2 ≤
      1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by
  unfold repairDist
  have hB := pinchOp_I_sub_B_sq_le q
  have hC := pinchOp_U_sub_C_sq_le q
  rcases max_cases
      ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) - pinchOp (B q)‖
      ‖pinchOp (U q) - pinchOp (C q)‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact hB
  · exact hC

end HelperDualSparse
