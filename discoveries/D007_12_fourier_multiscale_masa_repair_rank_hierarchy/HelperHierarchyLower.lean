import HelperMultiscaleTensor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace HelperMidpoint

open scoped BigOperators Matrix InnerProductSpace
open HelperMultiscaleTensor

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
lemma per_row_flat_block_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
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

namespace HelperScaleCut

open scoped BigOperators Matrix
open HelperMultiscaleTensor HelperMidpoint

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

lemma frobNormSq_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    frobNormSq A = (Fintype.card ι : ℝ) := by
  dsimp [frobNormSq]
  simp_rw [sum_norm_sq_row_unitary A hA]
  simp

lemma norm_sq_add_norm_sq_le_skew (a b : ℂ) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖a + star b‖ ^ 2 + 2 * ‖a‖ * ‖b‖ := by
  have hns : Complex.normSq (a + star b) =
      Complex.normSq a + Complex.normSq (star b) + 2 * (a * b).re := by
    rw [Complex.normSq_add]
    simp
  have hstar_ns : Complex.normSq (star b) = Complex.normSq b := by
    simp
  rw [hstar_ns, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at hns
  have hre : -(‖a‖ * ‖b‖) ≤ (a * b).re := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (a * b))).1
    rw [norm_mul] at h1
    exact h1
  linarith

lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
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

lemma row_l1_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (i : ι) :
    1 ≤ ∑ l : ι, ‖X i l‖ := by
  have hsq : 1 ≤ (∑ l : ι, ‖X i l‖) ^ 2 := by
    calc (1 : ℝ) = ∑ l : ι, ‖X i l‖ ^ 2 := (sum_norm_sq_row_unitary X hX i).symm
      _ ≤ (∑ l : ι, ‖X i l‖) ^ 2 := sum_sq_le_sq_sum_nonneg _ _ fun _ _ => norm_nonneg _
  have hnn : 0 ≤ ∑ l : ι, ‖X i l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith

lemma row_l1_le_sqrt_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : Kᴴ * K = 1) (R : ℕ) (i : ι)
    (hsupp : (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R) :
    ∑ j : ι, ‖K i j‖ ≤ Real.sqrt (R : ℝ) := by
  let S : Finset ι := Finset.univ.filter fun j : ι => K i j ≠ 0
  have hsum_eq : ∑ j : ι, ‖K i j‖ = ∑ j ∈ S, (1 : ℝ) * ‖K i j‖ := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : K i j = 0 <;> simp [h]
  have hsum_sq_eq : ∑ j ∈ S, ‖K i j‖ ^ 2 = 1 := by
    rw [← sum_norm_sq_row_unitary K hK i]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : K i j = 0 <;> simp [h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => ‖K i j‖)
  rw [← hsum_eq, hsum_sq_eq, mul_one] at hcs
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ j : ι, ‖K i j‖) ^ 2 ≤ (R : ℝ) :=
    hcs.trans (by exact_mod_cast hsupp)
  exact Real.le_sqrt_of_sq_le hsq

lemma col_l1_le_sqrt_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : Kᴴ * K = 1) (R : ℕ) (j : ι)
    (hsupp : (Finset.univ.filter fun i : ι => K i j ≠ 0).card ≤ R) :
    ∑ i : ι, ‖K i j‖ ≤ Real.sqrt (R : ℝ) := by
  let T : Finset ι := Finset.univ.filter fun i : ι => K i j ≠ 0
  have hsum_eq : ∑ i : ι, ‖K i j‖ = ∑ i ∈ T, (1 : ℝ) * ‖K i j‖ := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : K i j = 0 <;> simp [h]
  have hsum_sq_eq : ∑ i ∈ T, ‖K i j‖ ^ 2 = 1 := by
    rw [← sum_norm_sq_col_unitary K hK j]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : K i j = 0 <;> simp [h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun i => ‖K i j‖)
  rw [← hsum_eq, hsum_sq_eq, mul_one] at hcs
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ i : ι, ‖K i j‖) ^ 2 ≤ (R : ℝ) :=
    hcs.trans (by exact_mod_cast hsupp)
  exact Real.le_sqrt_of_sq_le hsq

lemma norm_monomial_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U P Q : Matrix ι ι ℂ)
    (σP σQ : Equiv.Perm ι) (φP φQ : ι → ℂ)
    (hφP : ∀ j : ι, ‖φP j‖ = 1) (hφQ : ∀ j : ι, ‖φQ j‖ = 1)
    (hPeq : ∀ i j : ι, P i j = if i = σP j then φP j else 0)
    (hQeq : ∀ i j : ι, Q i j = if i = σQ j then φQ j else 0)
    (i j : ι) :
    ‖(Pᴴ * U * Q) i j‖ = ‖U (σP i) (σQ j)‖ := by
  have hPU : ∀ k : ι, (Pᴴ * U) i k = star (φP i) * U (σP i) k := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σP i)]
    · rw [Matrix.conjTranspose_apply, hPeq (σP i) i]
      simp
    · intro r _ hr
      rw [Matrix.conjTranspose_apply, hPeq r i]
      simp [hr]
    · intro hmem
      exact absurd (Finset.mem_univ (σP i)) hmem
  have hX : (Pᴴ * U * Q) i j = star (φP i) * U (σP i) (σQ j) * φQ j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σQ j)]
    · rw [hPU (σQ j), hQeq (σQ j) j]
      simp
    · intro k _ hk
      rw [hQeq k j]
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ (σQ j)) hmem
  rw [hX, norm_mul, norm_mul, norm_star, hφP i, hφQ j, one_mul, mul_one]

/-- Columnwise same-color energy bound: for `V = X * Kᴴ` with `X, K` unitary, if every column of
`X` has color-`a` squared mass `1 / m` and every row of `K` has support size `≤ R`, then the
same-color energy of column `j` of `V` is at most `R / m`, and the total same-color energy is at
most `n * R / m`. -/
lemma same_color_energy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X K : Matrix ι ι ℂ) (hK : Kᴴ * K = 1)
    {m R : ℕ} (hm : 2 ≤ m) (c' : ι → Fin m)
    (hbal : ∀ (a : Fin m) (l : ι),
      ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = a), ‖X i l‖ ^ 2 = 1 / (m : ℝ))
    (hK_row : ∀ j : ι, (Finset.univ.filter fun l : ι => K j l ≠ 0).card ≤ R) :
    let V := X * Kᴴ
    ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * ((R : ℝ) / (m : ℝ)) := by
  intro V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hcol_le : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2 ≤ (R : ℝ) / (m : ℝ) := by
    intro j
    let S : Finset ι := Finset.univ.filter fun l : ι => K j l ≠ 0
    have hK_S_sq : ∑ l ∈ S, ‖K j l‖ ^ 2 = 1 := by
      rw [← sum_norm_sq_row_unitary K hK j, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : K j l = 0 <;> simp [h]
    have hentry : ∀ i : ι, ‖V i j‖ ^ 2 ≤ ∑ l ∈ S, ‖X i l‖ ^ 2 := by
      intro i
      have hVij : V i j = ∑ l ∈ S, X i l * star (K j l) := by
        change (X * Kᴴ) i j = _
        rw [Matrix.mul_apply, Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.conjTranspose_apply]
        by_cases h : K j l = 0 <;> simp [h]
      have htri : ‖V i j‖ ≤ ∑ l ∈ S, ‖X i l‖ * ‖K j l‖ := by
        rw [hVij]
        calc ‖∑ l ∈ S, X i l * star (K j l)‖
            ≤ ∑ l ∈ S, ‖X i l * star (K j l)‖ := norm_sum_le _ _
          _ = ∑ l ∈ S, ‖X i l‖ * ‖K j l‖ := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [norm_mul, norm_star]
      have hsq : ‖V i j‖ ^ 2 ≤ (∑ l ∈ S, ‖X i l‖ * ‖K j l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun l => ‖X i l‖) (fun l => ‖K j l‖)
      rw [hK_S_sq, mul_one] at hcs
      exact hsq.trans hcs
    calc
      ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2
          ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ∑ l ∈ S, ‖X i l‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hentry i
      _ = ∑ l ∈ S, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖X i l‖ ^ 2 :=
            Finset.sum_comm
      _ = ∑ l ∈ S, (1 / (m : ℝ)) := Finset.sum_congr rfl fun l _ => hbal (c' j) l
      _ = (S.card : ℝ) * (1 / (m : ℝ)) := by simp
      _ = (S.card : ℝ) / (m : ℝ) := by ring
      _ ≤ (R : ℝ) / (m : ℝ) := by
            exact div_le_div_of_nonneg_right (by exact_mod_cast hK_row j) hm_pos.le
  calc
    ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2
        ≤ ∑ _j : ι, ((R : ℝ) / (m : ℝ)) := Finset.sum_le_sum fun j _ => hcol_le j
    _ = (Fintype.card ι : ℝ) * ((R : ℝ) / (m : ℝ)) := by simp

/-- Pure matrix multiscale skew-Hermitian energy bridge: without mixing, distance, or
commutation hypotheses, color-balanced columns, multiscale row separation, and row/column
support bound `R` on `K` force
`n * (1 - R / m) ≤ frobNormSq (V + Vᴴ) / 2 + 2 * n * R * δ` for `V = Pᴴ * U * Q * Kᴴ`. -/
theorem multiscale_skew_energy_bound_core
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U K P Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hK : Kᴴ * K = 1)
    (hP : IsMonomialUnitary P) (hQ : IsMonomialUnitary Q)
    {m R : ℕ} (hm : 2 ≤ m) (_hR : 1 ≤ R)
    (c : ι → Fin m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbal : ∀ (a : Fin m) (j : ι),
      ∑ i ∈ Finset.univ.filter (fun i : ι => c i = a), ‖U i j‖ ^ 2 = 1 / (m : ℝ))
    (hsep : ∀ i k j : ι, c i < c k → (∑ l : ι, ‖U i l‖) * ‖U k j‖ ≤ δ)
    (hK_row : ∀ i : ι, (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R)
    (hK_col : ∀ j : ι, (Finset.univ.filter fun i : ι => K i j ≠ 0).card ≤ R) :
    let V := Pᴴ * U * Q * Kᴴ
    (Fintype.card ι : ℝ) * (1 - (R : ℝ) / (m : ℝ)) ≤
      frobNormSq (V + Vᴴ) / 2 + 2 * (Fintype.card ι : ℝ) * (R : ℝ) * δ := by
  intro V
  obtain ⟨σP, φP, hφP, hPeq⟩ := hP
  obtain ⟨σQ, φQ, hφQ, hQeq⟩ := hQ
  have hP_unit : Pᴴ * P = 1 := isMonomialUnitary_unitary P ⟨σP, φP, hφP, hPeq⟩
  have hQ_unit : Qᴴ * Q = 1 := isMonomialUnitary_unitary Q ⟨σQ, φQ, hφQ, hQeq⟩
  let X : Matrix ι ι ℂ := Pᴴ * U * Q
  have hX_unit : Xᴴ * X = 1 := by
    have hP_mul : P * Pᴴ = 1 := unitary_mul_conjTranspose P hP_unit
    calc
      Xᴴ * X = Qᴴ * Uᴴ * (P * Pᴴ) * U * Q := by
        simp [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Qᴴ * (Uᴴ * U) * Q := by rw [hP_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hQ_unit]
  have hV_eq : V = X * Kᴴ := rfl
  have hV_unit : Vᴴ * V = 1 := by
    have hK_mul : K * Kᴴ = 1 := unitary_mul_conjTranspose K hK
    calc
      Vᴴ * V = K * (Xᴴ * X) * Kᴴ := by
        simp [hV_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hX_unit, Matrix.mul_one, hK_mul]
  have hX_norm : ∀ i j : ι, ‖X i j‖ = ‖U (σP i) (σQ j)‖ :=
    norm_monomial_conj_mul U P Q σP σQ φP φQ hφP hφQ hPeq hQeq
  let c' : ι → Fin m := fun i => c (σP i)
  have hbalX : ∀ (a : Fin m) (l : ι),
      ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = a), ‖X i l‖ ^ 2 = 1 / (m : ℝ) := by
    intro a l
    rw [Finset.sum_filter]
    simp_rw [hX_norm]
    have hreindex :
        ∑ i : ι, (if c (σP i) = a then ‖U (σP i) (σQ l)‖ ^ 2 else 0) =
          ∑ r : ι, (if c r = a then ‖U r (σQ l)‖ ^ 2 else 0) :=
      Equiv.sum_comp σP (fun r => if c r = a then ‖U r (σQ l)‖ ^ 2 else 0)
    rw [hreindex, ← Finset.sum_filter]
    exact hbal a (σQ l)
  have hsepX : ∀ i k l : ι, c' i < c' k → (∑ j : ι, ‖X i j‖) * ‖X k l‖ ≤ δ := by
    intro i k l hlt
    simp_rw [hX_norm]
    rw [Equiv.sum_comp σQ (fun r => ‖U (σP i) r‖)]
    exact hsep (σP i) (σP k) (σQ l) hlt
  -- Step (b): Same-color energy ≤ n * R / m, so cross-color energy ≥ n * (1 - R / m).
  have hsame :
      ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2 ≤
        (Fintype.card ι : ℝ) * ((R : ℝ) / (m : ℝ)) :=
    same_color_energy_le X K hK hm c' hbalX hK_row
  have htotal : ∑ j : ι, ∑ i : ι, ‖V i j‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_comm]
    exact frobNormSq_unitary V hV_unit
  have hdiff_split :
      (∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2) +
        (∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i ≠ c' j), ‖V i j‖ ^ 2) =
        (Fintype.card ι : ℝ) := by
    rw [← Finset.sum_add_distrib, ← htotal]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => c' i = c' j)
      (fun i => ‖V i j‖ ^ 2)
  have hcross_ge :
      (Fintype.card ι : ℝ) * (1 - (R : ℝ) / (m : ℝ)) ≤
        ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i ≠ c' j), ‖V i j‖ ^ 2 := by
    linarith
  have hcross_pair_eq :
      ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i ≠ c' j), ‖V i j‖ ^ 2 =
        ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k),
          (‖V i k‖ ^ 2 + ‖V k i‖ ^ 2) := by
    have hsplit_ne : ∀ j : ι,
        ∑ i ∈ Finset.univ.filter (fun i : ι => c' i ≠ c' j), ‖V i j‖ ^ 2 =
          (∑ i ∈ Finset.univ.filter (fun i : ι => c' i < c' j), ‖V i j‖ ^ 2) +
            (∑ i ∈ Finset.univ.filter (fun i : ι => c' j < c' i), ‖V i j‖ ^ 2) := by
      intro j
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (c' i) (c' j) with hlt | heq | hgt
      · have hne : c' i ≠ c' j := ne_of_lt hlt
        have hngt : ¬ c' j < c' i := not_lt_of_gt hlt
        simp [hne, hlt, hngt]
      · simp [heq]
      · have hne : c' i ≠ c' j := ne_of_gt hgt
        have hnlt : ¬ c' i < c' j := not_lt_of_gt hgt
        simp [hne, hnlt, hgt]
    simp_rw [hsplit_ne]
    rw [Finset.sum_add_distrib]
    have hswap1 :
        ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i < c' j), ‖V i j‖ ^ 2 =
          ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖V i k‖ ^ 2 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  -- Step (c): Pairwise skew bound + directed multiscale cross bound.
  have hpair_le :
      ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k),
          (‖V i k‖ ^ 2 + ‖V k i‖ ^ 2) ≤
        (∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k),
            ‖(V + Vᴴ) i k‖ ^ 2) +
          2 * ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k),
            ‖V i k‖ * ‖V k i‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hskew_ik : (V + Vᴴ) i k = V i k + star (V k i) := by
      simp [Matrix.add_apply, Matrix.conjTranspose_apply]
    rw [hskew_ik]
    linarith [norm_sq_add_norm_sq_le_skew (V i k) (V k i)]
  have hskew_half :
      ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k),
          ‖(V + Vᴴ) i k‖ ^ 2 ≤ frobNormSq (V + Vᴴ) / 2 := by
    have hsym : ∀ i k : ι, ‖(V + Vᴴ) k i‖ ^ 2 = ‖(V + Vᴴ) i k‖ ^ 2 := by
      intro i k
      have hconj : (V + Vᴴ) k i = star ((V + Vᴴ) i k) := by
        simp [Matrix.add_apply, Matrix.conjTranspose_apply, add_comm]
      rw [hconj, norm_star]
    have hswap :
        ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 =
          ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' k < c' i), ‖(V + Vᴴ) i k‖ ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h : c' i < c' k
      · simp only [h, ↓reduceIte, hsym i k]
      · simp only [h, ↓reduceIte]
    have htwo :
        2 * ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 ≤
          frobNormSq (V + Vᴴ) := by
      have hadd :
          2 * ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 =
            (∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2) +
              (∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' k < c' i), ‖(V + Vᴴ) i k‖ ^ 2) := by
        linarith [hswap]
      rw [hadd, ← Finset.sum_add_distrib]
      dsimp [frobNormSq]
      refine Finset.sum_le_sum fun i _ => ?_
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rcases lt_trichotomy (c' i) (c' k) with hlt | heq | hgt
      · have hngt : ¬ c' k < c' i := not_lt_of_gt hlt
        simp [hlt, hngt]
      · have hnlt : ¬ c' i < c' k := by simp [heq]
        have hngt : ¬ c' k < c' i := by simp [heq]
        simp [hnlt, hngt]
      · have hnlt : ¬ c' i < c' k := not_lt_of_gt hgt
        simp [hnlt, hgt]
    linarith
  have hcross_i : ∀ i : ι,
      ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖ ≤ (R : ℝ) * δ := by
    intro i
    let L : ℝ := ∑ l : ι, ‖X i l‖
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (row_l1_ge_one X hX_unit i)
    have hV_row_l1 : ∑ k : ι, ‖V i k‖ ≤ Real.sqrt (R : ℝ) * L := by
      have htri : ∀ k : ι, ‖V i k‖ ≤ ∑ l : ι, ‖X i l‖ * ‖K k l‖ := by
        intro k
        change ‖(X * Kᴴ) i k‖ ≤ _
        rw [Matrix.mul_apply]
        calc ‖∑ l : ι, X i l * Kᴴ l k‖
            ≤ ∑ l : ι, ‖X i l * Kᴴ l k‖ := norm_sum_le _ _
          _ = ∑ l : ι, ‖X i l‖ * ‖K k l‖ := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
      calc
        ∑ k : ι, ‖V i k‖
            ≤ ∑ k : ι, ∑ l : ι, ‖X i l‖ * ‖K k l‖ := Finset.sum_le_sum fun k _ => htri k
        _ = ∑ l : ι, ∑ k : ι, ‖X i l‖ * ‖K k l‖ := Finset.sum_comm
        _ = ∑ l : ι, ‖X i l‖ * ∑ k : ι, ‖K k l‖ := by
              refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ l : ι, ‖X i l‖ * Real.sqrt (R : ℝ) := by
              refine Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_left (col_l1_le_sqrt_support K hK R l (hK_col l))
                  (norm_nonneg _)
        _ = Real.sqrt (R : ℝ) * L := by
              rw [← Finset.sum_mul, mul_comm]
    have hV_ki : ∀ k : ι, c' i < c' k → L * ‖V k i‖ ≤ Real.sqrt (R : ℝ) * δ := by
      intro k hlt
      have htri : ‖V k i‖ ≤ ∑ l : ι, ‖X k l‖ * ‖K i l‖ := by
        change ‖(X * Kᴴ) k i‖ ≤ _
        rw [Matrix.mul_apply]
        calc ‖∑ l : ι, X k l * Kᴴ l i‖
            ≤ ∑ l : ι, ‖X k l * Kᴴ l i‖ := norm_sum_le _ _
          _ = ∑ l : ι, ‖X k l‖ * ‖K i l‖ := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
      calc
        L * ‖V k i‖
            ≤ L * ∑ l : ι, ‖X k l‖ * ‖K i l‖ :=
              mul_le_mul_of_nonneg_left htri hL_pos.le
        _ = ∑ l : ι, (L * ‖X k l‖) * ‖K i l‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ ≤ ∑ l : ι, δ * ‖K i l‖ := by
              refine Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_right (hsepX i k l hlt) (norm_nonneg _)
        _ = δ * ∑ l : ι, ‖K i l‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ δ * Real.sqrt (R : ℝ) :=
              mul_le_mul_of_nonneg_left (row_l1_le_sqrt_support K hK R i (hK_row i)) hδ
        _ = Real.sqrt (R : ℝ) * δ := mul_comm _ _
    have hmul :
        L * (∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖) ≤
          L * ((R : ℝ) * δ) := by
      have hsqrt_mul : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg R)
      calc
        L * (∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖)
            = ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖V i k‖ * (L * ‖V k i‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k),
              ‖V i k‖ * (Real.sqrt (R : ℝ) * δ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hlt : c' i < c' k := (Finset.mem_filter.mp hk).2
              exact mul_le_mul_of_nonneg_left (hV_ki k hlt) (norm_nonneg _)
        _ = (∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖V i k‖) *
              (Real.sqrt (R : ℝ) * δ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ k : ι, ‖V i k‖) * (Real.sqrt (R : ℝ) * δ) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) hδ)
              exact Finset.sum_le_univ_sum_of_nonneg fun k => norm_nonneg _
        _ ≤ (Real.sqrt (R : ℝ) * L) * (Real.sqrt (R : ℝ) * δ) :=
              mul_le_mul_of_nonneg_right hV_row_l1 (mul_nonneg (Real.sqrt_nonneg _) hδ)
        _ = L * ((Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ)) * δ) := by ring
        _ = L * ((R : ℝ) * δ) := by rw [hsqrt_mul]
    exact le_of_mul_le_mul_left hmul hL_pos
  have hcross_sum :
      ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖ ≤
        (Fintype.card ι : ℝ) * ((R : ℝ) * δ) := by
    calc
      ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖
          ≤ ∑ _i : ι, ((R : ℝ) * δ) := Finset.sum_le_sum fun i _ => hcross_i i
      _ = (Fintype.card ι : ℝ) * ((R : ℝ) * δ) := by simp
  linarith

end HelperScaleCut

namespace HelperRankTail

open scoped BigOperators Matrix
open Matrix HelperMultiscaleTensor HelperMidpoint HelperScaleCut

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

/-- For `K = Dᴴ * G` arising from commuting MASA pinchings, every nonzero entry `K i j ≠ 0`
has equal row-`i` support size and column-`j` support size. -/
lemma commuting_pinchOp_support_eq_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D G : Matrix ι ι ℂ) (hD : Dᴴ * D = 1) (hG : Gᴴ * G = 1)
    (hcomm : pinchOp D * pinchOp G = pinchOp G * pinchOp D)
    {i j : ι} (hij : (Dᴴ * G) i j ≠ 0) :
    (Finset.univ.filter fun l : ι => (Dᴴ * G) i l ≠ 0).card =
      (Finset.univ.filter fun k : ι => (Dᴴ * G) k j ≠ 0).card := by
  obtain ⟨I, J, hi₀_mem, hcard, hflat, hzero_right, hzero_left, _⟩ :=
    per_row_flat_block_decomp D G hD hG hcomm
  have hi_mem : i ∈ I i := hi₀_mem i
  have hI_pos : (0 : ℝ) < ((I i).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i, hi_mem⟩)
  have hj_mem : j ∈ J i := by
    by_contra hj_not
    exact hij (hzero_right i i hi_mem j hj_not)
  have hrow_eq : (Finset.univ.filter fun l : ι => (Dᴴ * G) i l ≠ 0) = J i := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hl
      by_contra hl_not
      exact hl (hzero_right i i hi_mem l hl_not)
    · intro hl
      have hsq : ‖(Dᴴ * G) i l‖ ^ 2 = 1 / ((I i).card : ℝ) := hflat i i hi_mem l hl
      have hpos : (0 : ℝ) < ‖(Dᴴ * G) i l‖ ^ 2 := by
        rw [hsq]
        exact one_div_pos.mpr hI_pos
      intro hzero
      rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hpos
      exact lt_irrefl _ hpos
  have hcol_eq : (Finset.univ.filter fun k : ι => (Dᴴ * G) k j ≠ 0) = I i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk
      by_contra hk_not
      exact hk (hzero_left i k j hj_mem hk_not)
    · intro hk
      have hsq : ‖(Dᴴ * G) k j‖ ^ 2 = 1 / ((I i).card : ℝ) := hflat i k hk j hj_mem
      have hpos : (0 : ℝ) < ‖(Dᴴ * G) k j‖ ^ 2 := by
        rw [hsq]
        exact one_div_pos.mpr hI_pos
      intro hzero
      rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hpos
      exact lt_irrefl _ hpos
  rw [hrow_eq, hcol_eq, hcard i]

/-- Any unitary matrix `K` that vanishes on `S × Tᶜ` and `Sᶜ × T` forces `S.card = T.card`. -/
lemma card_eq_of_unitary_isolated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : Kᴴ * K = 1)
    (S T : Finset ι)
    (hST : ∀ i ∈ S, ∀ j ∉ T, K i j = 0)
    (hScT : ∀ i ∉ S, ∀ j ∈ T, K i j = 0) :
    S.card = T.card := by
  have h1 : ∑ i ∈ S, ∑ j ∈ T, ‖K i j‖ ^ 2 = (S.card : ℝ) := by
    have hrow : ∀ i ∈ S, ∑ j ∈ T, ‖K i j‖ ^ 2 = 1 := by
      intro i hi
      rw [← sum_norm_sq_row_unitary K hK i]
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
      rw [hST i hi j hj, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [Finset.sum_congr rfl hrow]
    simp
  have h2 : ∑ i ∈ S, ∑ j ∈ T, ‖K i j‖ ^ 2 = (T.card : ℝ) := by
    rw [Finset.sum_comm]
    have hcol : ∀ j ∈ T, ∑ i ∈ S, ‖K i j‖ ^ 2 = 1 := by
      intro j hj
      rw [← sum_norm_sq_col_unitary K hK j]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      rw [hScT i hi j hj, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [Finset.sum_congr rfl hcol]
    simp
  have hcast : (S.card : ℝ) = (T.card : ℝ) := h1.symm.trans h2
  exact Nat.cast_injective hcast

/-- Threshold isolation for `K = Dᴴ * G` from commuting MASA pinchings: setting
`S = {i | #supp(row i) ≤ R}` and `T = {j | #supp(col j) ≤ R}` yields equicardinal sets
isolating `K` on `S × Tᶜ` and `Sᶜ × T`. -/
lemma isolated_support_of_commuting_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D G : Matrix ι ι ℂ) (hD : Dᴴ * D = 1) (hG : Gᴴ * G = 1)
    (hcomm : pinchOp D * pinchOp G = pinchOp G * pinchOp D) (R : ℕ) :
    let K : Matrix ι ι ℂ := Dᴴ * G
    let S : Finset ι := Finset.univ.filter fun i : ι =>
      (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R
    let T : Finset ι := Finset.univ.filter fun j : ι =>
      (Finset.univ.filter fun i : ι => K i j ≠ 0).card ≤ R
    S.card = T.card ∧
      (∀ i ∈ S, ∀ j ∉ T, K i j = 0) ∧
      (∀ i ∉ S, ∀ j ∈ T, K i j = 0) ∧
      (∀ i ∈ S, (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R) ∧
      (∀ j ∈ T, (Finset.univ.filter fun i : ι => K i j ≠ 0).card ≤ R) := by
  intro K S T
  have hK : Kᴴ * K = 1 := by
    have hD_mul : D * Dᴴ = 1 := unitary_mul_conjTranspose D hD
    calc
      Kᴴ * K = Gᴴ * (D * Dᴴ) * G := by
        simp [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hG]
  have hST : ∀ i ∈ S, ∀ j ∉ T, K i j = 0 := by
    intro i hi j hj
    by_contra hne
    have heq := commuting_pinchOp_support_eq_of_ne_zero D G hD hG hcomm hne
    have hiR : (Finset.univ.filter fun l : ι => K i l ≠ 0).card ≤ R := (Finset.mem_filter.mp hi).2
    have hj_mem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq ▸ hiR⟩
    exact hj hj_mem
  have hScT : ∀ i ∉ S, ∀ j ∈ T, K i j = 0 := by
    intro i hi j hj
    by_contra hne
    have heq := commuting_pinchOp_support_eq_of_ne_zero D G hD hG hcomm hne
    have hjR : (Finset.univ.filter fun k : ι => K k j ≠ 0).card ≤ R := (Finset.mem_filter.mp hj).2
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm ▸ hjR⟩
    exact hi hi_mem
  refine ⟨card_eq_of_unitary_isolated K hK S T hST hScT, hST, hScT, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro j hj
    exact (Finset.mem_filter.mp hj).2

/-- Unitary matrices preserve the Euclidean ℓ² norm of vectors. -/
lemma sum_norm_sq_mulVec_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (w : ι → ℂ) :
    ∑ i : ι, ‖A.mulVec w i‖ ^ 2 = ∑ l : ι, ‖w l‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  have h1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => (star_mul_eq_norm_sq z).symm
  simp_rw [h1, Matrix.mulVec, dotProduct]
  calc
    ∑ i : ι, star (∑ k : ι, A i k * w k) * (∑ l : ι, A i l * w l)
        = ∑ i : ι, ∑ k : ι, ∑ l : ι, star (w k) * (star (A i k) * A i l) * w l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [star_mul]
          ring
    _ = ∑ k : ι, ∑ l : ι, star (w k) * (∑ i : ι, star (A i k) * A i l) * w l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ k : ι, ∑ l : ι, star (w k) * ((Aᴴ * A) k l) * w l := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = ∑ k : ι, ∑ l : ι, star (w k) * ((1 : Matrix ι ι ℂ) k l) * w l := by
          rw [hA]
    _ = ∑ k : ι, star (w k) * w k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk
            simp [Ne.symm hlk]
          · intro hmem
            exact absurd (Finset.mem_univ k) hmem

/-- Local Parseval identity: if `K` is unitary and vanishes on `S × Tᶜ` and `Sᶜ × T`, then
`V = X * Kᴴ` preserves the localized `S × S` versus `S × T` Frobenius energy. -/
lemma local_parseval_isolated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X K : Matrix ι ι ℂ) (hK : Kᴴ * K = 1)
    (S T : Finset ι)
    (hST : ∀ i ∈ S, ∀ j ∉ T, K i j = 0)
    (hScT : ∀ i ∉ S, ∀ j ∈ T, K i j = 0) :
    let V := X * Kᴴ
    ∑ i ∈ S, ∑ j ∈ S, ‖V i j‖ ^ 2 = ∑ i ∈ S, ∑ l ∈ T, ‖X i l‖ ^ 2 := by
  intro V
  refine Finset.sum_congr rfl fun i _ => ?_
  let w : ι → ℂ := fun l => if l ∈ T then star (X i l) else 0
  have hmul_out : ∀ j : ι, j ∉ S → K.mulVec w j = 0 := by
    intro j hj
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l ∈ T
    · rw [hScT j hj l hl, zero_mul]
    · simp [w, hl]
  have hmul_in : ∀ j ∈ S, K.mulVec w j = star (V i j) := by
    intro j hj
    rw [Matrix.mulVec, dotProduct]
    have hVij : V i j = ∑ l : ι, X i l * star (K j l) := by
      change (X * Kᴴ) i j = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.conjTranspose_apply]
    rw [hVij, star_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ T
    · simp [w, hl, mul_comm]
    · simp [w, hl, hST j hj l hl]
  have hparseval := sum_norm_sq_mulVec_unitary K hK w
  have hlhs : ∑ j : ι, ‖K.mulVec w j‖ ^ 2 = ∑ j ∈ S, ‖V i j‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [hmul_in j hj, norm_star]
    · intro j _ hj
      rw [hmul_out j hj, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hrhs : ∑ l : ι, ‖w l‖ ^ 2 = ∑ l ∈ T, ‖X i l‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp [w, hl]
    · intro l _ hl
      simp [w, hl]
  rw [← hlhs, hparseval, hrhs]

/-- Centered expander mixing lower bound for `X = Pᴴ * U * Q` on equicardinal blocks `S, T`. -/
lemma centered_mixing_energy_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U P Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1)
    (hP : IsMonomialUnitary P) (hQ : IsMonomialUnitary Q)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        lam ^ 2 * ∑ j : ι, v j ^ 2)
    (S T : Finset ι) (hcard : S.card = T.card) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let s : ℝ := (S.card : ℝ) / n
    let X : Matrix ι ι ℂ := Pᴴ * U * Q
    n * s ^ 2 - lam * n * s * (1 - s) ≤ ∑ i ∈ S, ∑ l ∈ T, ‖X i l‖ ^ 2 := by
  intro n s X
  by_cases hn0 : Fintype.card ι = 0
  · have hn : n = 0 := by simp [n, hn0]
    have hnn : 0 ≤ ∑ i ∈ S, ∑ l ∈ T, ‖X i l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hn]
    simpa using hnn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨σP, φP, hφP, hPeq⟩ := hP
  obtain ⟨σQ, φQ, hφQ, hQeq⟩ := hQ
  have hX_norm : ∀ i l : ι, ‖X i l‖ = ‖U (σP i) (σQ l)‖ :=
    norm_monomial_conj_mul U P Q σP σQ φP φQ hφP hφQ hPeq hQeq
  let S' : Finset ι := S.map σP.toEmbedding
  let T' : Finset ι := T.map σQ.toEmbedding
  have hS'_card : (S'.card : ℝ) = n * s := by
    simp [S', s, mul_div_cancel₀ _ hn_ne]
  have hT'_card : (T'.card : ℝ) = n * s := by
    simp [T', ← hcard, s, mul_div_cancel₀ _ hn_ne]
  have hsum_eq : ∑ i ∈ S, ∑ l ∈ T, ‖X i l‖ ^ 2 = ∑ a ∈ S', ∑ b ∈ T', ‖U a b‖ ^ 2 := by
    simp_rw [hX_norm]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_map]
    rfl
  rw [hsum_eq]
  let u : ι → ℝ := fun a => (if a ∈ S' then (1 : ℝ) else 0) - s
  let v : ι → ℝ := fun b => (if b ∈ T' then (1 : ℝ) else 0) - s
  have hu_sum : ∑ a : ι, u a = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (S'.card : ℝ) - n * s = 0
    linarith [hS'_card]
  have hv_sum : ∑ b : ι, v b = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (T'.card : ℝ) - n * s = 0
    linarith [hT'_card]
  have hu_sq : ∑ a : ι, u a ^ 2 = n * s * (1 - s) := by
    have hpt : ∀ a : ι, u a ^ 2 = (1 - 2 * s) * (if a ∈ S' then (1 : ℝ) else 0) + s ^ 2 := by
      intro a
      by_cases ha : a ∈ S' <;> simp [u, ha] <;> ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1 - 2 * s) * (S'.card : ℝ) + n * s ^ 2 = n * s * (1 - s)
    rw [hS'_card]
    ring
  have hv_sq : ∑ b : ι, v b ^ 2 = n * s * (1 - s) := by
    have hpt : ∀ b : ι, v b ^ 2 = (1 - 2 * s) * (if b ∈ T' then (1 : ℝ) else 0) + s ^ 2 := by
      intro b
      by_cases hb : b ∈ T' <;> simp [v, hb] <;> ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1 - 2 * s) * (T'.card : ℝ) + n * s ^ 2 = n * s * (1 - s)
    rw [hT'_card]
    ring
  have hvar_nn : 0 ≤ n * s * (1 - s) := by
    rw [← hu_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let Mv : ι → ℝ := fun a => ∑ b : ι, (‖U a b‖ ^ 2 - 1 / n) * v b
  have hMv_eq : ∀ a : ι, Mv a = (∑ b ∈ T', ‖U a b‖ ^ 2) - s := by
    intro a
    dsimp [Mv]
    have hsub : ∀ b : ι, (‖U a b‖ ^ 2 - 1 / n) * v b = ‖U a b‖ ^ 2 * v b - (1 / n) * v b :=
      fun b => by ring
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, mul_zero, sub_zero]
    have hsub2 : ∀ b : ι,
        ‖U a b‖ ^ 2 * v b = (if b ∈ T' then ‖U a b‖ ^ 2 else 0) - s * ‖U a b‖ ^ 2 := by
      intro b
      by_cases hb : b ∈ T' <;> simp [v, hb] <;> ring
    simp_rw [hsub2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum, sum_norm_sq_row_unitary U hU a, mul_one]
  have hinner : ∑ a : ι, u a * Mv a = (∑ a ∈ S', ∑ b ∈ T', ‖U a b‖ ^ 2) - n * s ^ 2 := by
    simp_rw [hMv_eq]
    have hsplit : ∀ a : ι,
        u a * ((∑ b ∈ T', ‖U a b‖ ^ 2) - s) =
          u a * (∑ b ∈ T', ‖U a b‖ ^ 2) - s * u a := fun a => by ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, mul_zero, sub_zero]
    have hsplit2 : ∀ a : ι,
        u a * (∑ b ∈ T', ‖U a b‖ ^ 2) =
          (if a ∈ S' then ∑ b ∈ T', ‖U a b‖ ^ 2 else 0) - s * ∑ b ∈ T', ‖U a b‖ ^ 2 := by
      intro a
      by_cases ha : a ∈ S' <;> simp [u, ha] <;> ring
    simp_rw [hsplit2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum]
    have hcol : ∑ a : ι, ∑ b ∈ T', ‖U a b‖ ^ 2 = (T'.card : ℝ) := by
      rw [Finset.sum_comm]
      simp_rw [sum_norm_sq_col_unitary U hU]
      simp
    rw [hcol, hT'_card]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u Mv
  have hmix_v : ∑ a : ι, Mv a ^ 2 ≤ lam ^ 2 * ∑ b : ι, v b ^ 2 := hmix v
  have hsq_le : (∑ a : ι, u a * Mv a) ^ 2 ≤ (lam * (n * s * (1 - s))) ^ 2 := by
    calc
      (∑ a : ι, u a * Mv a) ^ 2
          ≤ (∑ a : ι, u a ^ 2) * (∑ a : ι, Mv a ^ 2) := hcs
      _ ≤ (∑ a : ι, u a ^ 2) * (lam ^ 2 * ∑ b : ι, v b ^ 2) :=
            mul_le_mul_of_nonneg_left hmix_v (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (lam * (n * s * (1 - s))) ^ 2 := by
            rw [hu_sq, hv_sq]
            ring
  have hbound_nn : 0 ≤ lam * (n * s * (1 - s)) := mul_nonneg hlam hvar_nn
  have hneg_le : -(lam * (n * s * (1 - s))) ≤ ∑ a : ι, u a * Mv a := by
    nlinarith
  rw [hinner] at hneg_le
  linarith

/-- Localized columnwise same-color energy bound on `S`: if `X` has column-balanced coloring `c'`
with `m ≥ 2` colors and every row `j ∈ S` of unitary `K` has support size `≤ R`, then the
same-color energy of `V = X * Kᴴ` inside `S × S` is at most `S.card * (R / m)`. -/
lemma localized_same_color_energy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X K : Matrix ι ι ℂ) (hK : Kᴴ * K = 1)
    {m R : ℕ} (hm : 2 ≤ m) (c' : ι → Fin m)
    (hbal : ∀ (a : Fin m) (l : ι),
      ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = a), ‖X i l‖ ^ 2 = 1 / (m : ℝ))
    (S : Finset ι)
    (hK_row : ∀ j ∈ S, (Finset.univ.filter fun l : ι => K j l ≠ 0).card ≤ R) :
    let V := X * Kᴴ
    ∑ j ∈ S, ∑ i ∈ S.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2 ≤
      (S.card : ℝ) * ((R : ℝ) / (m : ℝ)) := by
  intro V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hcol_le : ∀ j ∈ S,
      ∑ i ∈ S.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2 ≤ (R : ℝ) / (m : ℝ) := by
    intro j hj
    let suppJ : Finset ι := Finset.univ.filter fun l : ι => K j l ≠ 0
    have hK_supp_sq : ∑ l ∈ suppJ, ‖K j l‖ ^ 2 = 1 := by
      rw [← sum_norm_sq_row_unitary K hK j, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : K j l = 0 <;> simp [h]
    have hentry : ∀ i : ι, ‖V i j‖ ^ 2 ≤ ∑ l ∈ suppJ, ‖X i l‖ ^ 2 := by
      intro i
      have hVij : V i j = ∑ l ∈ suppJ, X i l * star (K j l) := by
        change (X * Kᴴ) i j = _
        rw [Matrix.mul_apply, Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.conjTranspose_apply]
        by_cases h : K j l = 0 <;> simp [h]
      have htri : ‖V i j‖ ≤ ∑ l ∈ suppJ, ‖X i l‖ * ‖K j l‖ := by
        rw [hVij]
        calc ‖∑ l ∈ suppJ, X i l * star (K j l)‖
            ≤ ∑ l ∈ suppJ, ‖X i l * star (K j l)‖ := norm_sum_le _ _
          _ = ∑ l ∈ suppJ, ‖X i l‖ * ‖K j l‖ := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [norm_mul, norm_star]
      have hsq : ‖V i j‖ ^ 2 ≤ (∑ l ∈ suppJ, ‖X i l‖ * ‖K j l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq suppJ (fun l => ‖X i l‖) (fun l => ‖K j l‖)
      rw [hK_supp_sq, mul_one] at hcs
      exact hsq.trans hcs
    have hsub : S.filter (fun i : ι => c' i = c' j) ⊆
        Finset.univ.filter (fun i : ι => c' i = c' j) :=
      Finset.filter_subset_filter _ (Finset.subset_univ S)
    calc
      ∑ i ∈ S.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2
          ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ∑ l ∈ suppJ, ‖X i l‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hentry i
      _ = ∑ l ∈ suppJ, ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = c' j), ‖X i l‖ ^ 2 :=
            Finset.sum_comm
      _ = ∑ _l ∈ suppJ, (1 / (m : ℝ)) := Finset.sum_congr rfl fun l _ => hbal (c' j) l
      _ = (suppJ.card : ℝ) * (1 / (m : ℝ)) := by simp
      _ = (suppJ.card : ℝ) / (m : ℝ) := by ring
      _ ≤ (R : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hK_row j hj) hm_pos.le
  calc
    ∑ j ∈ S, ∑ i ∈ S.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2
        ≤ ∑ _j ∈ S, ((R : ℝ) / (m : ℝ)) := Finset.sum_le_sum fun j hj => hcol_le j hj
    _ = (S.card : ℝ) * ((R : ℝ) / (m : ℝ)) := by simp

/-- Core localized multiscale skew-Hermitian energy bridge: combines local Parseval, centered
expander mixing, localized same-color energy, and directed cross-color pairing inside `S × S`. -/
theorem localized_multiscale_skew_bound_core
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U K P Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hK : Kᴴ * K = 1)
    (hP : IsMonomialUnitary P) (hQ : IsMonomialUnitary Q)
    {m R : ℕ} (hm : 2 ≤ m) (_hR : 1 ≤ R)
    (c : ι → Fin m) {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        lam ^ 2 * ∑ j : ι, v j ^ 2)
    (hbal : ∀ (a : Fin m) (j : ι),
      ∑ i ∈ Finset.univ.filter (fun i : ι => c i = a), ‖U i j‖ ^ 2 = 1 / (m : ℝ))
    (hsep : ∀ i k j : ι, c i < c k → (∑ l : ι, ‖U i l‖) * ‖U k j‖ ≤ δ)
    (S T : Finset ι) (hcard : S.card = T.card)
    (hST : ∀ i ∈ S, ∀ j ∉ T, K i j = 0)
    (hScT : ∀ i ∉ S, ∀ j ∈ T, K i j = 0)
    (hK_row : ∀ i ∈ S, (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R)
    (hK_col : ∀ j ∈ T, (Finset.univ.filter fun i : ι => K i j ≠ 0).card ≤ R) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let s : ℝ := (S.card : ℝ) / n
    let V : Matrix ι ι ℂ := Pᴴ * U * Q * Kᴴ
    n * s * (s - (R : ℝ) / (m : ℝ)) ≤
      frobNormSq (V + Vᴴ) / 2 + 2 * n * s * (R : ℝ) * δ + n * lam * s * (1 - s) := by
  intro n s V
  by_cases hn0 : Fintype.card ι = 0
  · have hn : n = 0 := by simp [n, hn0]
    have hfrob_nn : 0 ≤ frobNormSq (V + Vᴴ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hn]
    simp only [zero_mul]
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hns : n * s = (S.card : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  obtain ⟨σP, φP, hφP, hPeq⟩ := hP
  obtain ⟨σQ, φQ, hφQ, hQeq⟩ := hQ
  have hP_unit : Pᴴ * P = 1 := isMonomialUnitary_unitary P ⟨σP, φP, hφP, hPeq⟩
  have hQ_unit : Qᴴ * Q = 1 := isMonomialUnitary_unitary Q ⟨σQ, φQ, hφQ, hQeq⟩
  let X : Matrix ι ι ℂ := Pᴴ * U * Q
  have hX_unit : Xᴴ * X = 1 := by
    have hP_mul : P * Pᴴ = 1 := unitary_mul_conjTranspose P hP_unit
    calc
      Xᴴ * X = Qᴴ * Uᴴ * (P * Pᴴ) * U * Q := by
        simp [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Qᴴ * (Uᴴ * U) * Q := by rw [hP_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hQ_unit]
  have hV_eq : V = X * Kᴴ := rfl
  have hX_norm : ∀ i j : ι, ‖X i j‖ = ‖U (σP i) (σQ j)‖ :=
    norm_monomial_conj_mul U P Q σP σQ φP φQ hφP hφQ hPeq hQeq
  let c' : ι → Fin m := fun i => c (σP i)
  have hbalX : ∀ (a : Fin m) (l : ι),
      ∑ i ∈ Finset.univ.filter (fun i : ι => c' i = a), ‖X i l‖ ^ 2 = 1 / (m : ℝ) := by
    intro a l
    rw [Finset.sum_filter]
    simp_rw [hX_norm]
    have hreindex :
        ∑ i : ι, (if c (σP i) = a then ‖U (σP i) (σQ l)‖ ^ 2 else 0) =
          ∑ r : ι, (if c r = a then ‖U r (σQ l)‖ ^ 2 else 0) :=
      Equiv.sum_comp σP (fun r => if c r = a then ‖U r (σQ l)‖ ^ 2 else 0)
    rw [hreindex, ← Finset.sum_filter]
    exact hbal a (σQ l)
  have hsepX : ∀ i k l : ι, c' i < c' k → (∑ j : ι, ‖X i j‖) * ‖X k l‖ ≤ δ := by
    intro i k l hlt
    simp_rw [hX_norm]
    rw [Equiv.sum_comp σQ (fun r => ‖U (σP i) r‖)]
    exact hsep (σP i) (σP k) (σQ l) hlt
  -- Step 1: Local Parseval + centered expander mixing gives lower bound on S × S energy of V.
  have hparseval : ∑ i ∈ S, ∑ j ∈ S, ‖V i j‖ ^ 2 = ∑ i ∈ S, ∑ l ∈ T, ‖X i l‖ ^ 2 :=
    local_parseval_isolated X K hK S T hST hScT
  have hmix_ge : n * s ^ 2 - lam * n * s * (1 - s) ≤ ∑ i ∈ S, ∑ l ∈ T, ‖X i l‖ ^ 2 :=
    centered_mixing_energy_ge U P Q hU ⟨σP, φP, hφP, hPeq⟩ ⟨σQ, φQ, hφQ, hQeq⟩ hlam hmix S T hcard
  have hV_SS_ge : n * s ^ 2 - lam * n * s * (1 - s) ≤ ∑ j ∈ S, ∑ i ∈ S, ‖V i j‖ ^ 2 := by
    rw [Finset.sum_comm, hparseval]
    exact hmix_ge
  -- Step 2: Localized same-color energy ≤ |S| * (R / m).
  have hsame :
      ∑ j ∈ S, ∑ i ∈ S.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2 ≤
        (S.card : ℝ) * ((R : ℝ) / (m : ℝ)) :=
    localized_same_color_energy_le X K hK hm c' hbalX S hK_row
  have hdiff_split :
      (∑ j ∈ S, ∑ i ∈ S.filter (fun i : ι => c' i = c' j), ‖V i j‖ ^ 2) +
        (∑ j ∈ S, ∑ i ∈ S.filter (fun i : ι => c' i ≠ c' j), ‖V i j‖ ^ 2) =
        ∑ j ∈ S, ∑ i ∈ S, ‖V i j‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_filter_add_sum_filter_not S (fun i : ι => c' i = c' j)
      (fun i => ‖V i j‖ ^ 2)
  have hcross_ge :
      n * s * (s - (R : ℝ) / (m : ℝ)) - n * lam * s * (1 - s) ≤
        ∑ j ∈ S, ∑ i ∈ S.filter (fun i : ι => c' i ≠ c' j), ‖V i j‖ ^ 2 := by
    have hns_R : (S.card : ℝ) * ((R : ℝ) / (m : ℝ)) = n * s * ((R : ℝ) / (m : ℝ)) := by
      rw [hns]
    linarith
  -- Step 3: Re-index cross-color sum in S × S into ordered pairs c'(i) < c'(k).
  have hcross_pair_eq :
      ∑ j ∈ S, ∑ i ∈ S.filter (fun i : ι => c' i ≠ c' j), ‖V i j‖ ^ 2 =
        ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k),
          (‖V i k‖ ^ 2 + ‖V k i‖ ^ 2) := by
    have hsplit_ne : ∀ j ∈ S,
        ∑ i ∈ S.filter (fun i : ι => c' i ≠ c' j), ‖V i j‖ ^ 2 =
          (∑ i ∈ S.filter (fun i : ι => c' i < c' j), ‖V i j‖ ^ 2) +
            (∑ i ∈ S.filter (fun i : ι => c' j < c' i), ‖V i j‖ ^ 2) := by
      intro j _
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (c' i) (c' j) with hlt | heq | hgt
      · have hne : c' i ≠ c' j := ne_of_lt hlt
        have hngt : ¬ c' j < c' i := not_lt_of_gt hlt
        simp [hne, hlt, hngt]
      · simp [heq]
      · have hne : c' i ≠ c' j := ne_of_gt hgt
        have hnlt : ¬ c' i < c' j := not_lt_of_gt hgt
        simp [hne, hnlt, hgt]
    rw [Finset.sum_congr rfl hsplit_ne, Finset.sum_add_distrib]
    have hswap1 :
        ∑ j ∈ S, ∑ i ∈ S.filter (fun i : ι => c' i < c' j), ‖V i j‖ ^ 2 =
          ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖V i k‖ ^ 2 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  -- Step 4: Pairwise skew bound + localized directed cross-color bound.
  have hpair_le :
      ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k),
          (‖V i k‖ ^ 2 + ‖V k i‖ ^ 2) ≤
        (∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k),
            ‖(V + Vᴴ) i k‖ ^ 2) +
          2 * ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k),
            ‖V i k‖ * ‖V k i‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hskew_ik : (V + Vᴴ) i k = V i k + star (V k i) := by
      simp [Matrix.add_apply, Matrix.conjTranspose_apply]
    rw [hskew_ik]
    linarith [norm_sq_add_norm_sq_le_skew (V i k) (V k i)]
  have hskew_half :
      ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k),
          ‖(V + Vᴴ) i k‖ ^ 2 ≤ frobNormSq (V + Vᴴ) / 2 := by
    have hsub_univ :
        ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 ≤
          ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 := by
      calc
        ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2
            ≤ ∑ i ∈ S, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset_filter _ (Finset.subset_univ S))
                fun _ _ _ => sq_nonneg _
        _ ≤ ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsym : ∀ i k : ι, ‖(V + Vᴴ) k i‖ ^ 2 = ‖(V + Vᴴ) i k‖ ^ 2 := by
      intro i k
      have hconj : (V + Vᴴ) k i = star ((V + Vᴴ) i k) := by
        simp [Matrix.add_apply, Matrix.conjTranspose_apply, add_comm]
      rw [hconj, norm_star]
    have hswap :
        ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 =
          ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' k < c' i), ‖(V + Vᴴ) i k‖ ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h : c' i < c' k
      · simp only [h, ↓reduceIte, hsym i k]
      · simp only [h, ↓reduceIte]
    have htwo :
        2 * ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 ≤
          frobNormSq (V + Vᴴ) := by
      have hadd :
          2 * ∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2 =
            (∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' i < c' k), ‖(V + Vᴴ) i k‖ ^ 2) +
              (∑ i : ι, ∑ k ∈ Finset.univ.filter (fun k : ι => c' k < c' i), ‖(V + Vᴴ) i k‖ ^ 2) := by
        linarith [hswap]
      rw [hadd, ← Finset.sum_add_distrib]
      dsimp [frobNormSq]
      refine Finset.sum_le_sum fun i _ => ?_
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rcases lt_trichotomy (c' i) (c' k) with hlt | heq | hgt
      · have hngt : ¬ c' k < c' i := not_lt_of_gt hlt
        simp [hlt, hngt]
      · have hnlt : ¬ c' i < c' k := by simp [heq]
        have hngt : ¬ c' k < c' i := by simp [heq]
        simp [hnlt, hngt]
      · have hnlt : ¬ c' i < c' k := not_lt_of_gt hgt
        simp [hnlt, hgt]
    linarith
  have hcross_i : ∀ i ∈ S,
      ∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖ ≤ (R : ℝ) * δ := by
    intro i hi
    let L : ℝ := ∑ l : ι, ‖X i l‖
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (row_l1_ge_one X hX_unit i)
    have hV_row_S_l1 : ∑ k ∈ S, ‖V i k‖ ≤ Real.sqrt (R : ℝ) * L := by
      have htri : ∀ k ∈ S, ‖V i k‖ ≤ ∑ l ∈ T, ‖X i l‖ * ‖K k l‖ := by
        intro k hk
        have hVik : V i k = ∑ l ∈ T, X i l * star (K k l) := by
          change (X * Kᴴ) i k = _
          rw [Matrix.mul_apply]
          symm
          refine Finset.sum_subset (Finset.subset_univ T) fun l _ hl => ?_
          rw [hST k hk l hl, star_zero, mul_zero]
        rw [hVik]
        calc ‖∑ l ∈ T, X i l * star (K k l)‖
            ≤ ∑ l ∈ T, ‖X i l * star (K k l)‖ := norm_sum_le _ _
          _ = ∑ l ∈ T, ‖X i l‖ * ‖K k l‖ := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [norm_mul, norm_star]
      calc
        ∑ k ∈ S, ‖V i k‖
            ≤ ∑ k ∈ S, ∑ l ∈ T, ‖X i l‖ * ‖K k l‖ := Finset.sum_le_sum fun k hk => htri k hk
        _ = ∑ l ∈ T, ∑ k ∈ S, ‖X i l‖ * ‖K k l‖ := Finset.sum_comm
        _ = ∑ l ∈ T, ‖X i l‖ * ∑ k ∈ S, ‖K k l‖ := by
              refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ l ∈ T, ‖X i l‖ * ∑ k : ι, ‖K k l‖ := by
              refine Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_univ_sum_of_nonneg fun k => norm_nonneg _)
                  (norm_nonneg _)
        _ ≤ ∑ l ∈ T, ‖X i l‖ * Real.sqrt (R : ℝ) := by
              refine Finset.sum_le_sum fun l hl =>
                mul_le_mul_of_nonneg_left (col_l1_le_sqrt_support K hK R l (hK_col l hl))
                  (norm_nonneg _)
        _ = (∑ l ∈ T, ‖X i l‖) * Real.sqrt (R : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ L * Real.sqrt (R : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_univ_sum_of_nonneg fun l => norm_nonneg _)
                (Real.sqrt_nonneg _)
        _ = Real.sqrt (R : ℝ) * L := mul_comm _ _
    have hV_ki : ∀ k : ι, c' i < c' k → L * ‖V k i‖ ≤ Real.sqrt (R : ℝ) * δ := by
      intro k hlt
      have htri : ‖V k i‖ ≤ ∑ l : ι, ‖X k l‖ * ‖K i l‖ := by
        change ‖(X * Kᴴ) k i‖ ≤ _
        rw [Matrix.mul_apply]
        calc ‖∑ l : ι, X k l * Kᴴ l i‖
            ≤ ∑ l : ι, ‖X k l * Kᴴ l i‖ := norm_sum_le _ _
          _ = ∑ l : ι, ‖X k l‖ * ‖K i l‖ := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
      calc
        L * ‖V k i‖
            ≤ L * ∑ l : ι, ‖X k l‖ * ‖K i l‖ :=
              mul_le_mul_of_nonneg_left htri hL_pos.le
        _ = ∑ l : ι, (L * ‖X k l‖) * ‖K i l‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ ≤ ∑ l : ι, δ * ‖K i l‖ := by
              refine Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_right (hsepX i k l hlt) (norm_nonneg _)
        _ = δ * ∑ l : ι, ‖K i l‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ δ * Real.sqrt (R : ℝ) :=
              mul_le_mul_of_nonneg_left (row_l1_le_sqrt_support K hK R i (hK_row i hi)) hδ
        _ = Real.sqrt (R : ℝ) * δ := mul_comm _ _
    have hmul :
        L * (∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖) ≤
          L * ((R : ℝ) * δ) := by
      have hsqrt_mul : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg R)
      calc
        L * (∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖)
            = ∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖V i k‖ * (L * ‖V k i‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ S.filter (fun k : ι => c' i < c' k),
              ‖V i k‖ * (Real.sqrt (R : ℝ) * δ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hlt : c' i < c' k := (Finset.mem_filter.mp hk).2
              exact mul_le_mul_of_nonneg_left (hV_ki k hlt) (norm_nonneg _)
        _ = (∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖V i k‖) *
              (Real.sqrt (R : ℝ) * δ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ k ∈ S, ‖V i k‖) * (Real.sqrt (R : ℝ) * δ) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) hδ)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                fun _ _ _ => norm_nonneg _
        _ ≤ (Real.sqrt (R : ℝ) * L) * (Real.sqrt (R : ℝ) * δ) :=
              mul_le_mul_of_nonneg_right hV_row_S_l1 (mul_nonneg (Real.sqrt_nonneg _) hδ)
        _ = L * ((Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ)) * δ) := by ring
        _ = L * ((R : ℝ) * δ) := by rw [hsqrt_mul]
    exact le_of_mul_le_mul_left hmul hL_pos
  have hcross_sum :
      ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖ ≤
        (S.card : ℝ) * ((R : ℝ) * δ) := by
    calc
      ∑ i ∈ S, ∑ k ∈ S.filter (fun k : ι => c' i < c' k), ‖V i k‖ * ‖V k i‖
          ≤ ∑ _i ∈ S, ((R : ℝ) * δ) := Finset.sum_le_sum fun i hi => hcross_i i hi
      _ = (S.card : ℝ) * ((R : ℝ) * δ) := by simp
  have hns_Rδ : (S.card : ℝ) * ((R : ℝ) * δ) = n * s * (R : ℝ) * δ := by
    rw [hns]
    ring
  linarith

end HelperRankTail

namespace HelperAllRankLower

open scoped BigOperators Matrix InnerProductSpace
open HelperMultiscaleTensor HelperMidpoint HelperScaleCut

private lemma mul_star_eq_norm_sq_c (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  HelperMultiscaleTensor.mul_star_eq_norm_sq z

private lemma star_mul_eq_norm_sq_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  HelperMultiscaleTensor.star_mul_eq_norm_sq z

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 :=
  HelperScaleCut.sum_sq_le_sq_sum_nonneg s f hf

private lemma col_collision_sum_ge_of_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {d : ℝ}
    (hd : ‖pinchOp A - pinchOp B‖ ≤ d) (k : ι) :
    1 - d ^ 2 ≤ ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
  have hd_sq : ‖pinchOp A - pinchOp B‖ ^ 2 ≤ d ^ 2 := by
    nlinarith [norm_nonneg (pinchOp A - pinchOp B)]
  exact HelperMidpoint.col_collision_sum_ge_of_opNorm_sq_le A B hA hB hd_sq k

private lemma heavy_mass_sq_add_tau_ge {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : ∑ x : ι, ‖v x‖ ^ 2 = 1) {τ : ℝ} (hτ : 0 < τ) :
    ∑ x : ι, ‖v x‖ ^ 4 ≤
      (∑ x : ι, if τ ≤ ‖v x‖ ^ 2 then ‖v x‖ ^ 2 else 0) ^ 2 + τ := by
  classical
  let s : Finset ι := Finset.univ.filter (fun x => τ ≤ ‖v x‖ ^ 2)
  have hsplit :
      ∑ x : ι, ‖v x‖ ^ 4 = ∑ x ∈ s, ‖v x‖ ^ 4 + ∑ x ∈ sᶜ, ‖v x‖ ^ 4 := by
    rw [← Finset.sum_add_sum_compl s]
  have hheavy :
      ∑ x ∈ s, ‖v x‖ ^ 4 ≤ (∑ x ∈ s, ‖v x‖ ^ 2) ^ 2 := by
    have h4 : ∀ x ∈ s, ‖v x‖ ^ 4 = (‖v x‖ ^ 2) ^ 2 := fun x _ => by ring
    rw [Finset.sum_congr rfl h4]
    exact sum_sq_le_sq_sum s (fun x => ‖v x‖ ^ 2) (fun x _ => sq_nonneg _)
  have hlight : ∑ x ∈ sᶜ, ‖v x‖ ^ 4 ≤ τ := by
    calc
      ∑ x ∈ sᶜ, ‖v x‖ ^ 4
          ≤ ∑ x ∈ sᶜ, τ * ‖v x‖ ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hlt : ‖v x‖ ^ 2 < τ := by
              dsimp [s] at hx
              simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_le] at hx
              exact hx
            have hsq : ‖v x‖ ^ 4 = ‖v x‖ ^ 2 * ‖v x‖ ^ 2 := by ring
            rw [hsq]
            exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
      _ = τ * ∑ x ∈ sᶜ, ‖v x‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ τ * ∑ x : ι, ‖v x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hτ.le
            exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
      _ = τ := by rw [hv, mul_one]
  have hs_eq : ∑ x ∈ s, ‖v x‖ ^ 2 = ∑ x : ι, if τ ≤ ‖v x‖ ^ 2 then ‖v x‖ ^ 2 else 0 := by
    dsimp [s]
    rw [Finset.sum_filter]
  rw [← hs_eq, hsplit]
  linarith

private lemma heavy_mass_ge_sqrt {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : ∑ x : ι, ‖v x‖ ^ 2 = 1) {d τ : ℝ} (hτ : 0 < τ)
    (hcoll : 1 - d ^ 2 ≤ ∑ x : ι, ‖v x‖ ^ 4) :
    Real.sqrt (max 0 (1 - d ^ 2 - τ)) ≤
      ∑ x : ι, if τ ≤ ‖v x‖ ^ 2 then ‖v x‖ ^ 2 else 0 := by
  have h1 := heavy_mass_sq_add_tau_ge v hv hτ
  have hM_nonneg : 0 ≤ ∑ x : ι, if τ ≤ ‖v x‖ ^ 2 then ‖v x‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hsq : max 0 (1 - d ^ 2 - τ) ≤
      (∑ x : ι, if τ ≤ ‖v x‖ ^ 2 then ‖v x‖ ^ 2 else 0) ^ 2 := by
    apply max_le
    · exact sq_nonneg _
    · linarith
  calc
    Real.sqrt (max 0 (1 - d ^ 2 - τ))
        ≤ Real.sqrt ((∑ x : ι, if τ ≤ ‖v x‖ ^ 2 then ‖v x‖ ^ 2 else 0) ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = ∑ x : ι, if τ ≤ ‖v x‖ ^ 2 then ‖v x‖ ^ 2 else 0 :=
          Real.sqrt_sq hM_nonneg

/-- Real Frobenius inner product squared norm `∑ x y, ‖A x y‖ ^ 2 = (trace (Aᴴ * A)).re`. -/
private lemma frobSq_eq_re_trace {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) :
    ∑ x : ι, ∑ y : ι, ‖A x y‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  have h : ((∑ x : ι, ∑ y : ι, ‖A x y‖ ^ 2 : ℝ) : ℂ) = Matrix.trace (Aᴴ * A) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, ← star_mul_eq_norm_sq_c]
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← h, Complex.ofReal_re]

private lemma frobSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ (Matrix.trace (Aᴴ * A)).re := by
  rw [← frobSq_eq_re_trace]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _

/-- Frobenius Cauchy-Schwarz: `‖trace (Aᴴ * B)‖ ≤ √(frobSq A) * √(frobSq B)`. -/
private lemma norm_trace_conjTranspose_mul_le {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) :
    ‖Matrix.trace (Aᴴ * B)‖ ≤
      Real.sqrt ((Matrix.trace (Aᴴ * A)).re) * Real.sqrt ((Matrix.trace (Bᴴ * B)).re) := by
  let vA : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι => A p.1 p.2)
  let vB : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι => B p.1 p.2)
  have hinner : ⟪vA, vB⟫_ℂ = Matrix.trace (Aᴴ * B) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [vA, vB, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  have hnormA : ‖vA‖ = Real.sqrt ((Matrix.trace (Aᴴ * A)).re) := by
    rw [← frobSq_eq_re_trace]
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  have hnormB : ‖vB‖ = Real.sqrt ((Matrix.trace (Bᴴ * B)).re) := by
    rw [← frobSq_eq_re_trace]
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  rw [← hinner, ← hnormA, ← hnormB]
  exact norm_inner_le_norm vA vB


/-! ### Section 3: General small-block branch via centered mixing -/

/-- General expander-mixing bound for `∑_{x ∈ S, y ∈ T} ‖U₀ x y‖²` from centered mixing. -/
private lemma sum_U_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U₀ : Matrix ι ι ℂ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U₀ i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        lam ^ 2 * ∑ j : ι, v j ^ 2)
    (S T : Finset ι) :
    ∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2 ≤
      (S.card : ℝ) * (T.card : ℝ) / (Fintype.card ι : ℝ) +
        lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  let v : ι → ℝ := fun y => if y ∈ T then 1 else 0
  let w : ι → ℝ := fun x => if x ∈ S then 1 else 0
  have hv_sq : ∑ y : ι, v y ^ 2 = (T.card : ℝ) := by
    have h1 : ∀ y : ι, v y ^ 2 = if y ∈ T then (1 : ℝ) else 0 := fun y => by
      by_cases hy : y ∈ T <;> simp [v, hy]
    simp_rw [h1]; simp
  have hw_sq : ∑ x : ι, w x ^ 2 = (S.card : ℝ) := by
    have h1 : ∀ x : ι, w x ^ 2 = if x ∈ S then (1 : ℝ) else 0 := fun x => by
      by_cases hx : x ∈ S <;> simp [w, hx]
    simp_rw [h1]; simp
  have hdiff : ∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2 -
      (S.card : ℝ) * (T.card : ℝ) / (Fintype.card ι : ℝ) =
      ∑ x : ι, w x * (∑ y : ι, (‖U₀ x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y) := by
    have hinner : ∀ x : ι,
        ∑ y : ι, (‖U₀ x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y =
        (∑ y ∈ T, ‖U₀ x y‖ ^ 2) - (T.card : ℝ) / (Fintype.card ι : ℝ) := by
      intro x
      have h1 : ∀ y : ι, (‖U₀ x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y =
          if y ∈ T then ‖U₀ x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ) else 0 := fun y => by
        by_cases hy : y ∈ T <;> simp [v, hy]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [hinner]
    have houter : ∀ x : ι,
        w x * ((∑ y ∈ T, ‖U₀ x y‖ ^ 2) - (T.card : ℝ) / (Fintype.card ι : ℝ)) =
        if x ∈ S then (∑ y ∈ T, ‖U₀ x y‖ ^ 2) - (T.card : ℝ) / (Fintype.card ι : ℝ) else 0 := by
      intro x; by_cases hx : x ∈ S <;> simp [w, hx]
    simp_rw [houter, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w
    (fun x => ∑ y : ι, (‖U₀ x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y)
  have hsq : (∑ x : ι, w x * (∑ y : ι, (‖U₀ x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y)) ^ 2 ≤
      (lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) ^ 2 := by
    calc (∑ x : ι, w x * (∑ y : ι, (‖U₀ x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y)) ^ 2
        ≤ (∑ x : ι, w x ^ 2) *
            (∑ x : ι, (∑ y : ι, (‖U₀ x y‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v y) ^ 2) := hcs
      _ ≤ (∑ x : ι, w x ^ 2) * (lam ^ 2 * ∑ y : ι, v y ^ 2) :=
          mul_le_mul_of_nonneg_left (hmix v) (Finset.sum_nonneg fun x _ => sq_nonneg _)
      _ = (S.card : ℝ) * (lam ^ 2 * (T.card : ℝ)) := by rw [hw_sq, hv_sq]
      _ = (lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hRHS_nn : 0 ≤ lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by positivity
  rw [← hdiff] at hsq
  nlinarith

/-- General small-block bound: for any unitary `U₀` with centered mixing `lam`,
`a + b ≤ 1 + 2 * √(r / (N * τ²) + lam / τ)`. -/
private lemma small_block_bound_general {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U₀ : Matrix ι ι ℂ) (hU₀ : U₀ᴴ * U₀ = 1)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U₀ i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        lam ^ 2 * ∑ j : ι, v j ^ 2)
    (B C : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (I J : Finset ι) (hI_ne : I.Nonempty) (hcard : I.card = J.card)
    (hzero_right : ∀ k ∈ I, ∀ l : ι, l ∉ J → (Bᴴ * C) k l = 0)
    (hzero_left : ∀ k : ι, ∀ j ∈ J, k ∉ I → (Bᴴ * C) k j = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    let r : ℝ := (I.card : ℝ)
    let a : ℝ := (∑ k ∈ I, ∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0) / r
    let b : ℝ := (∑ j ∈ J, ∑ y : ι, if τ ≤ ‖(U₀ᴴ * C) y j‖ ^ 2 then ‖(U₀ᴴ * C) y j‖ ^ 2 else 0) / r
    a + b ≤ 1 + 2 * Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ) := by
  intro r a b
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : 0 < r := Nat.cast_pos.mpr hI_ne.card_pos
  have hU : (U₀)ᴴ * U₀ = 1 := hU₀
  have hU_right : U₀ * (U₀)ᴴ = 1 := unitary_mul_conjTranspose (U₀) hU
  let W : Matrix (ι) (ι) ℂ := Bᴴ * C
  have hW : Wᴴ * W = 1 := by
    calc Wᴴ * W = (Cᴴ * B) * (Bᴴ * C) := by
          simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Cᴴ * (B * Bᴴ) * C := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose B hB]; simpa using hC
  have hW_right : W * Wᴴ = 1 := unitary_mul_conjTranspose W hW
  -- Common block projection `R = B_I B_Iᴴ = C_J C_Jᴴ`
  let R : Matrix (ι) (ι) ℂ := fun x y => ∑ k ∈ I, B x k * star (B y k)
  have hR_eq_C : ∀ x y : ι, R x y = ∑ j ∈ J, C x j * star (C y j) := by
    intro x y
    have hCj : ∀ z : ι, ∀ j ∈ J, C z j = ∑ k ∈ I, B z k * W k j := by
      intro z j hj
      have hBW : B * W = C := by
        calc B * W = B * (Bᴴ * C) := rfl
          _ = (B * Bᴴ) * C := by rw [Matrix.mul_assoc]
          _ = C := by rw [unitary_mul_conjTranspose B hB, Matrix.one_mul]
      rw [← hBW, Matrix.mul_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ I) fun k _ hk => ?_
      simp [W, hzero_left k j hj hk]
    have hstep : ∑ j ∈ J, C x j * star (C y j) =
        ∑ k ∈ I, ∑ k' ∈ I, B x k * star (B y k') * (∑ j ∈ J, W k j * star (W k' j)) := by
      have h1 : ∀ j ∈ J, C x j * star (C y j) =
          ∑ k ∈ I, ∑ k' ∈ I, B x k * star (B y k') * (W k j * star (W k' j)) := by
        intro j hj
        rw [hCj x j hj, hCj y j hj, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [star_mul]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [← Finset.mul_sum]
    rw [hstep]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hinner : ∀ k' ∈ I, ∑ j ∈ J, W k j * star (W k' j) = if k = k' then 1 else 0 := by
      intro k' _
      have hfull : ∑ j ∈ J, W k j * star (W k' j) = (W * Wᴴ) k k' := by
        rw [Matrix.mul_apply]
        refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_
        simp [W, hzero_right k hk j hj]
      rw [hfull, hW_right, Matrix.one_apply]
    have hterm : ∀ k' ∈ I, B x k * star (B y k') * (∑ j ∈ J, W k j * star (W k' j)) =
        if k' = k then B x k * star (B y k') else 0 := by
      intro k' hk'
      rw [hinner k' hk']
      by_cases hkk' : k' = k <;> simp [hkk', Ne.symm]
    rw [Finset.sum_congr rfl hterm]
    simp [hk]
  have hR_herm : Rᴴ = R := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    dsimp [R]
    simp [mul_comm]
  have hR_idem : R * R = R := by
    ext x y
    rw [Matrix.mul_apply]
    dsimp [R]
    change ∑ z : ι, (∑ k ∈ I, B x k * star (B z k)) * (∑ k' ∈ I, B z k' * star (B y k')) =
      ∑ k ∈ I, B x k * star (B y k)
    have h1 : ∀ z : ι, (∑ k ∈ I, B x k * star (B z k)) * (∑ k' ∈ I, B z k' * star (B y k')) =
        ∑ k ∈ I, ∑ k' ∈ I, B x k * star (B y k') * (star (B z k) * B z k') := by
      intro z
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => by ring
    rw [Finset.sum_congr rfl fun z _ => h1 z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ k' ∈ I, ∑ z : ι, B x k * star (B y k') * (star (B z k) * B z k') =
        if k' = k then B x k * star (B y k') else 0 := by
      intro k' _
      rw [← Finset.mul_sum]
      have hBkk' : ∑ z : ι, star (B z k) * B z k' = (Bᴴ * B) k k' := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => by rw [Matrix.conjTranspose_apply]
      rw [hBkk', hB, Matrix.one_apply]
      by_cases hkk' : k' = k
      · subst hkk'; simp
      · have hne : k ≠ k' := Ne.symm hkk'; simp [hkk', hne]
    rw [Finset.sum_congr rfl hinner]
    simp [hk]
  have hR_trace : Matrix.trace R = (r : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag]
    dsimp [R]
    rw [Finset.sum_comm]
    change ∑ k ∈ I, ∑ x : ι, B x k * star (B x k) = (r : ℂ)
    have ht : ∀ k ∈ I, ∑ x : ι, B x k * star (B x k) = 1 := by
      intro k _
      have h := sum_norm_sq_col_unitary B hB k
      have hc : ((∑ x : ι, ‖B x k‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
      rw [Complex.ofReal_sum] at hc
      have h1 : ∑ x : ι, B x k * star (B x k) = ∑ x : ι, ((‖B x k‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun x _ => mul_star_eq_norm_sq_c (B x k)
      exact h1.trans hc
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [r]
  -- Heavy support unions `S, T`
  let S : Finset (ι) := Finset.univ.filter (fun x => ∃ k ∈ I, τ ≤ ‖B x k‖ ^ 2)
  let T : Finset (ι) := Finset.univ.filter (fun y => ∃ j ∈ J, τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2)
  have hS_card : (S.card : ℝ) ≤ r / τ := by
    rw [le_div_iff₀ hτ]
    calc
      (S.card : ℝ) * τ = ∑ _x ∈ S, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, ∑ k ∈ I, ‖B x k‖ ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            obtain ⟨k, hk, hτk⟩ := (Finset.mem_filter.mp hx).2
            exact le_trans hτk (Finset.single_le_sum (fun k' _ => sq_nonneg ‖B x k'‖) hk)
      _ ≤ ∑ x : ι, ∑ k ∈ I, ‖B x k‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun k _ => sq_nonneg _
      _ = ∑ k ∈ I, ∑ x : ι, ‖B x k‖ ^ 2 := Finset.sum_comm
      _ = ∑ _k ∈ I, (1 : ℝ) := Finset.sum_congr rfl fun k _ => sum_norm_sq_col_unitary B hB k
      _ = r := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hT_card : (T.card : ℝ) ≤ r / τ := by
    have hUC : ((U₀)ᴴ * C)ᴴ * ((U₀)ᴴ * C) = 1 := by
      calc ((U₀)ᴴ * C)ᴴ * ((U₀)ᴴ * C) = (Cᴴ * U₀) * ((U₀)ᴴ * C) := by
            simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = Cᴴ * (U₀ * (U₀)ᴴ) * C := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU_right]; simpa using hC
    rw [le_div_iff₀ hτ]
    calc
      (T.card : ℝ) * τ = ∑ _y ∈ T, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T, ∑ j ∈ J, ‖((U₀)ᴴ * C) y j‖ ^ 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            obtain ⟨j, hj, hτj⟩ := (Finset.mem_filter.mp hy).2
            exact le_trans hτj (Finset.single_le_sum (fun j' _ => sq_nonneg ‖((U₀)ᴴ * C) y j'‖) hj)
      _ ≤ ∑ y : ι, ∑ j ∈ J, ‖((U₀)ᴴ * C) y j‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun y => Finset.sum_nonneg fun j _ => sq_nonneg _
      _ = ∑ j ∈ J, ∑ y : ι, ‖((U₀)ᴴ * C) y j‖ ^ 2 := Finset.sum_comm
      _ = ∑ _j ∈ J, (1 : ℝ) :=
            Finset.sum_congr rfl fun j _ => sum_norm_sq_col_unitary ((U₀)ᴴ * C) hUC j
      _ = r := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hcard]
  -- Orthogonal projections `P_S` and `Q_T = U D_T Uᴴ`
  let P_S : Matrix (ι) (ι) ℂ := fun x y => if x = y ∧ x ∈ S then 1 else 0
  let D_T : Matrix (ι) (ι) ℂ := fun x y => if x = y ∧ x ∈ T then 1 else 0
  let Q_T : Matrix (ι) (ι) ℂ := U₀ * D_T * (U₀)ᴴ
  have hP_herm : P_Sᴴ = P_S := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    dsimp [P_S]
    by_cases hxy : x = y
    · subst hxy; split_ifs <;> simp
    · simp [hxy, Ne.symm hxy]
  have hP_idem : P_S * P_S = P_S := by
    ext x y
    rw [Matrix.mul_apply]
    dsimp [P_S]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; split_ifs <;> simp
      · simp [hxy]
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hD_herm : D_Tᴴ = D_T := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    dsimp [D_T]
    by_cases hxy : x = y
    · subst hxy; split_ifs <;> simp
    · simp [hxy, Ne.symm hxy]
  have hD_idem : D_T * D_T = D_T := by
    ext x y
    rw [Matrix.mul_apply]
    dsimp [D_T]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; split_ifs <;> simp
      · simp [hxy]
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hQ_herm : Q_Tᴴ = Q_T := by
    simp [Q_T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm,
      Matrix.mul_assoc]
  have hQ_idem : Q_T * Q_T = Q_T := by
    calc Q_T * Q_T = U₀ * D_T * ((U₀)ᴴ * U₀) * D_T * (U₀)ᴴ := by simp [Q_T, Matrix.mul_assoc]
      _ = U₀ * (D_T * D_T) * (U₀)ᴴ := by rw [hU]; simp [Matrix.mul_assoc]
      _ = Q_T := by rw [hD_idem]
  -- Expand `0 ≤ ‖R - (P_S + Q_T) * R‖_F²`
  let Z : Matrix (ι) (ι) ℂ := R - (P_S + Q_T) * R
  have hZ_nonneg : 0 ≤ (Matrix.trace (Zᴴ * Z)).re := frobSq_nonneg Z
  have hZ_expand : Matrix.trace (Zᴴ * Z) =
      Matrix.trace R - Matrix.trace (R * P_S) - Matrix.trace (R * Q_T) +
        Matrix.trace (R * P_S * Q_T) + Matrix.trace (R * Q_T * P_S) := by
    have hZh : Zᴴ = R - R * (P_S + Q_T) := by
      simp [Z, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
        hR_herm, hP_herm, hQ_herm]
    have hmul : Zᴴ * Z =
        R - R * P_S * R - R * Q_T * R + R * P_S * Q_T * R + R * Q_T * P_S * R := by
      rw [hZh]
      calc (R - R * (P_S + Q_T)) * (R - (P_S + Q_T) * R)
          = R * R - R * (P_S + Q_T) * R - R * (P_S + Q_T) * R +
              R * (P_S + Q_T) * ((P_S + Q_T) * R) := by noncomm_ring
        _ = R - 2 • (R * P_S * R) - 2 • (R * Q_T * R) +
              R * ((P_S * P_S + P_S * Q_T + Q_T * P_S + Q_T * Q_T) * R) := by
            rw [hR_idem]; noncomm_ring
        _ = R - R * P_S * R - R * Q_T * R + R * P_S * Q_T * R + R * Q_T * P_S * R := by
            rw [hP_idem, hQ_idem]; noncomm_ring
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have ht1 : Matrix.trace (R * P_S * R) = Matrix.trace (R * P_S) := by
      rw [Matrix.trace_mul_comm (R * P_S) R, ← Matrix.mul_assoc, hR_idem]
    have ht2 : Matrix.trace (R * Q_T * R) = Matrix.trace (R * Q_T) := by
      rw [Matrix.trace_mul_comm (R * Q_T) R, ← Matrix.mul_assoc, hR_idem]
    have ht3 : Matrix.trace (R * P_S * Q_T * R) = Matrix.trace (R * P_S * Q_T) := by
      rw [Matrix.trace_mul_comm (R * P_S * Q_T) R]
      have hassoc : R * (R * P_S * Q_T) = (R * R) * P_S * Q_T := by simp only [Matrix.mul_assoc]
      rw [hassoc, hR_idem]
    have ht4 : Matrix.trace (R * Q_T * P_S * R) = Matrix.trace (R * Q_T * P_S) := by
      rw [Matrix.trace_mul_comm (R * Q_T * P_S) R]
      have hassoc : R * (R * Q_T * P_S) = (R * R) * Q_T * P_S := by simp only [Matrix.mul_assoc]
      rw [hassoc, hR_idem]
    rw [ht1, ht2, ht3, ht4]
  -- Lower bounds on `Re tr(R * P_S)` and `Re tr(R * Q_T)`
  have htr_RP : r * a ≤ (Matrix.trace (R * P_S)).re := by
    have hra : r * a = ∑ k ∈ I, ∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 := by
      dsimp [a]; field_simp [ne_of_gt hr_pos]
    have htr_eq : Matrix.trace (R * P_S) = ((∑ x ∈ S, ∑ k ∈ I, ‖B x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply]
      have hterm : ∀ x : ι, (∑ z : ι, R x z * P_S z x) =
          if x ∈ S then R x x else 0 := by
        intro x
        rw [Finset.sum_eq_single x]
        · dsimp [P_S]; by_cases hx : x ∈ S <;> simp [hx]
        · intro z _ hzx; dsimp [P_S]; simp [hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_sum]
      dsimp [R]
      refine Finset.sum_congr rfl fun k _ => mul_star_eq_norm_sq_c (B x k)
    rw [hra, htr_eq, Complex.ofReal_re, Finset.sum_comm (s := S) (t := I)]
    refine Finset.sum_le_sum fun k hk => ?_
    calc
      (∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0)
          ≤ ∑ x : ι, if x ∈ S then ‖B x k‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨k, hk, h1⟩
            · exact sq_nonneg _
            · exact le_rfl
      _ = ∑ x ∈ S, ‖B x k‖ ^ 2 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have htr_RQ : r * b ≤ (Matrix.trace (R * Q_T)).re := by
    have hrb : r * b = ∑ j ∈ J, ∑ y : ι,
        if τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 then ‖((U₀)ᴴ * C) y j‖ ^ 2 else 0 := by
      dsimp [b]; field_simp [ne_of_gt hr_pos]
    have htr_eq : Matrix.trace (R * Q_T) =
        ((∑ y ∈ T, ∑ j ∈ J, ‖((U₀)ᴴ * C) y j‖ ^ 2 : ℝ) : ℂ) := by
      have hcyc : Matrix.trace (R * Q_T) = Matrix.trace (((U₀)ᴴ * R * U₀) * D_T) := by
        dsimp [Q_T]
        rw [← Matrix.mul_assoc R (U₀ * D_T) (U₀)ᴴ, Matrix.trace_mul_comm (R * (U₀ * D_T)) (U₀)ᴴ]
        simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.trace]
      simp only [Matrix.diag]
      have hterm : ∀ y : ι,
          (∑ z : ι, ((U₀)ᴴ * R * U₀) y z * D_T z y) =
            if y ∈ T then ((U₀)ᴴ * R * U₀) y y else 0 := by
        intro y
        rw [Finset.sum_eq_single y]
        · dsimp [D_T]; by_cases hy : y ∈ T <;> simp [hy]
        · intro z _ hzy; dsimp [D_T]; simp [hzy]
        · intro h; exact absurd (Finset.mem_univ y) h
      have hsum_y : ∑ y : ι, (((U₀)ᴴ * R * U₀) * D_T) y y =
          ∑ y : ι, if y ∈ T then ((U₀)ᴴ * R * U₀) y y else 0 :=
        Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_apply]; exact hterm y
      rw [hsum_y, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.ofReal_sum]
      -- Compute `((U₀)ᴴ * R * U₀) y y = ∑ j ∈ J, ‖((U₀)ᴴ * C) y j‖ ^ 2`
      have hdiag : ((U₀)ᴴ * R * U₀) y y = ∑ j ∈ J, ((‖((U₀)ᴴ * C) y j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, hR_eq_C]
        have h1 : ∀ z : ι, (∑ x : ι, star (U₀ x y) * ∑ j ∈ J, C x j * star (C z j)) * U₀ z y =
            ∑ j ∈ J, (∑ x : ι, star (U₀ x y) * C x j) * (star (C z j) * U₀ z y) := by
          intro z
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← mul_star_eq_norm_sq_c]
        congr 1
        rw [star_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [star_mul, star_star, mul_comm]
      exact hdiag
    rw [hrb, htr_eq, Complex.ofReal_re, Finset.sum_comm (s := T) (t := J)]
    refine Finset.sum_le_sum fun j hj => ?_
    calc
      (∑ y : ι, if τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 then ‖((U₀)ᴴ * C) y j‖ ^ 2 else 0)
          ≤ ∑ y : ι, if y ∈ T then ‖((U₀)ᴴ * C) y j‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j, hj, h1⟩
            · exact sq_nonneg _
            · exact le_rfl
      _ = ∑ y ∈ T, ‖((U₀)ᴴ * C) y j‖ ^ 2 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Cross term `Re tr(R P_S Q_T) = Re tr(R Q_T P_S) ≤ √r * √(frobSq (P_S Q_T))`
  have hcross_conj : Matrix.trace (R * Q_T * P_S) = star (Matrix.trace (R * P_S * Q_T)) := by
    have h1 : (R * P_S * Q_T)ᴴ = Q_T * P_S * R := by
      simp [Matrix.conjTranspose_mul, hR_herm, hP_herm, hQ_herm, Matrix.mul_assoc]
    have h2 : Matrix.trace (Q_T * P_S * R) = Matrix.trace (R * Q_T * P_S) := by
      rw [Matrix.trace_mul_comm (Q_T * P_S) R]
      simp only [Matrix.mul_assoc]
    rw [← h2, ← h1]
    simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum]
  have hPQ_frob : (Matrix.trace ((P_S * Q_T)ᴴ * (P_S * Q_T))).re =
      ∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2 := by
    have h1 : (P_S * Q_T)ᴴ * (P_S * Q_T) = Q_T * P_S * Q_T := by
      calc (P_S * Q_T)ᴴ * (P_S * Q_T) = (Q_T * P_S) * (P_S * Q_T) := by
            rw [Matrix.conjTranspose_mul, hP_herm, hQ_herm]
        _ = Q_T * (P_S * P_S) * Q_T := by simp only [Matrix.mul_assoc]
        _ = Q_T * P_S * Q_T := by rw [hP_idem]
    have h2 : Matrix.trace (Q_T * P_S * Q_T) = Matrix.trace (P_S * Q_T) := by
      rw [Matrix.trace_mul_comm (Q_T * P_S) Q_T, ← Matrix.mul_assoc, hQ_idem,
        Matrix.trace_mul_comm Q_T P_S]
    rw [h1, h2]
    have htr_PQ : Matrix.trace (P_S * Q_T) = ((∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply]
      have ht : ∀ x : ι, (∑ z : ι, P_S x z * Q_T z x) =
          if x ∈ S then Q_T x x else 0 := by
        intro x
        rw [Finset.sum_eq_single x]
        · dsimp [P_S]; by_cases hx : x ∈ S <;> simp [hx]
        · intro z _ hzx; dsimp [P_S]; simp [Ne.symm hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [ht, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_sum]
      have hQxx : Q_T x x = ∑ y ∈ T, ((‖U₀ x y‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [Q_T]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hinner : ∀ z : ι,
            (∑ y : ι, U₀ x y * D_T y z) * star (U₀ x z) =
              if z ∈ T then ((‖U₀ x z‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro z
          rw [Finset.sum_eq_single z]
          · dsimp [D_T]
            by_cases hz : z ∈ T
            · simp only [hz, and_self, ↓reduceIte, mul_one]
              exact mul_star_eq_norm_sq_c (U₀ x z)
            · simp [hz]
          · intro y _ hyz; dsimp [D_T]; simp [hyz]
          · intro h; exact absurd (Finset.mem_univ z) h
        simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hQxx
    rw [htr_PQ, Complex.ofReal_re]
  have hcross_le : (Matrix.trace (R * P_S * Q_T)).re ≤
      Real.sqrt r * Real.sqrt (∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2) := by
    have hcs := norm_trace_conjTranspose_mul_le R (P_S * Q_T)
    rw [hR_herm, hR_idem, hR_trace, Complex.ofReal_re, hPQ_frob] at hcs
    have hassoc : R * P_S * Q_T = R * (P_S * Q_T) := Matrix.mul_assoc R P_S Q_T
    rw [hassoc]
    exact le_trans (Complex.re_le_norm _) hcs
  have hre_expand : (Matrix.trace (Zᴴ * Z)).re =
      r - (Matrix.trace (R * P_S)).re - (Matrix.trace (R * Q_T)).re +
        2 * (Matrix.trace (R * P_S * Q_T)).re := by
    rw [hZ_expand, Complex.add_re, Complex.add_re, Complex.sub_re, Complex.sub_re,
      hR_trace, Complex.ofReal_re, hcross_conj, Complex.star_def, Complex.conj_re]
    ring
  have hrab : r * (a + b) ≤ r + 2 * Real.sqrt r * Real.sqrt (∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2) := by
    linarith
  have hST_bound : ∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2 ≤
      r * (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ) := by
    have hmix' := sum_U_sub_le U₀ lam hlam hmix S T
    have hST_prod : (S.card : ℝ) * (T.card : ℝ) ≤ (r / τ) ^ 2 := by
      have h1 := mul_le_mul hS_card hT_card (Nat.cast_nonneg _) (div_nonneg hr_pos.le hτ.le)
      nlinarith
    have hsqrt_ST : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ r / τ := by
      calc Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
          ≤ Real.sqrt ((r / τ) ^ 2) := Real.sqrt_le_sqrt hST_prod
        _ = r / τ := Real.sqrt_sq (div_nonneg hr_pos.le hτ.le)
    have hterm1 : (S.card : ℝ) * (T.card : ℝ) / (Fintype.card ι : ℝ) ≤
        r * (r / ((Fintype.card ι : ℝ) * τ ^ 2)) := by
      calc (S.card : ℝ) * (T.card : ℝ) / (Fintype.card ι : ℝ)
          ≤ (r / τ) ^ 2 / (Fintype.card ι : ℝ) :=
            div_le_div_of_nonneg_right hST_prod hN_pos.le
        _ = r * (r / ((Fintype.card ι : ℝ) * τ ^ 2)) := by ring
    have hterm2 : lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ r * (lam / τ) := by
      calc lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
          ≤ lam * (r / τ) := mul_le_mul_of_nonneg_left hsqrt_ST hlam
        _ = r * (lam / τ) := by ring
    linarith
  have hsqrt_le : Real.sqrt (∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2) ≤
      Real.sqrt r * Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ) := by
    rw [← Real.sqrt_mul hr_pos.le]
    exact Real.sqrt_le_sqrt hST_bound
  have hprod_le : 2 * Real.sqrt r * Real.sqrt (∑ x ∈ S, ∑ y ∈ T, ‖U₀ x y‖ ^ 2) ≤
      r * (2 * Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ)) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg zero_le_two (Real.sqrt_nonneg r))
    have h2 : 2 * Real.sqrt r * (Real.sqrt r *
        Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ)) =
        r * (2 * Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ)) := by
      calc 2 * Real.sqrt r * (Real.sqrt r *
            Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ))
          = 2 * (Real.sqrt r * Real.sqrt r) *
            Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ) := by ring
        _ = 2 * r * Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ) := by
            rw [Real.mul_self_sqrt hr_pos.le]
        _ = r * (2 * Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ)) := by ring
    linarith
  have hfinal : r * (a + b) ≤
      r * (1 + 2 * Real.sqrt (r / ((Fintype.card ι : ℝ) * τ ^ 2) + lam / τ)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal hr_pos

/-! ### Section 4: General large-block branch via column `ℓ¹` bound -/

/-- General large-block bound: for any unitary `U₀` with column `ℓ¹` bound `L`,
`a + b ≤ 1 + 2 * L / (τ * √r)`. -/
private lemma large_block_bound_general {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U₀ : Matrix ι ι ℂ) (hU₀ : U₀ᴴ * U₀ = 1)
    (L : ℝ) (hL : 0 ≤ L) (hcol : ∀ y : ι, ∑ x : ι, ‖U₀ x y‖ ≤ L)
    (B C : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (I J : Finset ι) (hI_ne : I.Nonempty) (hcard : I.card = J.card)
    (hflat : ∀ k ∈ I, ∀ j ∈ J, ‖(Bᴴ * C) k j‖ ^ 2 = 1 / (I.card : ℝ))
    (hzero_right : ∀ k ∈ I, ∀ l : ι, l ∉ J → (Bᴴ * C) k l = 0)
    (_hzero_left : ∀ k : ι, ∀ j ∈ J, k ∉ I → (Bᴴ * C) k j = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    let r : ℝ := (I.card : ℝ)
    let a : ℝ := (∑ k ∈ I, ∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0) / r
    let b : ℝ := (∑ j ∈ J, ∑ y : ι, if τ ≤ ‖(U₀ᴴ * C) y j‖ ^ 2 then ‖(U₀ᴴ * C) y j‖ ^ 2 else 0) / r
    a + b ≤ 1 + 2 * L / (τ * Real.sqrt r) := by
  intro r a b
  have hr_pos : 0 < r := Nat.cast_pos.mpr hI_ne.card_pos
  have hU : U₀ᴴ * U₀ = 1 := hU₀
  have hU_right : U₀ * (U₀)ᴴ = 1 := unitary_mul_conjTranspose (U₀) hU
  let W : Matrix (ι) (ι) ℂ := Bᴴ * C
  have hW : Wᴴ * W = 1 := by
    calc Wᴴ * W = (Cᴴ * B) * (Bᴴ * C) := by
          simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Cᴴ * (B * Bᴴ) * C := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose B hB]; simpa using hC
  have hW_right : W * Wᴴ = 1 := unitary_mul_conjTranspose W hW
  -- Heavy truncated matrices `X`, `Y`, `C_J`, and flat block unitary `H`
  let X : Matrix (ι) (ι) ℂ := fun x k => if k ∈ I ∧ τ ≤ ‖B x k‖ ^ 2 then B x k else 0
  let Y : Matrix (ι) (ι) ℂ := fun y j =>
    if j ∈ J ∧ τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 then ((U₀)ᴴ * C) y j else 0
  let C_J : Matrix (ι) (ι) ℂ := fun x j => if j ∈ J then C x j else 0
  let H : Matrix (ι) (ι) ℂ := fun k j => if k ∈ I ∧ j ∈ J then W k j else 0
  let UY : Matrix (ι) (ι) ℂ := U₀ * Y
  let XH : Matrix (ι) (ι) ℂ := X * H
  -- Frobenius norm identities
  have hCJ_frob : Matrix.trace (C_Jᴴ * C_J) = (r : ℂ) := by
    have h := frobSq_eq_re_trace C_J
    have h1 : Matrix.trace (C_Jᴴ * C_J) = ((∑ x : ι, ∑ j : ι, ‖C_J x j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, ← star_mul_eq_norm_sq_c]
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ j : ι, ∑ x : ι, ‖C_J x j‖ ^ 2 = r := by
      have ht : ∀ j : ι, ∑ x : ι, ‖C_J x j‖ ^ 2 = if j ∈ J then 1 else 0 := by
        intro j
        by_cases hj : j ∈ J
        · simp [C_J, hj, sum_norm_sq_col_unitary C hC j]
        · simp [C_J, hj]
      simp_rw [ht, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← hcard]
      rfl
    rw [h2]
  have hXH_frob : Matrix.trace (XHᴴ * XH) = ((r * a : ℝ) : ℂ) := by
    let P_I : Matrix (ι) (ι) ℂ := fun k k' => if k = k' ∧ k ∈ I then 1 else 0
    have hHH : H * Hᴴ = P_I := by
      ext k k'
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      dsimp [H, P_I]
      change ∑ j : ι, (if k ∈ I ∧ j ∈ J then W k j else 0) *
          star (if k' ∈ I ∧ j ∈ J then W k' j else 0) =
        if k = k' ∧ k ∈ I then 1 else 0
      by_cases hk : k ∈ I
      · by_cases hk' : k' ∈ I
        · have hsub : ∑ j : ι, (if k ∈ I ∧ j ∈ J then W k j else 0) *
              star (if k' ∈ I ∧ j ∈ J then W k' j else 0) = (W * Wᴴ) k k' := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∈ J
            · simp [hk, hk', hj, Matrix.conjTranspose_apply]
            · simp [hj, W, hzero_right k hk j hj]
          rw [hsub, hW_right, Matrix.one_apply]
          by_cases hkk' : k = k' <;> simp [hkk', hk, hk']
        · have hzero : ∑ j : ι, (if k ∈ I ∧ j ∈ J then W k j else 0) *
              star (if k' ∈ I ∧ j ∈ J then W k' j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => by simp [hk']
          rw [hzero]
          have hne : k ≠ k' := fun h => hk' (h ▸ hk)
          simp [hne]
      · have hzero : ∑ j : ι, (if k ∈ I ∧ j ∈ J then W k j else 0) *
            star (if k' ∈ I ∧ j ∈ J then W k' j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => by simp [hk]
        rw [hzero]
        simp [hk]
    have htr : Matrix.trace (XHᴴ * XH) = Matrix.trace (Xᴴ * X) := by
      have hX_mul : P_I * (Xᴴ * X) = Xᴴ * X := by
        ext k k'
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single k]
        · dsimp [P_I]
          by_cases hk : k ∈ I
          · simp [hk]
          · simp only [hk, and_false, ↓reduceIte, zero_mul]
            symm
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [Matrix.conjTranspose_apply]
            dsimp [X]
            simp [hk]
        · intro z _ hzk; dsimp [P_I]; simp [Ne.symm hzk]
        · intro h; exact absurd (Finset.mem_univ k) h
      calc Matrix.trace (XHᴴ * XH)
          = Matrix.trace ((Hᴴ * Xᴴ) * (X * H)) := by dsimp [XH]; rw [Matrix.conjTranspose_mul]
        _ = Matrix.trace (H * ((Hᴴ * Xᴴ) * X)) := by
              rw [← Matrix.mul_assoc (Hᴴ * Xᴴ) X H, Matrix.trace_mul_comm ((Hᴴ * Xᴴ) * X) H]
        _ = Matrix.trace ((H * Hᴴ) * (Xᴴ * X)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Xᴴ * X) := by rw [hHH, hX_mul]
    rw [htr]
    have hra : r * a = ∑ k ∈ I, ∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 := by
      dsimp [a]; field_simp [ne_of_gt hr_pos]
    have h1 : Matrix.trace (Xᴴ * X) = ((∑ x : ι, ∑ k : ι, ‖X x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, ← star_mul_eq_norm_sq_c]
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, hra, Finset.sum_comm]
    congr 1
    have ht : ∀ k : ι, ∑ x : ι, ‖X x k‖ ^ 2 =
        if k ∈ I then ∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 else 0 := by
      intro k
      by_cases hk : k ∈ I
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hτx : τ ≤ ‖B x k‖ ^ 2 <;> simp [X, hk, hτx]
      · simp [X, hk]
    simp_rw [ht, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hUY_frob : Matrix.trace (UYᴴ * UY) = ((r * b : ℝ) : ℂ) := by
    have htr : Matrix.trace (UYᴴ * UY) = Matrix.trace (Yᴴ * Y) := by
      dsimp [UY]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U₀)ᴴ (U₀), hU,
        Matrix.one_mul]
    rw [htr]
    have hrb : r * b = ∑ j ∈ J, ∑ y : ι,
        if τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 then ‖((U₀)ᴴ * C) y j‖ ^ 2 else 0 := by
      dsimp [b]; field_simp [ne_of_gt hr_pos]
    have h1 : Matrix.trace (Yᴴ * Y) = ((∑ y : ι, ∑ j : ι, ‖Y y j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, ← star_mul_eq_norm_sq_c]
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, hrb, Finset.sum_comm]
    congr 1
    have ht : ∀ j : ι, ∑ y : ι, ‖Y y j‖ ^ 2 =
        if j ∈ J then ∑ y : ι,
          if τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 then ‖((U₀)ᴴ * C) y j‖ ^ 2 else 0 else 0 := by
      intro j
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hτy : τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 <;> simp [Y, hj, hτy]
      · simp [Y, hj]
    simp_rw [ht, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hCJ_XH : Matrix.trace (C_Jᴴ * XH) = ((r * a : ℝ) : ℂ) := by
    have h1 : Matrix.trace (C_Jᴴ * XH) = Matrix.trace ((H * C_Jᴴ) * X) := by
      dsimp [XH]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (C_Jᴴ * X) H, Matrix.mul_assoc]
    rw [h1]
    have hHCJ : ∀ k ∈ I, ∀ x : ι, (H * C_Jᴴ) k x = star (B x k) := by
      intro k hk x
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      dsimp [H, C_J]
      change ∑ j : ι, (if k ∈ I ∧ j ∈ J then W k j else 0) *
          star (if j ∈ J then C x j else 0) = star (B x k)
      have hsum : ∑ j : ι, (if k ∈ I ∧ j ∈ J then W k j else 0) *
          star (if j ∈ J then C x j else 0) = (W * Cᴴ) k x := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J
        · simp [hk, hj, Matrix.conjTranspose_apply]
        · simp [hj, W, hzero_right k hk j hj]
      rw [hsum]
      have hWC : W * Cᴴ = Bᴴ := by
        calc W * Cᴴ = (Bᴴ * C) * Cᴴ := rfl
          _ = Bᴴ * (C * Cᴴ) := by rw [Matrix.mul_assoc]
          _ = Bᴴ := by rw [unitary_mul_conjTranspose C hC, Matrix.mul_one]
      rw [hWC, Matrix.conjTranspose_apply]
    have hra : r * a = ∑ k ∈ I, ∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 := by
      dsimp [a]; field_simp [ne_of_gt hr_pos]
    rw [hra, Complex.ofReal_sum]
    have ht : ∀ k : ι, ∑ x : ι, (H * C_Jᴴ) k x * X x k =
        if k ∈ I then ((∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 : ℝ) : ℂ) else 0 := by
      intro k
      by_cases hk : k ∈ I
      · simp only [hk, ↓reduceIte, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hHCJ k hk x]
        by_cases hτx : τ ≤ ‖B x k‖ ^ 2
        · dsimp [X]; simp only [hk, hτx, and_self, ↓reduceIte]; exact star_mul_eq_norm_sq_c (B x k)
        · dsimp [X]; simp [hk, hτx]
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        dsimp [X]; simp [hk]
    rw [Matrix.trace]
    simp only [Matrix.diag]
    have hsum_k : ∑ k : ι, (H * C_Jᴴ * X) k k =
        ∑ k : ι, if k ∈ I then ((∑ x : ι, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 : ℝ) : ℂ) else 0 :=
      Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply]; exact ht k
    rw [hsum_k, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hCJ_UY : Matrix.trace (C_Jᴴ * UY) = ((r * b : ℝ) : ℂ) := by
    have h1 : Matrix.trace (C_Jᴴ * UY) = Matrix.trace ((((U₀)ᴴ * C_J)ᴴ) * Y) := by
      dsimp [UY]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1]
    have hrb : r * b = ∑ j ∈ J, ∑ y : ι,
        if τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 then ‖((U₀)ᴴ * C) y j‖ ^ 2 else 0 := by
      dsimp [b]; field_simp [ne_of_gt hr_pos]
    rw [hrb, Complex.ofReal_sum]
    have ht : ∀ j : ι, ∑ y : ι, star (((U₀)ᴴ * C_J) y j) * Y y j =
        if j ∈ J then ((∑ y : ι,
          if τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 then ‖((U₀)ᴴ * C) y j‖ ^ 2 else 0 : ℝ) : ℂ) else 0 := by
      intro j
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceIte, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hUCJ : ((U₀)ᴴ * C_J) y j = ((U₀)ᴴ * C) y j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [C_J]; simp [hj]
        rw [hUCJ]
        by_cases hτy : τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2
        · dsimp [Y]; simp only [hj, hτy, and_self, ↓reduceIte]
          exact star_mul_eq_norm_sq_c (((U₀)ᴴ * C) y j)
        · dsimp [Y]; simp [hj, hτy]
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        dsimp [Y]; simp [hj]
    rw [Matrix.trace]
    simp only [Matrix.diag]
    have hsum_j : ∑ j : ι, ((((U₀)ᴴ * C_J)ᴴ) * Y) j j =
        ∑ j : ι, if j ∈ J then ((∑ y : ι,
          if τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 then ‖((U₀)ᴴ * C) y j‖ ^ 2 else 0 : ℝ) : ℂ) else 0 :=
      Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        exact ht j
    rw [hsum_j, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Expand `0 ≤ ‖C_J - XH - UY‖_F²`
  let Z : Matrix (ι) (ι) ℂ := C_J - XH - UY
  have hZ_nonneg : 0 ≤ (Matrix.trace (Zᴴ * Z)).re := frobSq_nonneg Z
  have hconj_tr : ∀ A D : Matrix (ι) (ι) ℂ,
      Matrix.trace (Dᴴ * A) = star (Matrix.trace (Aᴴ * D)) := by
    intro A D
    have h1 : (Aᴴ * D)ᴴ = Dᴴ * A := by
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← h1]
    simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum]
  have hZ_expand : (Matrix.trace (Zᴴ * Z)).re =
      r - r * (a + b) + 2 * (Matrix.trace (XHᴴ * UY)).re := by
    have hmul : Zᴴ * Z =
        C_Jᴴ * C_J + XHᴴ * XH + UYᴴ * UY - C_Jᴴ * XH - XHᴴ * C_J -
          C_Jᴴ * UY - UYᴴ * C_J + XHᴴ * UY + UYᴴ * XH := by
      dsimp [Z]
      simp only [Matrix.conjTranspose_sub]
      noncomm_ring
    rw [hmul]
    simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
    rw [hCJ_frob, hXH_frob, hUY_frob, hconj_tr C_J XH, hconj_tr C_J UY, hconj_tr XH UY,
      hCJ_XH, hCJ_UY]
    simp only [Complex.ofReal_re, Complex.star_def, Complex.conj_re]
    ring
  -- Bound `‖trace (XHᴴ * UY)‖ ≤ √r * q / τ`
  have hXH_entry : ∀ x : ι, ∀ j ∈ J, ‖XH x j‖ ≤ 1 / (Real.sqrt r * Real.sqrt τ) := by
    intro x j hj
    have hsum_eq' : XH x j = ∑ k ∈ I, X x k * W k j := by
      dsimp [XH]
      rw [Matrix.mul_apply]
      have ht : ∀ k : ι, X x k * H k j =
          if k ∈ I then X x k * W k j else 0 := fun k => by
        dsimp [H]; by_cases hk : k ∈ I <;> simp [hk, hj]
      simp_rw [ht, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_eq']
    have hW_norm : ∀ k ∈ I, ‖W k j‖ = 1 / Real.sqrt r := by
      intro k hk
      have hsq := hflat k hk j hj
      have h2 : (1 / Real.sqrt r) ^ 2 = 1 / r := by
        rw [div_pow, one_pow, Real.sq_sqrt hr_pos.le]
      nlinarith [norm_nonneg (W k j), div_nonneg zero_le_one (Real.sqrt_nonneg r), hsq, h2]
    have hX_l1 : ∑ k ∈ I, ‖X x k‖ ≤ 1 / Real.sqrt τ := by
      calc
        ∑ k ∈ I, ‖X x k‖ ≤ ∑ k ∈ I, ‖X x k‖ ^ 2 / Real.sqrt τ := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hτx : τ ≤ ‖B x k‖ ^ 2
          · simp only [X, hk, hτx, and_self, ↓reduceIte]
            have hsqrt_le : Real.sqrt τ ≤ ‖B x k‖ := by
              rw [← Real.sqrt_sq (norm_nonneg (B x k))]
              exact Real.sqrt_le_sqrt hτx
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hτ)]
            nlinarith [norm_nonneg (B x k)]
          · simp [X, hk, hτx]
        _ = (∑ k ∈ I, ‖X x k‖ ^ 2) / Real.sqrt τ := by rw [Finset.sum_div]
        _ ≤ (∑ k : ι, ‖B x k‖ ^ 2) / Real.sqrt τ := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg τ)
          calc ∑ k ∈ I, ‖X x k‖ ^ 2 ≤ ∑ k ∈ I, ‖B x k‖ ^ 2 :=
                Finset.sum_le_sum fun k hk => by
                  by_cases hτx : τ ≤ ‖B x k‖ ^ 2 <;> simp [X, hk, hτx]
            _ ≤ ∑ k : ι, ‖B x k‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
        _ = 1 / Real.sqrt τ := by rw [sum_norm_sq_row_unitary B hB x]
    calc
      ‖∑ k ∈ I, X x k * W k j‖ ≤ ∑ k ∈ I, ‖X x k * W k j‖ := norm_sum_le _ _
      _ = ∑ k ∈ I, ‖X x k‖ * (1 / Real.sqrt r) := by
          refine Finset.sum_congr rfl fun k hk => by rw [norm_mul, hW_norm k hk]
      _ = (∑ k ∈ I, ‖X x k‖) * (1 / Real.sqrt r) := by rw [← Finset.sum_mul]
      _ ≤ (1 / Real.sqrt τ) * (1 / Real.sqrt r) :=
          mul_le_mul_of_nonneg_right hX_l1 (div_nonneg zero_le_one (Real.sqrt_nonneg r))
      _ = 1 / (Real.sqrt r * Real.sqrt τ) := by ring
  have hUY_col_l1 : ∀ j ∈ J, ∑ x : ι, ‖UY x j‖ ≤ L / Real.sqrt τ := by
    intro j hj
    have hUC : ((U₀)ᴴ * C)ᴴ * ((U₀)ᴴ * C) = 1 := by
      calc ((U₀)ᴴ * C)ᴴ * ((U₀)ᴴ * C) = (Cᴴ * U₀) * ((U₀)ᴴ * C) := by
            simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = Cᴴ * (U₀ * (U₀)ᴴ) * C := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU_right]; simpa using hC
    have hY_l1 : ∑ y : ι, ‖Y y j‖ ≤ 1 / Real.sqrt τ := by
      calc
        ∑ y : ι, ‖Y y j‖ ≤ ∑ y : ι, ‖Y y j‖ ^ 2 / Real.sqrt τ := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hτy : τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2
          · simp only [Y, hj, hτy, and_self, ↓reduceIte]
            have hsqrt_le : Real.sqrt τ ≤ ‖((U₀)ᴴ * C) y j‖ := by
              rw [← Real.sqrt_sq (norm_nonneg _)]
              exact Real.sqrt_le_sqrt hτy
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hτ)]
            nlinarith [norm_nonneg (((U₀)ᴴ * C) y j)]
          · simp [Y, hj, hτy]
        _ = (∑ y : ι, ‖Y y j‖ ^ 2) / Real.sqrt τ := by rw [Finset.sum_div]
        _ ≤ (∑ y : ι, ‖((U₀)ᴴ * C) y j‖ ^ 2) / Real.sqrt τ := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg τ)
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hτy : τ ≤ ‖((U₀)ᴴ * C) y j‖ ^ 2 <;> simp [Y, hj, hτy]
        _ = 1 / Real.sqrt τ := by rw [sum_norm_sq_col_unitary ((U₀)ᴴ * C) hUC j]
    calc
      ∑ x : ι, ‖UY x j‖
          ≤ ∑ x : ι, ∑ y : ι, ‖U₀ x y‖ * ‖Y y j‖ := by
            refine Finset.sum_le_sum fun x _ => ?_
            simp only [UY, Matrix.mul_apply]
            calc ‖∑ y : ι, U₀ x y * Y y j‖
                ≤ ∑ y : ι, ‖U₀ x y * Y y j‖ := norm_sum_le _ _
              _ = ∑ y : ι, ‖U₀ x y‖ * ‖Y y j‖ := by
                  refine Finset.sum_congr rfl fun y _ => norm_mul _ _
      _ = ∑ y : ι, (∑ x : ι, ‖U₀ x y‖) * ‖Y y j‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      _ ≤ ∑ y : ι, L * ‖Y y j‖ :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hcol y) (norm_nonneg _)
      _ = L * ∑ y : ι, ‖Y y j‖ := (Finset.mul_sum ..).symm
      _ ≤ L * (1 / Real.sqrt τ) := mul_le_mul_of_nonneg_left hY_l1 hL
      _ = L / Real.sqrt τ := by ring
  have hcross_bound : (Matrix.trace (XHᴴ * UY)).re ≤ r * (L / (τ * Real.sqrt r)) := by
    have hre : (Matrix.trace (XHᴴ * UY)).re ≤ ‖Matrix.trace (XHᴴ * UY)‖ := Complex.re_le_norm _
    have htr_sum : Matrix.trace (XHᴴ * UY) = ∑ j ∈ J, ∑ x : ι, star (XH x j) * UY x j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_
      have hUY0 : ∀ x : ι, UY x j = 0 := fun x => by
        dsimp [UY]
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        dsimp [Y]; simp [hj]
      refine Finset.sum_eq_zero fun x _ => by rw [hUY0 x, mul_zero]
    have hnorm_le : ‖Matrix.trace (XHᴴ * UY)‖ ≤ r * (L / (τ * Real.sqrt r)) := by
      rw [htr_sum]
      calc
        ‖∑ j ∈ J, ∑ x : ι, star (XH x j) * UY x j‖
            ≤ ∑ j ∈ J, ‖∑ x : ι, star (XH x j) * UY x j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ J, ∑ x : ι, ‖XH x j‖ * ‖UY x j‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc ‖∑ x : ι, star (XH x j) * UY x j‖
                ≤ ∑ x : ι, ‖star (XH x j) * UY x j‖ := norm_sum_le _ _
              _ = ∑ x : ι, ‖XH x j‖ * ‖UY x j‖ := by
                  refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
        _ ≤ ∑ j ∈ J, ∑ x : ι, (1 / (Real.sqrt r * Real.sqrt τ)) * ‖UY x j‖ := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (hXH_entry x j hj) (norm_nonneg _)
        _ = ∑ j ∈ J, (1 / (Real.sqrt r * Real.sqrt τ)) * ∑ x : ι, ‖UY x j‖ := by
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
        _ ≤ ∑ _j ∈ J, (1 / (Real.sqrt r * Real.sqrt τ)) * (L / Real.sqrt τ) := by
            refine Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (hUY_col_l1 j hj)
                (div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg τ)))
        _ = r * ((1 / (Real.sqrt r * Real.sqrt τ)) * (L / Real.sqrt τ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← hcard]
        _ = r * (L / (τ * Real.sqrt r)) := by
            congr 1
            rw [div_mul_div_comm, one_mul,
              show Real.sqrt r * Real.sqrt τ * Real.sqrt τ = (Real.sqrt τ) ^ 2 * Real.sqrt r by ring,
              Real.sq_sqrt hτ.le]
    exact le_trans hre hnorm_le
  have hfinal : r * (a + b) ≤ r * (1 + 2 * L / (τ * Real.sqrt r)) := by
    have h1 : r * (a + b) ≤ r + 2 * (r * (L / (τ * Real.sqrt r))) := by linarith
    have h2 : r * (1 + 2 * L / (τ * Real.sqrt r)) =
        r + 2 * (r * (L / (τ * Real.sqrt r))) := by ring
    linarith
  exact le_of_mul_le_mul_left hfinal hr_pos


/-- Universal all-rank lower bound for any unitary `U₀` with centered mixing `lam` and column
`ℓ¹` bound `√N * lam` (`0 < lam ≤ 1`): every commuting MASA pinching pair `(D, G)` satisfies
`repairDist U₀ D G ^ 2 ≥ 3 / 4 - 5 * lam ^ (1/4)`. -/
theorem all_rank_lower_bound_general {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U₀ : Matrix ι ι ℂ) (hU₀ : U₀ᴴ * U₀ = 1)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le1 : lam ≤ 1)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U₀ i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        lam ^ 2 * ∑ j : ι, v j ^ 2)
    (hcol : ∀ j : ι, ∑ i : ι, ‖U₀ i j‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * lam)
    (D G : Matrix ι ι ℂ) (hD : Dᴴ * D = 1) (hG : Gᴴ * G = 1)
    (hcomm : pinchOp D * pinchOp G = pinchOp G * pinchOp D) :
    3 / 4 - 5 * lam ^ ((1 : ℝ) / 4) ≤ repairDist U₀ D G ^ 2 := by
  set τ : ℝ := lam ^ ((1 : ℝ) / 4)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hlam_pos _
  have hτ_le1 : τ ≤ 1 := Real.rpow_le_one hlam_pos.le hlam_le1 (by norm_num)
  have hτ_pow4 : τ ^ 4 = lam := by
    have h1 : τ ^ 4 = τ ^ ((4 : ℝ)) := by norm_cast
    rw [h1, ← Real.rpow_mul hlam_pos.le]
    norm_num
  have hτ_sq_eq : τ ^ 2 = Real.sqrt lam := by
    have hsq : (τ ^ 2) ^ 2 = lam := by
      calc (τ ^ 2) ^ 2 = τ ^ 4 := by ring
        _ = lam := hτ_pow4
    have hnn : 0 ≤ τ ^ 2 := sq_nonneg τ
    rw [← Real.sqrt_sq hnn, hsq]
  set d : ℝ := repairDist U₀ D G
  by_cases htriv : 1 - d ^ 2 - τ ≤ 0
  · linarith
  push_neg at htriv
  have hd1 : ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp D‖ ≤ d := le_max_left _ _
  have hd2 : ‖pinchOp U₀ - pinchOp G‖ ≤ d := le_max_right _ _
  have h1_unit : (1 : Matrix ι ι ℂ)ᴴ * (1 : Matrix ι ι ℂ) = 1 := by simp
  have hUG : (U₀ᴴ * G)ᴴ * (U₀ᴴ * G) = 1 := by
    calc (U₀ᴴ * G)ᴴ * (U₀ᴴ * G) = (Gᴴ * U₀) * (U₀ᴴ * G) := by
          simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Gᴴ * (U₀ * U₀ᴴ) * G := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose U₀ hU₀]; simpa using hG
  obtain ⟨I, J, hi₀_mem, hcard, hflat, hzero_right, hzero_left, _⟩ :=
    HelperMidpoint.per_row_flat_block_decomp D G hD hG hcomm
  let i₀ : ι := Classical.arbitrary ι
  let I₀ : Finset ι := I i₀
  let J₀ : Finset ι := J i₀
  have hI₀_ne : I₀.Nonempty := ⟨i₀, hi₀_mem i₀⟩
  have hcard₀ : I₀.card = J₀.card := hcard i₀
  have hr_pos : (0 : ℝ) < (I₀.card : ℝ) := Nat.cast_pos.mpr hI₀_ne.card_pos
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set r : ℝ := (I₀.card : ℝ)
  set N : ℝ := (Fintype.card ι : ℝ)
  set a : ℝ := (∑ k ∈ I₀, ∑ x : ι, if τ ≤ ‖D x k‖ ^ 2 then ‖D x k‖ ^ 2 else 0) / r
  set b : ℝ := (∑ j ∈ J₀, ∑ y : ι, if τ ≤ ‖(U₀ᴴ * G) y j‖ ^ 2 then ‖(U₀ᴴ * G) y j‖ ^ 2 else 0) / r
  -- Lower bound `a ≥ √(1 - d² - τ)` and `b ≥ √(1 - d² - τ)`
  have ha_ge : Real.sqrt (1 - d ^ 2 - τ) ≤ a := by
    have hsum : ∑ k ∈ I₀, Real.sqrt (1 - d ^ 2 - τ) ≤
        ∑ k ∈ I₀, ∑ x : ι, if τ ≤ ‖D x k‖ ^ 2 then ‖D x k‖ ^ 2 else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hcoll := col_collision_sum_ge_of_opNorm_le (1 : Matrix ι ι ℂ) D h1_unit hD hd1 k
      simp only [Matrix.conjTranspose_one, Matrix.one_mul] at hcoll
      exact (Real.sqrt_le_sqrt (le_max_right _ _)).trans
        (heavy_mass_ge_sqrt (fun x => D x k) (sum_norm_sq_col_unitary D hD k) hτ_pos hcoll)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ hr_pos]
    simpa [r, mul_comm] using hsum
  have hb_ge : Real.sqrt (1 - d ^ 2 - τ) ≤ b := by
    have hsum : ∑ j ∈ J₀, Real.sqrt (1 - d ^ 2 - τ) ≤
        ∑ j ∈ J₀, ∑ y : ι, if τ ≤ ‖(U₀ᴴ * G) y j‖ ^ 2 then ‖(U₀ᴴ * G) y j‖ ^ 2 else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hcoll := col_collision_sum_ge_of_opNorm_le U₀ G hU₀ hG hd2 j
      exact (Real.sqrt_le_sqrt (le_max_right _ _)).trans
        (heavy_mass_ge_sqrt (fun y => (U₀ᴴ * G) y j)
          (sum_norm_sq_col_unitary (U₀ᴴ * G) hUG j) hτ_pos hcoll)
    rw [Finset.sum_const, nsmul_eq_mul, ← hcard₀] at hsum
    rw [le_div_iff₀ hr_pos]
    simpa [r, mul_comm] using hsum
  -- Upper bound `a + b ≤ 1 + 3 * τ` by splitting on `r ≤ N * lam` vs `N * lam ≤ r`
  have hab_le : a + b ≤ 1 + 3 * τ := by
    by_cases hsmall : r ≤ N * lam
    · have hsb := small_block_bound_general U₀ hU₀ lam hlam_pos.le hmix D G hD hG
        I₀ J₀ hI₀_ne hcard₀ (hzero_right i₀) (hzero_left i₀) hτ_pos
      dsimp only at hsb
      have harg : r / (N * τ ^ 2) + lam / τ ≤ 2 * τ ^ 2 := by
        have h1 : r / (N * τ ^ 2) ≤ lam / τ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 : lam / τ ^ 2 = τ ^ 2 := by
          rw [← hτ_pow4]; field_simp [hτ_pos.ne']
        have h3 : lam / τ = τ ^ 3 := by
          rw [← hτ_pow4]; field_simp [hτ_pos.ne']
        have h4 : τ ^ 3 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
        linarith
      have hsqrt_le : Real.sqrt (r / (N * τ ^ 2) + lam / τ) ≤ Real.sqrt 2 * τ := by
        calc Real.sqrt (r / (N * τ ^ 2) + lam / τ)
            ≤ Real.sqrt (2 * τ ^ 2) := Real.sqrt_le_sqrt harg
          _ = Real.sqrt 2 * Real.sqrt (τ ^ 2) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 2 * τ := by rw [Real.sqrt_sq hτ_pos.le]
      have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
        have h : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      calc a + b ≤ 1 + 2 * Real.sqrt (r / (N * τ ^ 2) + lam / τ) := hsb
        _ ≤ 1 + 2 * (Real.sqrt 2 * τ) := by linarith
        _ ≤ 1 + 3 * τ := by nlinarith [hτ_pos]
    · push_neg at hsmall
      have hlb := large_block_bound_general U₀ hU₀ (Real.sqrt N * lam) (by positivity) hcol
        D G hD hG I₀ J₀ hI₀_ne hcard₀ (hflat i₀) (hzero_right i₀) (hzero_left i₀) hτ_pos
      dsimp only at hlb
      have hsqrtr_ge : Real.sqrt N * τ ^ 2 ≤ Real.sqrt r := by
        calc Real.sqrt N * τ ^ 2
            = Real.sqrt N * Real.sqrt lam := by rw [hτ_sq_eq]
          _ = Real.sqrt (N * lam) := (Real.sqrt_mul hN_pos.le lam).symm
          _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hsmall.le
      have hterm : 2 * (Real.sqrt N * lam) / (τ * Real.sqrt r) ≤ 2 * τ := by
        rw [div_le_iff₀ (mul_pos hτ_pos (Real.sqrt_pos.mpr hr_pos))]
        have h1 : 2 * τ * (τ * (Real.sqrt N * τ ^ 2)) = 2 * (Real.sqrt N * lam) := by
          calc 2 * τ * (τ * (Real.sqrt N * τ ^ 2)) = 2 * (Real.sqrt N * τ ^ 4) := by ring
            _ = 2 * (Real.sqrt N * lam) := by rw [hτ_pow4]
        nlinarith [mul_le_mul_of_nonneg_left hsqrtr_ge (show 0 ≤ 2 * τ ^ 2 by positivity)]
      linarith
  have h2sqrt : 2 * Real.sqrt (1 - d ^ 2 - τ) ≤ 1 + 3 * τ := by linarith
  have hsq : (2 * Real.sqrt (1 - d ^ 2 - τ)) ^ 2 ≤ (1 + 3 * τ) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (1 - d ^ 2 - τ), hτ_pos]
  rw [mul_pow, Real.sq_sqrt htriv.le] at hsq
  have hτ2_le : τ ^ 2 ≤ τ := by nlinarith
  linarith

end HelperAllRankLower

namespace MultiscaleMASARepair

open scoped BigOperators Matrix
open Matrix HelperMultiscaleTensor HelperMidpoint HelperScaleCut HelperRankTail HelperAllRankLower

/-- Universal all-rank lower bound on the multiscale tensor family `U m q`:
for an absolute constant `C₀ = 5 > 0`, every prime `q`, every `m ≥ 2`, and every commuting
MASA pinching pair `(D, G)` of arbitrary block rank,
`repairDist (U m q) D G ^ 2 ≥ 3 / 4 - C₀ * q^(-1/8)`. -/
theorem all_rank_repair_lower_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (m q : ℕ) [Fact q.Prime], 2 ≤ m →
        ∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
          Dᴴ * D = 1 → Gᴴ * G = 1 →
          pinchOp D * pinchOp G = pinchOp G * pinchOp D →
          3 / 4 - C₀ * (q : ℝ) ^ (-(1 : ℝ) / 8) ≤ repairDist (U m q) D G ^ 2 := by
  refine ⟨5, by norm_num, ?_⟩
  intro m q _ hm D G hD hG hcomm
  have hm1 : 1 ≤ m := by omega
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_lt.le
  letI : Nonempty (MultiscaleIdx m q) := ⟨(⟨0, by omega⟩, ⟨0, 0, 0⟩, fun _ => (⟨0, 0, 0⟩, ⟨0, 0, 0⟩))⟩
  set lam : ℝ := (q : ℝ) ^ (-(1 : ℝ) / 2)
  have hlam_eq : lam = 1 / Real.sqrt (q : ℝ) := by
    dsimp [lam]
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hq_pos.le,
      ← Real.sqrt_eq_rpow, inv_eq_one_div]
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hq_pos _
  have hlam_le1 : lam ≤ 1 := by
    rw [hlam_eq, div_le_one (Real.sqrt_pos.mpr hq_pos)]
    exact Real.one_le_sqrt.mpr hq_ge1
  have hmix : ∀ v : MultiscaleIdx m q → ℝ,
      ∑ i : MultiscaleIdx m q,
        (∑ j : MultiscaleIdx m q,
          (‖U m q i j‖ ^ 2 - 1 / (Fintype.card (MultiscaleIdx m q) : ℝ)) * v j) ^ 2 ≤
        lam ^ 2 * ∑ j : MultiscaleIdx m q, v j ^ 2 := by
    intro v
    rw [hlam_eq]
    exact centered_mixing_U m q hm1 v
  have hcol : ∀ j : MultiscaleIdx m q,
      ∑ i : MultiscaleIdx m q, ‖U m q i j‖ ≤
        Real.sqrt (Fintype.card (MultiscaleIdx m q) : ℝ) * lam := by
    intro j
    have h := sum_norm_col_U_le m q hm1 j
    rw [hlam_eq]
    simpa [div_eq_mul_inv] using h
  have hlb := all_rank_lower_bound_general (U m q) (U_unitary m q hm1) hlam_pos hlam_le1
    hmix hcol D G hD hG hcomm
  have hpow : lam ^ ((1 : ℝ) / 4) = (q : ℝ) ^ (-(1 : ℝ) / 8) := by
    dsimp [lam]
    rw [← Real.rpow_mul hq_pos.le]
    norm_num
  rw [hpow] at hlb
  exact hlb

/-- Rank-hierarchy lower bound on `U m q`: for an absolute constant `A > 0`, whenever
`0 < t ≤ 1/1000` and `q^(-1/2) ≤ t^5`, any commuting MASA repair `(D, G)` with
`r = maxRowSupport (Dᴴ * G)` satisfying `r / m + 2 * r / q + A * t < 1` must have
`repairDist (U m q) D G ^ 2 > 3 / 4 + t`. -/
theorem multiscale_rank_lower_bound :
    ∃ A : ℝ, 0 < A ∧
      ∀ (m q : ℕ) [Fact q.Prime], 2 ≤ m →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 / 1000 → (q : ℝ) ^ (-(1 : ℝ) / 2) ≤ t ^ 5 →
          ∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
            Dᴴ * D = 1 → Gᴴ * G = 1 →
            pinchOp D * pinchOp G = pinchOp G * pinchOp D →
            (maxRowSupport (Dᴴ * G) : ℝ) / (m : ℝ) +
              2 * (maxRowSupport (Dᴴ * G) : ℝ) / (q : ℝ) + A * t < 1 →
            3 / 4 + t < repairDist (U m q) D G ^ 2 := by
  obtain ⟨A₀, hA₀_pos, hrigid⟩ := all_rank_midpoint_skew_rigidity_core
  refine ⟨A₀ / 2, by linarith, ?_⟩
  intro m q _ hm t ht0 ht1 hq_small D G hD hG hcomm hrank
  by_contra hnot
  push_neg at hnot
  have hm1 : 1 ≤ m := by omega
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  letI : Nonempty (MultiscaleIdx m q) := ⟨(⟨0, by omega⟩, ⟨0, 0, 0⟩, fun _ => (⟨0, 0, 0⟩, ⟨0, 0, 0⟩))⟩
  have hlam_eq : (q : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (q : ℝ) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hq_pos.le,
      ← Real.sqrt_eq_rpow, inv_eq_one_div]
  have hinv_sqrt_le : 1 / Real.sqrt (q : ℝ) ≤ t ^ 5 := hlam_eq ▸ hq_small
  have hinv_q_le : 1 / (q : ℝ) ≤ (t ^ 5) ^ 2 := by
    have hsq : (1 / Real.sqrt (q : ℝ)) ^ 2 ≤ (t ^ 5) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_sqrt_le 2
    rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le] at hsq
    exact hsq
  have hmix : ∀ v : MultiscaleIdx m q → ℝ,
      ∑ i : MultiscaleIdx m q,
        (∑ j : MultiscaleIdx m q,
          (‖U m q i j‖ ^ 2 - 1 / (Fintype.card (MultiscaleIdx m q) : ℝ)) * v j) ^ 2 ≤
        (t ^ 5) ^ 2 * ∑ j : MultiscaleIdx m q, v j ^ 2 := by
    intro v
    have hsq : (1 / Real.sqrt (q : ℝ)) ^ 2 ≤ (t ^ 5) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_sqrt_le 2
    calc ∑ i, (∑ j, (‖U m q i j‖ ^ 2 - 1 / (Fintype.card (MultiscaleIdx m q) : ℝ)) * v j) ^ 2
        ≤ (1 / Real.sqrt (q : ℝ)) ^ 2 * ∑ j, v j ^ 2 := centered_mixing_U m q hm1 v
      _ ≤ (t ^ 5) ^ 2 * ∑ j, v j ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsp : ∀ j : MultiscaleIdx m q,
      ∑ i : MultiscaleIdx m q, ‖U m q i j‖ ≤
        Real.sqrt (Fintype.card (MultiscaleIdx m q) : ℝ) * t ^ 5 := by
    intro j
    calc ∑ i, ‖U m q i j‖
        ≤ Real.sqrt (Fintype.card (MultiscaleIdx m q) : ℝ) * (1 / Real.sqrt (q : ℝ)) :=
          sum_norm_col_U_le m q hm1 j
      _ ≤ Real.sqrt (Fintype.card (MultiscaleIdx m q) : ℝ) * t ^ 5 :=
          mul_le_mul_of_nonneg_left hinv_sqrt_le (Real.sqrt_nonneg _)
  obtain ⟨P, Q, hP, hQ, hdef⟩ :=
    hrigid (U m q) D G (U_unitary m q hm1) hD hG ht0 ht1 hmix hsp hcomm hnot
  dsimp only at hdef
  set K : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ := Dᴴ * G
  have hK : Kᴴ * K = 1 := by
    calc Kᴴ * K = Gᴴ * (D * Dᴴ) * G := by
          simp [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose D hD, Matrix.mul_one, hG]
  set r : ℕ := maxRowSupport K
  have hr_ge1 : 1 ≤ r := by
    let i₀ : MultiscaleIdx m q := Classical.arbitrary _
    have hrow1 : ∑ j : MultiscaleIdx m q, ‖K i₀ j‖ ^ 2 = 1 := sum_norm_sq_row_unitary K hK i₀
    have hex : ∃ j : MultiscaleIdx m q, K i₀ j ≠ 0 := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ j : MultiscaleIdx m q, ‖K i₀ j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hall j]
      linarith
    obtain ⟨j₀, hj₀⟩ := hex
    have hpos : 0 < (Finset.univ.filter fun j : MultiscaleIdx m q => K i₀ j ≠ 0).card :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hle : (Finset.univ.filter fun j : MultiscaleIdx m q => K i₀ j ≠ 0).card ≤ r :=
      Finset.le_sup (f := fun i => (Finset.univ.filter fun j => K i j ≠ 0).card) (Finset.mem_univ i₀)
    omega
  obtain ⟨hcard, hST, hScT, hK_row, hK_col⟩ :=
    isolated_support_of_commuting_pinchOp D G hD hG hcomm r
  set S : Finset (MultiscaleIdx m q) := Finset.univ.filter fun i =>
    (Finset.univ.filter fun j => K i j ≠ 0).card ≤ r
  set T : Finset (MultiscaleIdx m q) := Finset.univ.filter fun j =>
    (Finset.univ.filter fun i => K i j ≠ 0).card ≤ r
  have hS_univ : S = Finset.univ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.le_sup (f := fun x => (Finset.univ.filter fun j => K x j ≠ 0).card)
      (Finset.mem_univ i)
  have ht5_nn : 0 ≤ t ^ 5 := pow_nonneg ht0.le 5
  have hbridge := localized_multiscale_skew_bound_core (U m q) K P Q
    (U_unitary m q hm1) hK hP hQ hm hr_ge1 (fun p : MultiscaleIdx m q => p.1)
    (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ)) ht5_nn hmix
    (fun a j => color_balanced_U m q a j)
    (fun i k j hlt => directed_separation_U m q hm1 i k j hlt)
    S T hcard hST hScT hK_row hK_col
  dsimp only at hbridge
  have hn_pos : (0 : ℝ) < (Fintype.card (MultiscaleIdx m q) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hs_eq1 : (S.card : ℝ) / (Fintype.card (MultiscaleIdx m q) : ℝ) = 1 := by
    rw [hS_univ, Finset.card_univ, div_self hn_pos.ne']
  rw [hs_eq1] at hbridge
  have hmid_nn : 0 ≤ frobNormSq (D - (1 / (Real.sqrt 2 : ℂ)) • (P + U m q * Q * Kᴴ)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hskew_le :
      frobNormSq (Pᴴ * U m q * Q * Kᴴ + (Pᴴ * U m q * Q * Kᴴ)ᴴ) ≤
        A₀ * (Fintype.card (MultiscaleIdx m q) : ℝ) * t := by
    linarith
  have hmul_le :
      (Fintype.card (MultiscaleIdx m q) : ℝ) * (1 - (r : ℝ) / (m : ℝ)) ≤
        (Fintype.card (MultiscaleIdx m q) : ℝ) *
          ((A₀ / 2) * t + 2 * (r : ℝ) / (q : ℝ)) := by
    have h1 : (Fintype.card (MultiscaleIdx m q) : ℝ) * 1 * (1 - (r : ℝ) / (m : ℝ)) =
        (Fintype.card (MultiscaleIdx m q) : ℝ) * (1 - (r : ℝ) / (m : ℝ)) := by ring
    have h2 : 2 * (Fintype.card (MultiscaleIdx m q) : ℝ) * 1 * (r : ℝ) * (1 / (q : ℝ)) +
        (Fintype.card (MultiscaleIdx m q) : ℝ) * t ^ 5 * 1 * (1 - 1) =
        (Fintype.card (MultiscaleIdx m q) : ℝ) * (2 * (r : ℝ) / (q : ℝ)) := by ring
    linarith
  have hdiv := le_of_mul_le_mul_left hmul_le hn_pos
  linarith

/-- Fixed-rank repair gap: for every fixed `m ≥ 2`, there exist `t₀ > 0` and `Q : ℕ` such that
for every prime `q ≥ Q`, every commuting MASA repair `(D, G)` of `U m q` with row support
`maxRowSupport (Dᴴ * G) ≤ m - 1` suffers a uniform strict penalty
`repairDist (U m q) D G ^ 2 > 3 / 4 + t₀`. -/
theorem fixed_rank_repair_gap :
    ∀ m : ℕ, 2 ≤ m →
      ∃ t₀ : ℝ, 0 < t₀ ∧
        ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
          ∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
            Dᴴ * D = 1 → Gᴴ * G = 1 →
            pinchOp D * pinchOp G = pinchOp G * pinchOp D →
            maxRowSupport (Dᴴ * G) ≤ m - 1 →
            3 / 4 + t₀ < repairDist (U m q) D G ^ 2 := by
  obtain ⟨A, hA_pos, hlower⟩ := multiscale_rank_lower_bound
  intro m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set t₀ : ℝ := min (1 / 1000) (1 / (4 * A * (m : ℝ)))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
  have ht₀_le1 : t₀ ≤ 1 / 1000 := min_le_left _ _
  have ht₀_leA : t₀ ≤ 1 / (4 * A * (m : ℝ)) := min_le_right _ _
  let Q₁ : ℕ := Nat.ceil ((1 / t₀ ^ 5) ^ 2) + 1
  let Q₂ : ℕ := 8 * m * m + 1
  refine ⟨t₀, ht₀_pos, max Q₁ Q₂, ?_⟩
  intro q _ hq D G hD hG hcomm hr_le
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_ge1 : Q₁ ≤ q := le_trans (le_max_left _ _) hq
  have hq_ge2 : Q₂ ≤ q := le_trans (le_max_right _ _) hq
  have hq_small : (q : ℝ) ^ (-(1 : ℝ) / 2) ≤ t₀ ^ 5 := by
    have h1 : (1 / t₀ ^ 5) ^ 2 ≤ (q : ℝ) := by
      have hceil : (1 / t₀ ^ 5) ^ 2 ≤ (Nat.ceil ((1 / t₀ ^ 5) ^ 2) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil ((1 / t₀ ^ 5) ^ 2) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((1 / t₀ ^ 5) ^ 2) ≤ q)
      exact hceil.trans hnat
    have h2 : 1 / t₀ ^ 5 ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t₀ ^ 5)]
      exact Real.sqrt_le_sqrt h1
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hq_pos.le,
      ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hq_pos)]
    rw [div_le_iff₀ (pow_pos ht₀_pos 5)] at h2
    linarith
  have hsum_lt1 :
      (maxRowSupport (Dᴴ * G) : ℝ) / (m : ℝ) +
        2 * (maxRowSupport (Dᴴ * G) : ℝ) / (q : ℝ) + A * t₀ < 1 := by
    have hr_real : (maxRowSupport (Dᴴ * G) : ℝ) ≤ (m : ℝ) - 1 := by
      have : (maxRowSupport (Dᴴ * G) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
      rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at this
    have hterm1 : (maxRowSupport (Dᴴ * G) : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
      calc (maxRowSupport (Dᴴ * G) : ℝ) / (m : ℝ)
          ≤ ((m : ℝ) - 1) / (m : ℝ) := div_le_div_of_nonneg_right hr_real hm_pos.le
        _ = 1 - 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    have hterm2 : 2 * (maxRowSupport (Dᴴ * G) : ℝ) / (q : ℝ) ≤ 1 / (4 * (m : ℝ)) := by
      have hq_real : 8 * (m : ℝ) * (m : ℝ) ≤ (q : ℝ) := by
        have : (8 * m * m : ℕ) ≤ q := by omega
        exact_mod_cast this
      rw [div_le_div_iff₀ hq_pos (by positivity)]
      nlinarith
    have hterm3 : A * t₀ ≤ 1 / (4 * (m : ℝ)) := by
      calc A * t₀ ≤ A * (1 / (4 * A * (m : ℝ))) := mul_le_mul_of_nonneg_left ht₀_leA hA_pos.le
        _ = 1 / (4 * (m : ℝ)) := by field_simp [hA_pos.ne', hm_pos.ne']
    have hfrac : 1 / (4 * (m : ℝ)) + 1 / (4 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    have hpos_m : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  exact hlower m q hm ht₀_pos ht₀_le1 hq_small D G hD hG hcomm hsum_lt1

/-- Growing-rank repair gap: for every fixed fraction `0 < α < 1`, there exist `t₀ > 0` and
`Q : ℕ` such that for every prime `q ≥ Q`, with `m = ⌊√q⌋` (`≥ 2`), every commuting MASA
repair `(D, G)` of `U m q` with row support `maxRowSupport (Dᴴ * G) ≤ α * m` suffers a
uniform strict penalty `repairDist (U m q) D G ^ 2 > 3 / 4 + t₀`. -/
theorem growing_rank_repair_gap :
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ t₀ : ℝ, 0 < t₀ ∧
        ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
          let m : ℕ := Nat.sqrt q
          2 ≤ m ∧
            ∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
              Dᴴ * D = 1 → Gᴴ * G = 1 →
              pinchOp D * pinchOp G = pinchOp G * pinchOp D →
              (maxRowSupport (Dᴴ * G) : ℝ) ≤ α * (m : ℝ) →
              3 / 4 + t₀ < repairDist (U m q) D G ^ 2 := by
  obtain ⟨A, hA_pos, hlower⟩ := multiscale_rank_lower_bound
  intro α hα0 hα1
  have h1α : 0 < 1 - α := by linarith
  set t₀ : ℝ := min (1 / 1000) ((1 - α) / (4 * A))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
  have ht₀_le1 : t₀ ≤ 1 / 1000 := min_le_left _ _
  have ht₀_leA : t₀ ≤ (1 - α) / (4 * A) := min_le_right _ _
  let Q₁ : ℕ := Nat.ceil ((1 / t₀ ^ 5) ^ 2) + 1
  let Q₂ : ℕ := Nat.ceil ((8 / (1 - α)) ^ 2) + 1
  refine ⟨t₀, ht₀_pos, max 4 (max Q₁ Q₂), ?_⟩
  intro q _ hq m
  have hq4 : 4 ≤ q := le_trans (le_max_left _ _) hq
  have hq_ge1 : Q₁ ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq)
  have hq_ge2 : Q₂ ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq)
  have hm2 : 2 ≤ m := by
    dsimp [m]
    exact Nat.le_sqrt.mpr (by omega)
  refine ⟨hm2, ?_⟩
  intro D G hD hG hcomm hr_le
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_small : (q : ℝ) ^ (-(1 : ℝ) / 2) ≤ t₀ ^ 5 := by
    have h1 : (1 / t₀ ^ 5) ^ 2 ≤ (q : ℝ) := by
      have hceil : (1 / t₀ ^ 5) ^ 2 ≤ (Nat.ceil ((1 / t₀ ^ 5) ^ 2) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil ((1 / t₀ ^ 5) ^ 2) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((1 / t₀ ^ 5) ^ 2) ≤ q)
      exact hceil.trans hnat
    have h2 : 1 / t₀ ^ 5 ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t₀ ^ 5)]
      exact Real.sqrt_le_sqrt h1
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hq_pos.le,
      ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hq_pos)]
    rw [div_le_iff₀ (pow_pos ht₀_pos 5)] at h2
    linarith
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (q : ℝ) := by
    have hsq : (m : ℝ) ^ 2 ≤ (q : ℝ) := by
      have : m * m ≤ q := Nat.sqrt_le q
      exact_mod_cast (by simpa [sq] using this : m ^ 2 ≤ q)
    rw [← Real.sqrt_sq hm_pos.le]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_ge : 8 / (1 - α) ≤ Real.sqrt (q : ℝ) := by
    have h1 : (8 / (1 - α)) ^ 2 ≤ (q : ℝ) := by
      have hceil : (8 / (1 - α)) ^ 2 ≤ (Nat.ceil ((8 / (1 - α)) ^ 2) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil ((8 / (1 - α)) ^ 2) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((8 / (1 - α)) ^ 2) ≤ q)
      exact hceil.trans hnat
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 / (1 - α))]
    exact Real.sqrt_le_sqrt h1
  have hsum_lt1 :
      (maxRowSupport (Dᴴ * G) : ℝ) / (m : ℝ) +
        2 * (maxRowSupport (Dᴴ * G) : ℝ) / (q : ℝ) + A * t₀ < 1 := by
    have hterm1 : (maxRowSupport (Dᴴ * G) : ℝ) / (m : ℝ) ≤ α := by
      rw [div_le_iff₀ hm_pos]; exact hr_le
    have hterm2 : 2 * (maxRowSupport (Dᴴ * G) : ℝ) / (q : ℝ) ≤ (1 - α) / 4 := by
      have hr_le_m : (maxRowSupport (Dᴴ * G) : ℝ) ≤ Real.sqrt (q : ℝ) := by
        calc (maxRowSupport (Dᴴ * G) : ℝ) ≤ α * (m : ℝ) := hr_le
          _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hα1.le hm_pos.le
          _ = (m : ℝ) := one_mul _
          _ ≤ Real.sqrt (q : ℝ) := hm_le_sqrt
      have h2sqrt : 2 * Real.sqrt (q : ℝ) / (q : ℝ) = 2 / Real.sqrt (q : ℝ) := by
        have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
        field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hq_pos).ne']
        linarith
      have h2div : 2 / Real.sqrt (q : ℝ) ≤ (1 - α) / 4 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hq_pos) (by norm_num)]
        rw [div_le_iff₀ h1α] at hsqrt_ge
        linarith
      calc 2 * (maxRowSupport (Dᴴ * G) : ℝ) / (q : ℝ)
          ≤ 2 * Real.sqrt (q : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hq_pos.le
        _ = 2 / Real.sqrt (q : ℝ) := h2sqrt
        _ ≤ (1 - α) / 4 := h2div
    have hterm3 : A * t₀ ≤ (1 - α) / 4 := by
      calc A * t₀ ≤ A * ((1 - α) / (4 * A)) := mul_le_mul_of_nonneg_left ht₀_leA hA_pos.le
        _ = (1 - α) / 4 := by field_simp [hA_pos.ne']
    linarith
  exact hlower m q hm2 ht₀_pos ht₀_le1 hq_small D G hD hG hcomm hsum_lt1

end MultiscaleMASARepair
