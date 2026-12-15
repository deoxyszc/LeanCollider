import HelperExact
import HelperUnitary
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace HelperCommutingPair

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperExact HelperGram HelperUnitary

/-! ### Elementary real & complex helpers -/

private lemma mul_star_eq_norm_sq_c (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_eq_norm_sq_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq_c]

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
    (star_mul_eq_norm_sq_c _).symm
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
    (mul_star_eq_norm_sq_c _).symm
  simp_rw [h1]
  have hii : (A * Aᴴ) i i = (1 : Matrix ι ι ℂ) i i := congrFun (congrFun hA' i) i
  calc
    ∑ j : ι, A i j * star (A i j) = (A * Aᴴ) i i := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = 1 := by simpa using hii

/-! ### Column-wise collision lower bound from operator norm -/

private lemma norm_sub_pinchOp_atom_right_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (k : ι) :
    ‖(pinchOp A - pinchOp B) (atom B k)‖ ^ 2 =
      1 - ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
  have hneg : ‖(pinchOp A - pinchOp B) (atom B k)‖ = ‖(pinchOp B - pinchOp A) (atom B k)‖ := by
    rw [show (pinchOp A - pinchOp B) (atom B k) = -((pinchOp B - pinchOp A) (atom B k)) by simp]
    exact norm_neg _
  rw [hneg, norm_sub_pinchOp_atom_sq B A hB hA k]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconj : (Bᴴ * A) k i = star ((Aᴴ * B) i k) := by
    have h := congrFun (congrFun
      (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] :
        (Aᴴ * B)ᴴ = Bᴴ * A) k) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hconj, norm_star]

private lemma col_collision_sum_ge_of_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {d : ℝ}
    (hd : ‖pinchOp A - pinchOp B‖ ≤ d) (k : ι) :
    1 - d ^ 2 ≤ ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
  have h1 : ‖(pinchOp A - pinchOp B) (atom B k)‖ ≤ d := by
    calc
      ‖(pinchOp A - pinchOp B) (atom B k)‖
          ≤ ‖pinchOp A - pinchOp B‖ * ‖atom B k‖ :=
            ContinuousLinearMap.le_opNorm (pinchOp A - pinchOp B) (atom B k)
      _ = ‖pinchOp A - pinchOp B‖ := by rw [norm_atom B hB k, mul_one]
      _ ≤ d := hd
  have h2 : ‖(pinchOp A - pinchOp B) (atom B k)‖ ^ 2 ≤ d ^ 2 := by
    nlinarith [norm_nonneg ((pinchOp A - pinchOp B) (atom B k))]
  rw [norm_sub_pinchOp_atom_right_sq A B hA hB k] at h2
  linarith

/-! ### Section 1: Commuting pinchings and flat common block extraction -/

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
      dsimp [M]
      push_cast
      rfl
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
      dsimp [M]
      push_cast
      rfl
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
    simp_rw [ht]
    simp
  rw [hsum_eq, hsum_eq] at heq
  exact Complex.ofReal_injective heq

private lemma commuting_pinchOp_gram_eq_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B C : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (hcomm : pinchOp B * pinchOp C = pinchOp C * pinchOp B) :
    let M : Matrix ι ι ℝ := fun i j => ‖(Bᴴ * C) i j‖ ^ 2
    M * (Mᵀ * M) = M := by
  intro M
  have hleft := commuting_pinchOp_gram_eq C B hC hB hcomm.symm
  have hMt : (fun j i => ‖(Cᴴ * B) j i‖ ^ 2) = Mᵀ := by
    ext j i
    have hconj : (Cᴴ * B) j i = star ((Bᴴ * C) i j) := by
      have h := congrFun (congrFun
        (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] :
          (Bᴴ * C)ᴴ = Cᴴ * B) j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [Matrix.transpose_apply]
    dsimp [M]
    rw [hconj, norm_star]
  rw [hMt] at hleft
  have htr := congrArg Matrix.transpose hleft
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using htr

/-- Block extraction from commuting rank-one pinchings: there exist nonempty index subsets
`I, J ⊆ ι` of equal cardinality `r = |I| = |J| ≥ 1` such that `W = Bᴴ * C` is block-isolated
on `I × J` and completely flat on `I × J` with `‖W k j‖ ^ 2 = 1 / r`. -/
theorem exists_flat_common_block {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B C : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (hcomm : pinchOp B * pinchOp C = pinchOp C * pinchOp B) :
    ∃ (I J : Finset ι),
      I.Nonempty ∧ J.Nonempty ∧ I.card = J.card ∧
      (∀ k ∈ I, ∀ j ∈ J, ‖(Bᴴ * C) k j‖ ^ 2 = 1 / (I.card : ℝ)) ∧
      (∀ k ∈ I, ∀ l : ι, l ∉ J → (Bᴴ * C) k l = 0) ∧
      (∀ k : ι, ∀ j ∈ J, k ∉ I → (Bᴴ * C) k j = 0) := by
  let W : Matrix ι ι ℂ := Bᴴ * C
  have hW : Wᴴ * W = 1 := by
    calc
      Wᴴ * W = (Cᴴ * B) * (Bᴴ * C) := by
        simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Cᴴ * (B * Bᴴ) * C := by simp [Matrix.mul_assoc]
      _ = Cᴴ * 1 * C := by rw [unitary_mul_conjTranspose B hB]
      _ = Cᴴ * C := by simp
      _ = 1 := hC
  let M : Matrix ι ι ℝ := fun i j => ‖W i j‖ ^ 2
  have hM_nonneg : ∀ i j : ι, 0 ≤ M i j := fun i j => sq_nonneg _
  have hM_row : ∀ i : ι, ∑ j : ι, M i j = 1 := fun i => sum_norm_sq_row_unitary W hW i
  have hM_col : ∀ j : ι, ∑ i : ι, M i j = 1 := fun j => sum_norm_sq_col_unitary W hW j
  have hGM : (M * Mᵀ) * M = M := commuting_pinchOp_gram_eq B C hB hC hcomm
  have hMG : M * (Mᵀ * M) = M := commuting_pinchOp_gram_eq_right B C hB hC hcomm
  -- Pick global maximizer `(i₀, j₀)` of `M`
  have huniv_ne : (Finset.univ : Finset (ι × ι)).Nonempty := Finset.univ_nonempty
  obtain ⟨⟨i₀, j₀⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι))
    (fun p => M p.1 p.2) huniv_ne
  let m : ℝ := M i₀ j₀
  have hM_le : ∀ i j : ι, M i j ≤ m := fun i j => hmax (i, j) (Finset.mem_univ _)
  have hm_pos : 0 < m := by
    have hsum_le : (1 : ℝ) ≤ ∑ _j : ι, m := by
      calc (1 : ℝ) = ∑ j : ι, M i₀ j := (hM_row i₀).symm
        _ ≤ ∑ _j : ι, m := Finset.sum_le_sum fun j _ => hM_le i₀ j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  let J : Finset ι := Finset.univ.filter (fun j => M i₀ j = m)
  let I : Finset ι := Finset.univ.filter (fun k => ∃ j ∈ J, 0 < M k j)
  have hj₀_mem : j₀ ∈ J := by simp [J, m]
  have hi₀_mem : i₀ ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j₀, hj₀_mem, hm_pos⟩
  -- Claim A: `M k j = m` for all `k ∈ I, j ∈ J`
  have hIJ_eq : ∀ k ∈ I, ∀ j ∈ J, M k j = m := by
    intro k hk j hj
    have hj_eq : M i₀ j = m := (Finset.mem_filter.mp hj).2
    obtain ⟨j', hj', hkj'_pos⟩ := (Finset.mem_filter.mp hk).2
    have hj'_eq : M i₀ j' = m := (Finset.mem_filter.mp hj').2
    have hG_nonneg : ∀ k' : ι, 0 ≤ (M * Mᵀ) i₀ k' := fun k' => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (hM_nonneg i₀ l) (hM_nonneg k' l)
    have hG_pos : 0 < (M * Mᵀ) i₀ k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hterm : 0 < M i₀ j' * M k j' := by
        rw [hj'_eq]; exact mul_pos hm_pos hkj'_pos
      have hle : M i₀ j' * M k j' ≤ ∑ l : ι, M i₀ l * M k l :=
        Finset.single_le_sum (fun l _ => mul_nonneg (hM_nonneg i₀ l) (hM_nonneg k l))
          (Finset.mem_univ j')
      linarith
    have hG_sum : ∑ k' : ι, (M * Mᵀ) i₀ k' = 1 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      have ht : ∀ l : ι, ∑ k' : ι, M i₀ l * M k' l = M i₀ l := fun l => by
        rw [← Finset.mul_sum, hM_col l, mul_one]
      simp_rw [ht]
      exact hM_row i₀
    have hGM_eq : ∑ k' : ι, (M * Mᵀ) i₀ k' * M k' j = m := by
      have h := congrFun (congrFun hGM i₀) j
      simpa [Matrix.mul_apply, hj_eq] using h
    have hdiff_sum : ∑ k' : ι, (M * Mᵀ) i₀ k' * (m - M k' j) = 0 := by
      have hexp : ∑ k' : ι, (M * Mᵀ) i₀ k' * (m - M k' j) =
          (∑ k' : ι, (M * Mᵀ) i₀ k') * m - ∑ k' : ι, (M * Mᵀ) i₀ k' * M k' j := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k' _ => by ring
      rw [hexp, hG_sum, hGM_eq]
      ring
    have hterm_zero : (M * Mᵀ) i₀ k * (m - M k j) = 0 := by
      have hnonneg : ∀ k' ∈ (Finset.univ : Finset ι), 0 ≤ (M * Mᵀ) i₀ k' * (m - M k' j) :=
        fun k' _ => mul_nonneg (hG_nonneg k') (sub_nonneg.mpr (hM_le k' j))
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_sum k (Finset.mem_univ k)
    have hsub_zero : m - M k j = 0 := (mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt hG_pos)
    linarith
  -- Claim B: No leakage out of `J` from `I`
  have hI_no_leak : ∀ k ∈ I, ∀ l : ι, 0 < M k l → l ∈ J := by
    intro k hk l hkl_pos
    have hkj₀ : M k j₀ = m := hIJ_eq k hk j₀ hj₀_mem
    have hH_nonneg : ∀ l' : ι, 0 ≤ (Mᵀ * M) l' j₀ := fun l' => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun k' _ => mul_nonneg (hM_nonneg k' l') (hM_nonneg k' j₀)
    have hH_pos : 0 < (Mᵀ * M) l j₀ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hterm : 0 < M k l * M k j₀ := by
        rw [hkj₀]; exact mul_pos hkl_pos hm_pos
      have hle : M k l * M k j₀ ≤ ∑ k' : ι, M k' l * M k' j₀ :=
        Finset.single_le_sum (fun k' _ => mul_nonneg (hM_nonneg k' l) (hM_nonneg k' j₀))
          (Finset.mem_univ k)
      linarith
    have hH_sum : ∑ l' : ι, (Mᵀ * M) l' j₀ = 1 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      have ht : ∀ k' : ι, ∑ l' : ι, M k' l' * M k' j₀ = M k' j₀ := fun k' => by
        rw [← Finset.sum_mul, hM_row k', one_mul]
      simp_rw [ht]
      exact hM_col j₀
    have hMG_eq : ∑ l' : ι, M i₀ l' * (Mᵀ * M) l' j₀ = m := by
      have h := congrFun (congrFun hMG i₀) j₀
      simpa [Matrix.mul_apply, m] using h
    have hdiff_sum : ∑ l' : ι, (m - M i₀ l') * (Mᵀ * M) l' j₀ = 0 := by
      have hexp : ∑ l' : ι, (m - M i₀ l') * (Mᵀ * M) l' j₀ =
          m * (∑ l' : ι, (Mᵀ * M) l' j₀) - ∑ l' : ι, M i₀ l' * (Mᵀ * M) l' j₀ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l' _ => by ring
      rw [hexp, hH_sum, hMG_eq]
      ring
    have hterm_zero : (m - M i₀ l) * (Mᵀ * M) l j₀ = 0 := by
      have hnonneg : ∀ l' ∈ (Finset.univ : Finset ι), 0 ≤ (m - M i₀ l') * (Mᵀ * M) l' j₀ :=
        fun l' _ => mul_nonneg (sub_nonneg.mpr (hM_le i₀ l')) (hH_nonneg l')
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_sum l (Finset.mem_univ l)
    have hsub_zero : m - M i₀ l = 0 := (mul_eq_zero.mp hterm_zero).resolve_right (ne_of_gt hH_pos)
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith
  -- Zero outside `I × J`
  have hzero_right : ∀ k ∈ I, ∀ l : ι, l ∉ J → W k l = 0 := by
    intro k hk l hl
    have hM0 : M k l = 0 := by
      by_contra hne
      have hpos : 0 < M k l := lt_of_le_of_ne (hM_nonneg k l) (Ne.symm hne)
      exact hl (hI_no_leak k hk l hpos)
    have hnorm0 : ‖W k l‖ = 0 := by nlinarith [norm_nonneg (W k l), show ‖W k l‖ ^ 2 = 0 from hM0]
    exact norm_eq_zero.mp hnorm0
  have hzero_left : ∀ k : ι, ∀ j ∈ J, k ∉ I → W k j = 0 := by
    intro k j hj hk
    have hM0 : M k j = 0 := by
      by_contra hne
      have hpos : 0 < M k j := lt_of_le_of_ne (hM_nonneg k j) (Ne.symm hne)
      apply hk
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hj, hpos⟩
    have hnorm0 : ‖W k j‖ = 0 := by nlinarith [norm_nonneg (W k j), show ‖W k j‖ ^ 2 = 0 from hM0]
    exact norm_eq_zero.mp hnorm0
  -- Equal cardinalities and `m = 1 / |I|`
  have hI_card_m : (I.card : ℝ) * m = 1 := by
    have hsum : ∑ k ∈ I, M k j₀ = 1 := by
      rw [← hM_col j₀]
      refine Finset.sum_subset (Finset.subset_univ I) fun k _ hk => ?_
      have h0 := hzero_left k j₀ hj₀_mem hk
      simp [M, h0]
    have hconst : ∑ k ∈ I, M k j₀ = (I.card : ℝ) * m := by
      calc ∑ k ∈ I, M k j₀ = ∑ _k ∈ I, m :=
            Finset.sum_congr rfl fun k hk => hIJ_eq k hk j₀ hj₀_mem
        _ = (I.card : ℝ) * m := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hJ_card_m : (J.card : ℝ) * m = 1 := by
    have hsum : ∑ l ∈ J, M i₀ l = 1 := by
      rw [← hM_row i₀]
      refine Finset.sum_subset (Finset.subset_univ J) fun l _ hl => ?_
      have h0 := hzero_right i₀ hi₀_mem l hl
      simp [M, h0]
    have hconst : ∑ l ∈ J, M i₀ l = (J.card : ℝ) * m := by
      calc ∑ l ∈ J, M i₀ l = ∑ _l ∈ J, m :=
            Finset.sum_congr rfl fun l hl => hIJ_eq i₀ hi₀_mem l hl
        _ = (J.card : ℝ) * m := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcard_eq_real : (I.card : ℝ) = (J.card : ℝ) := by
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    nlinarith
  have hcard_eq : I.card = J.card := Nat.cast_injective hcard_eq_real
  have hm_eq : m = 1 / (I.card : ℝ) := by
    have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀_mem⟩)
    rw [eq_div_iff (ne_of_gt hI_pos)]
    linarith
  refine ⟨I, J, ⟨i₀, hi₀_mem⟩, ⟨j₀, hj₀_mem⟩, hcard_eq, ?_, hzero_right, hzero_left⟩
  intro k hk j hj
  rw [← hm_eq]
  exact hIJ_eq k hk j hj

/-! ### Section 2: Heavy-entry truncation and Frobenius algebra helpers -/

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

/-! ### Section 3: Small-block branch (`r² ≤ q⁵`) -/

/-- Centered expander-mixing bound for `∑_{x ∈ S, y ∈ T} P q x y` via `HelperExact`. -/
private lemma sum_P_sub_le (q : ℕ) [Fact q.Prime] (S T : Finset (Idx q)) :
    ∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y ≤
      (S.card : ℝ) * (T.card : ℝ) / (q : ℝ) ^ 3 +
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / Real.sqrt (q : ℝ) := by
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
  let vS : EuclideanSpace ℂ (Idx q × Idx q) := ∑ x ∈ S, atom (1 : Matrix (Idx q) (Idx q) ℂ) x
  let wT : EuclideanSpace ℂ (Idx q × Idx q) := ∑ y ∈ T, atom (U q) y
  have hvS_fix : pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) vS = vS := by
    simp only [vS, map_sum]
    refine Finset.sum_congr rfl fun x _ => pinchOp_apply_atom_self 1 hI x
  have hwT_fix : pinchOp (U q) wT = wT := by
    simp only [wT, map_sum]
    refine Finset.sum_congr rfl fun y _ => pinchOp_apply_atom_self (U q) hU y
  have hinner_vw : ⟪vS, wT⟫_ℂ = ((∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y : ℝ) : ℂ) := by
    dsimp [vS, wT]
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inner_atom_atom 1 (U q) x y]
    simp [norm_sq_U_eq_P q x y]
  have hinner_prod :
      ⟪vS, (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q)) wT⟫_ℂ =
        ((∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y : ℝ) : ℂ) := by
    change ⟪vS, pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) (pinchOp (U q) wT)⟫_ℂ = _
    rw [hwT_fix, ← inner_pinchOp_symm, hvS_fix, hinner_vw]
  have hcard_idx : (Fintype.card (Idx q) : ℝ) = (q : ℝ) ^ 3 := by
    have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
    simp [Idx, Fintype.card_prod, ZMod.card]
    ring
  let Dq : EuclideanSpace ℂ (Idx q × Idx q) →L[ℂ] EuclideanSpace ℂ (Idx q × Idx q) := depol
  have hinner_depol :
      ⟪vS, Dq wT⟫_ℂ = (((S.card : ℝ) * (T.card : ℝ) / (q : ℝ) ^ 3 : ℝ) : ℂ) := by
    dsimp [Dq]
    rw [depol_apply, inner_smul_right]
    have hv_id : ⟪vS, (idVec : EuclideanSpace ℂ (Idx q × Idx q))⟫_ℂ = (S.card : ℂ) := by
      simp only [vS, sum_inner]
      have ht : ∀ x ∈ S, ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) x, idVec⟫_ℂ = 1 := fun x _ =>
        inner_atom_idVec 1 hI x
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hid_w : ⟪(idVec : EuclideanSpace ℂ (Idx q × Idx q)), wT⟫_ℂ = (T.card : ℂ) := by
      simp only [wT, inner_sum]
      have ht : ∀ y ∈ T, ⟪idVec, atom (U q) y⟫_ℂ = 1 := fun y _ =>
        inner_idVec_atom (U q) hU y
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hv_id, hid_w]
    have hcard_c : (Fintype.card (Idx q) : ℂ) = ((q : ℝ) ^ 3 : ℂ) := by
      exact_mod_cast hcard_idx
    rw [hcard_c]
    push_cast
    ring
  have hdiff :
      ⟪vS, (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - Dq) wT⟫_ℂ =
        (((∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y) -
          (S.card : ℝ) * (T.card : ℝ) / (q : ℝ) ^ 3 : ℝ) : ℂ) := by
    change ⟪vS, (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q)) wT - Dq wT⟫_ℂ = _
    rw [inner_sub_right, hinner_prod, hinner_depol]
    push_cast
    rfl
  have hnorm_vS : ‖vS‖ = Real.sqrt (S.card : ℝ) := by
    have hsq : ‖vS‖ ^ 2 = (S.card : ℝ) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) vS]
      have hvv : ⟪vS, vS⟫_ℂ = (S.card : ℂ) := by
        dsimp [vS]
        rw [sum_inner]
        have ht : ∀ x ∈ S, ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) x,
            ∑ x' ∈ S, atom (1 : Matrix (Idx q) (Idx q) ℂ) x'⟫_ℂ = 1 := by
          intro x hx
          rw [inner_sum]
          have hterm : ∀ x' ∈ S, ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) x, atom 1 x'⟫_ℂ =
              if x' = x then 1 else 0 := fun x' _ => by
            rw [inner_atom_self_eq_ite 1 hI x x']
            by_cases hxx' : x' = x <;> simp [hxx', Ne.symm]
          rw [Finset.sum_congr rfl hterm]
          simp [hx]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hvv, RCLike.re_to_complex, Complex.natCast_re]
    rw [← Real.sqrt_sq (norm_nonneg vS), hsq]
  have hnorm_wT : ‖wT‖ = Real.sqrt (T.card : ℝ) := by
    have hsq : ‖wT‖ ^ 2 = (T.card : ℝ) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) wT]
      have hww : ⟪wT, wT⟫_ℂ = (T.card : ℂ) := by
        dsimp [wT]
        rw [sum_inner]
        have ht : ∀ y ∈ T, ⟪atom (U q) y, ∑ y' ∈ T, atom (U q) y'⟫_ℂ = 1 := by
          intro y hy
          rw [inner_sum]
          have hterm : ∀ y' ∈ T, ⟪atom (U q) y, atom (U q) y'⟫_ℂ =
              if y' = y then 1 else 0 := fun y' _ => by
            rw [inner_atom_self_eq_ite (U q) hU y y']
            by_cases hyy' : y' = y <;> simp [hyy', Ne.symm]
          rw [Finset.sum_congr rfl hterm]
          simp [hy]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hww, RCLike.re_to_complex, Complex.natCast_re]
    rw [← Real.sqrt_sq (norm_nonneg wT), hsq]
  have hcs :
      ‖⟪vS, (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - Dq) wT⟫_ℂ‖ ≤
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / Real.sqrt (q : ℝ) := by
    calc
      ‖⟪vS, (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - Dq) wT⟫_ℂ‖
          ≤ ‖vS‖ * ‖(pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - Dq) wT‖ :=
            norm_inner_le_norm _ _
      _ ≤ ‖vS‖ * (‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - Dq‖ * ‖wT‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = Real.sqrt (S.card : ℝ) * ((1 / Real.sqrt (q : ℝ)) * Real.sqrt (T.card : ℝ)) := by
            rw [hnorm_vS, hnorm_wT, norm_pinchOp_one_mul_U_sub_depol q]
      _ = (Real.sqrt (S.card : ℝ) * Real.sqrt (T.card : ℝ)) / Real.sqrt (q : ℝ) := by ring
      _ = Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / Real.sqrt (q : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at hcs
  linarith [le_abs_self ((∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y) -
    (S.card : ℝ) * (T.card : ℝ) / (q : ℝ) ^ 3)]

/-- Small-block bound: when `(r : ℝ) ^ 2 ≤ (q : ℝ) ^ 5`, the average heavy masses satisfy
`a + b ≤ 1 + 2 * √(1 / (τ² * √q) + 1 / (τ * √q))`. -/
private lemma small_block_bound (q : ℕ) [Fact q.Prime]
    (B C : Matrix (Idx q) (Idx q) ℂ) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (I J : Finset (Idx q)) (hI_ne : I.Nonempty) (hcard : I.card = J.card)
    (hzero_right : ∀ k ∈ I, ∀ l : Idx q, l ∉ J → (Bᴴ * C) k l = 0)
    (hzero_left : ∀ k : Idx q, ∀ j ∈ J, k ∉ I → (Bᴴ * C) k j = 0)
    {τ : ℝ} (hτ : 0 < τ)
    (hsmall : (I.card : ℝ) ^ 2 ≤ (q : ℝ) ^ 5) :
    let r : ℝ := (I.card : ℝ)
    let a : ℝ := (∑ k ∈ I, ∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0) / r
    let b : ℝ := (∑ j ∈ J, ∑ y : Idx q, if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0) / r
    a + b ≤ 1 + 2 * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ))) := by
  intro r a b
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hr_pos : 0 < r := Nat.cast_pos.mpr hI_ne.card_pos
  have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
  have hU_right : U q * (U q)ᴴ = 1 := unitary_mul_conjTranspose (U q) hU
  let W : Matrix (Idx q) (Idx q) ℂ := Bᴴ * C
  have hW : Wᴴ * W = 1 := by
    calc Wᴴ * W = (Cᴴ * B) * (Bᴴ * C) := by
          simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Cᴴ * (B * Bᴴ) * C := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose B hB]; simpa using hC
  have hW_right : W * Wᴴ = 1 := unitary_mul_conjTranspose W hW
  -- Common block projection `R = B_I B_Iᴴ = C_J C_Jᴴ`
  let R : Matrix (Idx q) (Idx q) ℂ := fun x y => ∑ k ∈ I, B x k * star (B y k)
  have hR_eq_C : ∀ x y : Idx q, R x y = ∑ j ∈ J, C x j * star (C y j) := by
    intro x y
    have hCj : ∀ z : Idx q, ∀ j ∈ J, C z j = ∑ k ∈ I, B z k * W k j := by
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
    change ∑ z : Idx q, (∑ k ∈ I, B x k * star (B z k)) * (∑ k' ∈ I, B z k' * star (B y k')) =
      ∑ k ∈ I, B x k * star (B y k)
    have h1 : ∀ z : Idx q, (∑ k ∈ I, B x k * star (B z k)) * (∑ k' ∈ I, B z k' * star (B y k')) =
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
    have hinner : ∀ k' ∈ I, ∑ z : Idx q, B x k * star (B y k') * (star (B z k) * B z k') =
        if k' = k then B x k * star (B y k') else 0 := by
      intro k' _
      rw [← Finset.mul_sum]
      have hBkk' : ∑ z : Idx q, star (B z k) * B z k' = (Bᴴ * B) k k' := by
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
    change ∑ k ∈ I, ∑ x : Idx q, B x k * star (B x k) = (r : ℂ)
    have ht : ∀ k ∈ I, ∑ x : Idx q, B x k * star (B x k) = 1 := by
      intro k _
      have h := sum_norm_sq_col_unitary B hB k
      have hc : ((∑ x : Idx q, ‖B x k‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
      rw [Complex.ofReal_sum] at hc
      have h1 : ∑ x : Idx q, B x k * star (B x k) = ∑ x : Idx q, ((‖B x k‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun x _ => mul_star_eq_norm_sq_c (B x k)
      exact h1.trans hc
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [r]
  -- Heavy support unions `S, T`
  let S : Finset (Idx q) := Finset.univ.filter (fun x => ∃ k ∈ I, τ ≤ ‖B x k‖ ^ 2)
  let T : Finset (Idx q) := Finset.univ.filter (fun y => ∃ j ∈ J, τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2)
  have hS_card : (S.card : ℝ) ≤ r / τ := by
    rw [le_div_iff₀ hτ]
    calc
      (S.card : ℝ) * τ = ∑ _x ∈ S, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, ∑ k ∈ I, ‖B x k‖ ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            obtain ⟨k, hk, hτk⟩ := (Finset.mem_filter.mp hx).2
            exact le_trans hτk (Finset.single_le_sum (fun k' _ => sq_nonneg ‖B x k'‖) hk)
      _ ≤ ∑ x : Idx q, ∑ k ∈ I, ‖B x k‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun k _ => sq_nonneg _
      _ = ∑ k ∈ I, ∑ x : Idx q, ‖B x k‖ ^ 2 := Finset.sum_comm
      _ = ∑ _k ∈ I, (1 : ℝ) := Finset.sum_congr rfl fun k _ => sum_norm_sq_col_unitary B hB k
      _ = r := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hT_card : (T.card : ℝ) ≤ r / τ := by
    have hUC : ((U q)ᴴ * C)ᴴ * ((U q)ᴴ * C) = 1 := by
      calc ((U q)ᴴ * C)ᴴ * ((U q)ᴴ * C) = (Cᴴ * U q) * ((U q)ᴴ * C) := by
            simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = Cᴴ * (U q * (U q)ᴴ) * C := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU_right]; simpa using hC
    rw [le_div_iff₀ hτ]
    calc
      (T.card : ℝ) * τ = ∑ _y ∈ T, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T, ∑ j ∈ J, ‖((U q)ᴴ * C) y j‖ ^ 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            obtain ⟨j, hj, hτj⟩ := (Finset.mem_filter.mp hy).2
            exact le_trans hτj (Finset.single_le_sum (fun j' _ => sq_nonneg ‖((U q)ᴴ * C) y j'‖) hj)
      _ ≤ ∑ y : Idx q, ∑ j ∈ J, ‖((U q)ᴴ * C) y j‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun y => Finset.sum_nonneg fun j _ => sq_nonneg _
      _ = ∑ j ∈ J, ∑ y : Idx q, ‖((U q)ᴴ * C) y j‖ ^ 2 := Finset.sum_comm
      _ = ∑ _j ∈ J, (1 : ℝ) :=
            Finset.sum_congr rfl fun j _ => sum_norm_sq_col_unitary ((U q)ᴴ * C) hUC j
      _ = r := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hcard]
  -- Orthogonal projections `P_S` and `Q_T = U D_T Uᴴ`
  let P_S : Matrix (Idx q) (Idx q) ℂ := fun x y => if x = y ∧ x ∈ S then 1 else 0
  let D_T : Matrix (Idx q) (Idx q) ℂ := fun x y => if x = y ∧ x ∈ T then 1 else 0
  let Q_T : Matrix (Idx q) (Idx q) ℂ := U q * D_T * (U q)ᴴ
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
    calc Q_T * Q_T = U q * D_T * ((U q)ᴴ * U q) * D_T * (U q)ᴴ := by simp [Q_T, Matrix.mul_assoc]
      _ = U q * (D_T * D_T) * (U q)ᴴ := by rw [hU]; simp [Matrix.mul_assoc]
      _ = Q_T := by rw [hD_idem]
  -- Expand `0 ≤ ‖R - (P_S + Q_T) * R‖_F²`
  let Z : Matrix (Idx q) (Idx q) ℂ := R - (P_S + Q_T) * R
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
    have hra : r * a = ∑ k ∈ I, ∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 := by
      dsimp [a]; field_simp [ne_of_gt hr_pos]
    have htr_eq : Matrix.trace (R * P_S) = ((∑ x ∈ S, ∑ k ∈ I, ‖B x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply]
      have hterm : ∀ x : Idx q, (∑ z : Idx q, R x z * P_S z x) =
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
      (∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0)
          ≤ ∑ x : Idx q, if x ∈ S then ‖B x k‖ ^ 2 else 0 := by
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
    have hrb : r * b = ∑ j ∈ J, ∑ y : Idx q,
        if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0 := by
      dsimp [b]; field_simp [ne_of_gt hr_pos]
    have htr_eq : Matrix.trace (R * Q_T) =
        ((∑ y ∈ T, ∑ j ∈ J, ‖((U q)ᴴ * C) y j‖ ^ 2 : ℝ) : ℂ) := by
      have hcyc : Matrix.trace (R * Q_T) = Matrix.trace (((U q)ᴴ * R * U q) * D_T) := by
        dsimp [Q_T]
        rw [← Matrix.mul_assoc R (U q * D_T) (U q)ᴴ, Matrix.trace_mul_comm (R * (U q * D_T)) (U q)ᴴ]
        simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.trace]
      simp only [Matrix.diag]
      have hterm : ∀ y : Idx q,
          (∑ z : Idx q, ((U q)ᴴ * R * U q) y z * D_T z y) =
            if y ∈ T then ((U q)ᴴ * R * U q) y y else 0 := by
        intro y
        rw [Finset.sum_eq_single y]
        · dsimp [D_T]; by_cases hy : y ∈ T <;> simp [hy]
        · intro z _ hzy; dsimp [D_T]; simp [hzy]
        · intro h; exact absurd (Finset.mem_univ y) h
      have hsum_y : ∑ y : Idx q, (((U q)ᴴ * R * U q) * D_T) y y =
          ∑ y : Idx q, if y ∈ T then ((U q)ᴴ * R * U q) y y else 0 :=
        Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_apply]; exact hterm y
      rw [hsum_y, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.ofReal_sum]
      -- Compute `((U q)ᴴ * R * U q) y y = ∑ j ∈ J, ‖((U q)ᴴ * C) y j‖ ^ 2`
      have hdiag : ((U q)ᴴ * R * U q) y y = ∑ j ∈ J, ((‖((U q)ᴴ * C) y j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, hR_eq_C]
        have h1 : ∀ z : Idx q, (∑ x : Idx q, star (U q x y) * ∑ j ∈ J, C x j * star (C z j)) * U q z y =
            ∑ j ∈ J, (∑ x : Idx q, star (U q x y) * C x j) * (star (C z j) * U q z y) := by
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
      (∑ y : Idx q, if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0)
          ≤ ∑ y : Idx q, if y ∈ T then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j, hj, h1⟩
            · exact sq_nonneg _
            · exact le_rfl
      _ = ∑ y ∈ T, ‖((U q)ᴴ * C) y j‖ ^ 2 := by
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
      ∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y := by
    have h1 : (P_S * Q_T)ᴴ * (P_S * Q_T) = Q_T * P_S * Q_T := by
      calc (P_S * Q_T)ᴴ * (P_S * Q_T) = (Q_T * P_S) * (P_S * Q_T) := by
            rw [Matrix.conjTranspose_mul, hP_herm, hQ_herm]
        _ = Q_T * (P_S * P_S) * Q_T := by simp only [Matrix.mul_assoc]
        _ = Q_T * P_S * Q_T := by rw [hP_idem]
    have h2 : Matrix.trace (Q_T * P_S * Q_T) = Matrix.trace (P_S * Q_T) := by
      rw [Matrix.trace_mul_comm (Q_T * P_S) Q_T, ← Matrix.mul_assoc, hQ_idem,
        Matrix.trace_mul_comm Q_T P_S]
    rw [h1, h2]
    have htr_PQ : Matrix.trace (P_S * Q_T) = ((∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply]
      have ht : ∀ x : Idx q, (∑ z : Idx q, P_S x z * Q_T z x) =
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
      have hQxx : Q_T x x = ∑ y ∈ T, ((HelperGram.P q x y : ℝ) : ℂ) := by
        dsimp [Q_T]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hinner : ∀ z : Idx q,
            (∑ y : Idx q, U q x y * D_T y z) * star (U q x z) =
              if z ∈ T then ((HelperGram.P q x z : ℝ) : ℂ) else 0 := by
          intro z
          rw [Finset.sum_eq_single z]
          · dsimp [D_T]
            by_cases hz : z ∈ T
            · simp only [hz, and_self, ↓reduceIte, mul_one]
              change U q x z * star (U q x z) = ((HelperGram.P q x z : ℝ) : ℂ)
              rw [mul_star_eq_norm_sq_c, norm_sq_U_eq_P q x z]
            · simp [hz]
          · intro y _ hyz; dsimp [D_T]; simp [hyz]
          · intro h; exact absurd (Finset.mem_univ z) h
        simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hQxx
    rw [htr_PQ, Complex.ofReal_re]
  have hcross_le : (Matrix.trace (R * P_S * Q_T)).re ≤
      Real.sqrt r * Real.sqrt (∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y) := by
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
  have hrab : r * (a + b) ≤ r + 2 * Real.sqrt r * Real.sqrt (∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y) := by
    linarith
  -- Bound `∑_{x ∈ S, y ∈ T} P q x y / r` using `sum_P_sub_le` and `r² ≤ q⁵`
  have hST_bound : ∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y ≤
      r * (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ))) := by
    have hmix := sum_P_sub_le q S T
    have hST_prod : (S.card : ℝ) * (T.card : ℝ) ≤ (r / τ) ^ 2 := by
      have h1 := mul_le_mul hS_card hT_card (Nat.cast_nonneg _) (div_nonneg hr_pos.le hτ.le)
      nlinarith
    have hsqrt_ST : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ r / τ := by
      calc Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
          ≤ Real.sqrt ((r / τ) ^ 2) := Real.sqrt_le_sqrt hST_prod
        _ = r / τ := Real.sqrt_sq (div_nonneg hr_pos.le hτ.le)
    have hr_div_q3 : r / (q : ℝ) ^ 3 ≤ 1 / Real.sqrt (q : ℝ) := by
      have hsq : (r / (q : ℝ) ^ 3) ^ 2 ≤ (1 / Real.sqrt (q : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]
        rw [div_le_div_iff₀ (by positivity) hq_pos]
        have : r ^ 2 * (q : ℝ) ≤ (q : ℝ) ^ 5 * (q : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall hq_pos.le
        nlinarith [show (q : ℝ) ^ 5 * (q : ℝ) = ((q : ℝ) ^ 3) ^ 2 by ring]
      nlinarith [div_nonneg hr_pos.le (pow_nonneg hq_pos.le 3),
        div_nonneg zero_le_one (Real.sqrt_nonneg (q : ℝ))]
    have hterm1 : (S.card : ℝ) * (T.card : ℝ) / (q : ℝ) ^ 3 ≤
        r * (1 / (τ ^ 2 * Real.sqrt (q : ℝ))) := by
      calc (S.card : ℝ) * (T.card : ℝ) / (q : ℝ) ^ 3
          ≤ (r / τ) ^ 2 / (q : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right hST_prod (pow_nonneg hq_pos.le 3)
        _ = (r / τ ^ 2) * (r / (q : ℝ) ^ 3) := by ring
        _ ≤ (r / τ ^ 2) * (1 / Real.sqrt (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_div_q3 (div_nonneg hr_pos.le (sq_nonneg τ))
        _ = r * (1 / (τ ^ 2 * Real.sqrt (q : ℝ))) := by ring
    have hterm2 : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / Real.sqrt (q : ℝ) ≤
        r * (1 / (τ * Real.sqrt (q : ℝ))) := by
      calc Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / Real.sqrt (q : ℝ)
          ≤ (r / τ) / Real.sqrt (q : ℝ) :=
            div_le_div_of_nonneg_right hsqrt_ST (Real.sqrt_nonneg _)
        _ = r * (1 / (τ * Real.sqrt (q : ℝ))) := by ring
    linarith
  have hsqrt_le : Real.sqrt (∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y) ≤
      Real.sqrt r * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ))) := by
    rw [← Real.sqrt_mul hr_pos.le]
    exact Real.sqrt_le_sqrt hST_bound
  have hprod_le : 2 * Real.sqrt r * Real.sqrt (∑ x ∈ S, ∑ y ∈ T, HelperGram.P q x y) ≤
      r * (2 * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ)))) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg zero_le_two (Real.sqrt_nonneg r))
    have h2 : 2 * Real.sqrt r * (Real.sqrt r *
        Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ)))) =
        r * (2 * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ)))) := by
      calc 2 * Real.sqrt r * (Real.sqrt r *
            Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ))))
          = 2 * (Real.sqrt r * Real.sqrt r) *
            Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ))) := by ring
        _ = 2 * r * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ))) := by
            rw [Real.mul_self_sqrt hr_pos.le]
        _ = r * (2 * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ)))) := by
            ring
    linarith
  have hfinal : r * (a + b) ≤
      r * (1 + 2 * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ)))) := by
    linarith
  exact le_of_mul_le_mul_left hfinal hr_pos

/-! ### Section 4: Large-block branch (`q⁵ < r²`) -/

/-- Exact column `ℓ¹`-norm of `U q`: every column of `U q` has `q²` nonzero entries,
each of modulus `1 / q`, so `∑ x, ‖U q x y‖ = q`. -/
private lemma sum_norm_col_U (q : ℕ) [Fact q.Prime] (y : Idx q) :
    ∑ x : Idx q, ‖U q x y‖ = (q : ℝ) := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hnorm : ∀ x : Idx q, ‖U q x y‖ =
      if x.2.1 = y.1 * x.1 + y.2.1 then 1 / (q : ℝ) else 0 := by
    intro x
    have hsq := norm_sq_U_eq_P q x y
    simp only [HelperGram.P] at hsq
    split_ifs with h
    · have hsq' : ‖U q x y‖ ^ 2 = 1 / (q : ℝ) ^ 2 := by simpa [h] using hsq
      have h1 : (1 / (q : ℝ)) ^ 2 = 1 / (q : ℝ) ^ 2 := by ring
      nlinarith [norm_nonneg (U q x y), div_nonneg zero_le_one hq_pos.le, hsq', h1]
    · have hsq' : ‖U q x y‖ ^ 2 = 0 := by simpa [h] using hsq
      nlinarith [norm_nonneg (U q x y), hsq']
  simp_rw [hnorm]
  rcases y with ⟨m, b, s⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x1 : ZMod q,
      (∑ p : ZMod q × ZMod q, if p.1 = m * x1 + b then (1 : ℝ) / (q : ℝ) else 0) = 1 := by
    intro x1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (m * x1 + b)]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [ne_of_gt hq_pos]
    · intro x2 _ hx2; simp [hx2]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

/-- Large-block bound: for any block `(I, J)` of size `r = |I| = |J| ≥ 1`,
`a + b ≤ 1 + 2 * q / (τ * √r)`. -/
private lemma large_block_bound (q : ℕ) [Fact q.Prime]
    (B C : Matrix (Idx q) (Idx q) ℂ) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (I J : Finset (Idx q)) (hI_ne : I.Nonempty) (hcard : I.card = J.card)
    (hflat : ∀ k ∈ I, ∀ j ∈ J, ‖(Bᴴ * C) k j‖ ^ 2 = 1 / (I.card : ℝ))
    (hzero_right : ∀ k ∈ I, ∀ l : Idx q, l ∉ J → (Bᴴ * C) k l = 0)
    (_hzero_left : ∀ k : Idx q, ∀ j ∈ J, k ∉ I → (Bᴴ * C) k j = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    let r : ℝ := (I.card : ℝ)
    let a : ℝ := (∑ k ∈ I, ∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0) / r
    let b : ℝ := (∑ j ∈ J, ∑ y : Idx q, if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0) / r
    a + b ≤ 1 + 2 * (q : ℝ) / (τ * Real.sqrt r) := by
  intro r a b
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hr_pos : 0 < r := Nat.cast_pos.mpr hI_ne.card_pos
  have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
  have hU_right : U q * (U q)ᴴ = 1 := unitary_mul_conjTranspose (U q) hU
  let W : Matrix (Idx q) (Idx q) ℂ := Bᴴ * C
  have hW : Wᴴ * W = 1 := by
    calc Wᴴ * W = (Cᴴ * B) * (Bᴴ * C) := by
          simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Cᴴ * (B * Bᴴ) * C := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_mul_conjTranspose B hB]; simpa using hC
  have hW_right : W * Wᴴ = 1 := unitary_mul_conjTranspose W hW
  -- Heavy truncated matrices `X`, `Y`, `C_J`, and flat block unitary `H`
  let X : Matrix (Idx q) (Idx q) ℂ := fun x k => if k ∈ I ∧ τ ≤ ‖B x k‖ ^ 2 then B x k else 0
  let Y : Matrix (Idx q) (Idx q) ℂ := fun y j =>
    if j ∈ J ∧ τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ((U q)ᴴ * C) y j else 0
  let C_J : Matrix (Idx q) (Idx q) ℂ := fun x j => if j ∈ J then C x j else 0
  let H : Matrix (Idx q) (Idx q) ℂ := fun k j => if k ∈ I ∧ j ∈ J then W k j else 0
  let UY : Matrix (Idx q) (Idx q) ℂ := U q * Y
  let XH : Matrix (Idx q) (Idx q) ℂ := X * H
  -- Frobenius norm identities
  have hCJ_frob : Matrix.trace (C_Jᴴ * C_J) = (r : ℂ) := by
    have h := frobSq_eq_re_trace C_J
    have h1 : Matrix.trace (C_Jᴴ * C_J) = ((∑ x : Idx q, ∑ j : Idx q, ‖C_J x j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, ← star_mul_eq_norm_sq_c]
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ j : Idx q, ∑ x : Idx q, ‖C_J x j‖ ^ 2 = r := by
      have ht : ∀ j : Idx q, ∑ x : Idx q, ‖C_J x j‖ ^ 2 = if j ∈ J then 1 else 0 := by
        intro j
        by_cases hj : j ∈ J
        · simp [C_J, hj, sum_norm_sq_col_unitary C hC j]
        · simp [C_J, hj]
      simp_rw [ht, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← hcard]
      rfl
    rw [h2]
  have hXH_frob : Matrix.trace (XHᴴ * XH) = ((r * a : ℝ) : ℂ) := by
    let P_I : Matrix (Idx q) (Idx q) ℂ := fun k k' => if k = k' ∧ k ∈ I then 1 else 0
    have hHH : H * Hᴴ = P_I := by
      ext k k'
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      dsimp [H, P_I]
      change ∑ j : Idx q, (if k ∈ I ∧ j ∈ J then W k j else 0) *
          star (if k' ∈ I ∧ j ∈ J then W k' j else 0) =
        if k = k' ∧ k ∈ I then 1 else 0
      by_cases hk : k ∈ I
      · by_cases hk' : k' ∈ I
        · have hsub : ∑ j : Idx q, (if k ∈ I ∧ j ∈ J then W k j else 0) *
              star (if k' ∈ I ∧ j ∈ J then W k' j else 0) = (W * Wᴴ) k k' := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∈ J
            · simp [hk, hk', hj, Matrix.conjTranspose_apply]
            · simp [hj, W, hzero_right k hk j hj]
          rw [hsub, hW_right, Matrix.one_apply]
          by_cases hkk' : k = k' <;> simp [hkk', hk, hk']
        · have hzero : ∑ j : Idx q, (if k ∈ I ∧ j ∈ J then W k j else 0) *
              star (if k' ∈ I ∧ j ∈ J then W k' j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => by simp [hk']
          rw [hzero]
          have hne : k ≠ k' := fun h => hk' (h ▸ hk)
          simp [hne]
      · have hzero : ∑ j : Idx q, (if k ∈ I ∧ j ∈ J then W k j else 0) *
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
    have hra : r * a = ∑ k ∈ I, ∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 := by
      dsimp [a]; field_simp [ne_of_gt hr_pos]
    have h1 : Matrix.trace (Xᴴ * X) = ((∑ x : Idx q, ∑ k : Idx q, ‖X x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, ← star_mul_eq_norm_sq_c]
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, hra, Finset.sum_comm]
    congr 1
    have ht : ∀ k : Idx q, ∑ x : Idx q, ‖X x k‖ ^ 2 =
        if k ∈ I then ∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 else 0 := by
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
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U q)ᴴ (U q), hU,
        Matrix.one_mul]
    rw [htr]
    have hrb : r * b = ∑ j ∈ J, ∑ y : Idx q,
        if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0 := by
      dsimp [b]; field_simp [ne_of_gt hr_pos]
    have h1 : Matrix.trace (Yᴴ * Y) = ((∑ y : Idx q, ∑ j : Idx q, ‖Y y j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, ← star_mul_eq_norm_sq_c]
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, hrb, Finset.sum_comm]
    congr 1
    have ht : ∀ j : Idx q, ∑ y : Idx q, ‖Y y j‖ ^ 2 =
        if j ∈ J then ∑ y : Idx q,
          if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0 else 0 := by
      intro j
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hτy : τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 <;> simp [Y, hj, hτy]
      · simp [Y, hj]
    simp_rw [ht, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hCJ_XH : Matrix.trace (C_Jᴴ * XH) = ((r * a : ℝ) : ℂ) := by
    have h1 : Matrix.trace (C_Jᴴ * XH) = Matrix.trace ((H * C_Jᴴ) * X) := by
      dsimp [XH]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (C_Jᴴ * X) H, Matrix.mul_assoc]
    rw [h1]
    have hHCJ : ∀ k ∈ I, ∀ x : Idx q, (H * C_Jᴴ) k x = star (B x k) := by
      intro k hk x
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      dsimp [H, C_J]
      change ∑ j : Idx q, (if k ∈ I ∧ j ∈ J then W k j else 0) *
          star (if j ∈ J then C x j else 0) = star (B x k)
      have hsum : ∑ j : Idx q, (if k ∈ I ∧ j ∈ J then W k j else 0) *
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
    have hra : r * a = ∑ k ∈ I, ∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 := by
      dsimp [a]; field_simp [ne_of_gt hr_pos]
    rw [hra, Complex.ofReal_sum]
    have ht : ∀ k : Idx q, ∑ x : Idx q, (H * C_Jᴴ) k x * X x k =
        if k ∈ I then ((∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 : ℝ) : ℂ) else 0 := by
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
    have hsum_k : ∑ k : Idx q, (H * C_Jᴴ * X) k k =
        ∑ k : Idx q, if k ∈ I then ((∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 : ℝ) : ℂ) else 0 :=
      Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply]; exact ht k
    rw [hsum_k, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hCJ_UY : Matrix.trace (C_Jᴴ * UY) = ((r * b : ℝ) : ℂ) := by
    have h1 : Matrix.trace (C_Jᴴ * UY) = Matrix.trace ((((U q)ᴴ * C_J)ᴴ) * Y) := by
      dsimp [UY]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1]
    have hrb : r * b = ∑ j ∈ J, ∑ y : Idx q,
        if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0 := by
      dsimp [b]; field_simp [ne_of_gt hr_pos]
    rw [hrb, Complex.ofReal_sum]
    have ht : ∀ j : Idx q, ∑ y : Idx q, star (((U q)ᴴ * C_J) y j) * Y y j =
        if j ∈ J then ((∑ y : Idx q,
          if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0 : ℝ) : ℂ) else 0 := by
      intro j
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceIte, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hUCJ : ((U q)ᴴ * C_J) y j = ((U q)ᴴ * C) y j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [C_J]; simp [hj]
        rw [hUCJ]
        by_cases hτy : τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2
        · dsimp [Y]; simp only [hj, hτy, and_self, ↓reduceIte]
          exact star_mul_eq_norm_sq_c (((U q)ᴴ * C) y j)
        · dsimp [Y]; simp [hj, hτy]
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        dsimp [Y]; simp [hj]
    rw [Matrix.trace]
    simp only [Matrix.diag]
    have hsum_j : ∑ j : Idx q, ((((U q)ᴴ * C_J)ᴴ) * Y) j j =
        ∑ j : Idx q, if j ∈ J then ((∑ y : Idx q,
          if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0 : ℝ) : ℂ) else 0 :=
      Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
        exact ht j
    rw [hsum_j, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Expand `0 ≤ ‖C_J - XH - UY‖_F²`
  let Z : Matrix (Idx q) (Idx q) ℂ := C_J - XH - UY
  have hZ_nonneg : 0 ≤ (Matrix.trace (Zᴴ * Z)).re := frobSq_nonneg Z
  have hconj_tr : ∀ A D : Matrix (Idx q) (Idx q) ℂ,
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
  have hXH_entry : ∀ x : Idx q, ∀ j ∈ J, ‖XH x j‖ ≤ 1 / (Real.sqrt r * Real.sqrt τ) := by
    intro x j hj
    have hsum_eq' : XH x j = ∑ k ∈ I, X x k * W k j := by
      dsimp [XH]
      rw [Matrix.mul_apply]
      have ht : ∀ k : Idx q, X x k * H k j =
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
        _ ≤ (∑ k : Idx q, ‖B x k‖ ^ 2) / Real.sqrt τ := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg τ)
          calc ∑ k ∈ I, ‖X x k‖ ^ 2 ≤ ∑ k ∈ I, ‖B x k‖ ^ 2 :=
                Finset.sum_le_sum fun k hk => by
                  by_cases hτx : τ ≤ ‖B x k‖ ^ 2 <;> simp [X, hk, hτx]
            _ ≤ ∑ k : Idx q, ‖B x k‖ ^ 2 :=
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
  have hUY_col_l1 : ∀ j ∈ J, ∑ x : Idx q, ‖UY x j‖ ≤ (q : ℝ) / Real.sqrt τ := by
    intro j hj
    have hUC : ((U q)ᴴ * C)ᴴ * ((U q)ᴴ * C) = 1 := by
      calc ((U q)ᴴ * C)ᴴ * ((U q)ᴴ * C) = (Cᴴ * U q) * ((U q)ᴴ * C) := by
            simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = Cᴴ * (U q * (U q)ᴴ) * C := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU_right]; simpa using hC
    have hY_l1 : ∑ y : Idx q, ‖Y y j‖ ≤ 1 / Real.sqrt τ := by
      calc
        ∑ y : Idx q, ‖Y y j‖ ≤ ∑ y : Idx q, ‖Y y j‖ ^ 2 / Real.sqrt τ := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hτy : τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2
          · simp only [Y, hj, hτy, and_self, ↓reduceIte]
            have hsqrt_le : Real.sqrt τ ≤ ‖((U q)ᴴ * C) y j‖ := by
              rw [← Real.sqrt_sq (norm_nonneg _)]
              exact Real.sqrt_le_sqrt hτy
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hτ)]
            nlinarith [norm_nonneg (((U q)ᴴ * C) y j)]
          · simp [Y, hj, hτy]
        _ = (∑ y : Idx q, ‖Y y j‖ ^ 2) / Real.sqrt τ := by rw [Finset.sum_div]
        _ ≤ (∑ y : Idx q, ‖((U q)ᴴ * C) y j‖ ^ 2) / Real.sqrt τ := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg τ)
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hτy : τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 <;> simp [Y, hj, hτy]
        _ = 1 / Real.sqrt τ := by rw [sum_norm_sq_col_unitary ((U q)ᴴ * C) hUC j]
    calc
      ∑ x : Idx q, ‖UY x j‖
          ≤ ∑ x : Idx q, ∑ y : Idx q, ‖U q x y‖ * ‖Y y j‖ := by
            refine Finset.sum_le_sum fun x _ => ?_
            simp only [UY, Matrix.mul_apply]
            calc ‖∑ y : Idx q, U q x y * Y y j‖
                ≤ ∑ y : Idx q, ‖U q x y * Y y j‖ := norm_sum_le _ _
              _ = ∑ y : Idx q, ‖U q x y‖ * ‖Y y j‖ := by
                  refine Finset.sum_congr rfl fun y _ => norm_mul _ _
      _ = ∑ y : Idx q, (∑ x : Idx q, ‖U q x y‖) * ‖Y y j‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      _ = (q : ℝ) * ∑ y : Idx q, ‖Y y j‖ := by
            simp_rw [sum_norm_col_U q]
            rw [← Finset.mul_sum]
      _ ≤ (q : ℝ) * (1 / Real.sqrt τ) := mul_le_mul_of_nonneg_left hY_l1 hq_pos.le
      _ = (q : ℝ) / Real.sqrt τ := by ring
  have hcross_bound : (Matrix.trace (XHᴴ * UY)).re ≤ r * ((q : ℝ) / (τ * Real.sqrt r)) := by
    have hre : (Matrix.trace (XHᴴ * UY)).re ≤ ‖Matrix.trace (XHᴴ * UY)‖ := Complex.re_le_norm _
    have htr_sum : Matrix.trace (XHᴴ * UY) = ∑ j ∈ J, ∑ x : Idx q, star (XH x j) * UY x j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_
      have hUY0 : ∀ x : Idx q, UY x j = 0 := fun x => by
        dsimp [UY]
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        dsimp [Y]; simp [hj]
      refine Finset.sum_eq_zero fun x _ => by rw [hUY0 x, mul_zero]
    have hnorm_le : ‖Matrix.trace (XHᴴ * UY)‖ ≤ r * ((q : ℝ) / (τ * Real.sqrt r)) := by
      rw [htr_sum]
      calc
        ‖∑ j ∈ J, ∑ x : Idx q, star (XH x j) * UY x j‖
            ≤ ∑ j ∈ J, ‖∑ x : Idx q, star (XH x j) * UY x j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ J, ∑ x : Idx q, ‖XH x j‖ * ‖UY x j‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc ‖∑ x : Idx q, star (XH x j) * UY x j‖
                ≤ ∑ x : Idx q, ‖star (XH x j) * UY x j‖ := norm_sum_le _ _
              _ = ∑ x : Idx q, ‖XH x j‖ * ‖UY x j‖ := by
                  refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
        _ ≤ ∑ j ∈ J, ∑ x : Idx q, (1 / (Real.sqrt r * Real.sqrt τ)) * ‖UY x j‖ := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (hXH_entry x j hj) (norm_nonneg _)
        _ = ∑ j ∈ J, (1 / (Real.sqrt r * Real.sqrt τ)) * ∑ x : Idx q, ‖UY x j‖ := by
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
        _ ≤ ∑ _j ∈ J, (1 / (Real.sqrt r * Real.sqrt τ)) * ((q : ℝ) / Real.sqrt τ) := by
            refine Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (hUY_col_l1 j hj)
                (div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg τ)))
        _ = r * ((1 / (Real.sqrt r * Real.sqrt τ)) * ((q : ℝ) / Real.sqrt τ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← hcard]
        _ = r * ((q : ℝ) / (τ * Real.sqrt r)) := by
            congr 1
            rw [div_mul_div_comm, one_mul,
              show Real.sqrt r * Real.sqrt τ * Real.sqrt τ = (Real.sqrt τ) ^ 2 * Real.sqrt r by ring,
              Real.sq_sqrt hτ.le]
    exact le_trans hre hnorm_le
  have hfinal : r * (a + b) ≤ r * (1 + 2 * (q : ℝ) / (τ * Real.sqrt r)) := by
    have h1 : r * (a + b) ≤ r + 2 * (r * ((q : ℝ) / (τ * Real.sqrt r))) := by linarith
    have h2 : r * (1 + 2 * (q : ℝ) / (τ * Real.sqrt r)) =
        r + 2 * (r * ((q : ℝ) / (τ * Real.sqrt r))) := by ring
    linarith
  exact le_of_mul_le_mul_left hfinal hr_pos

/-! ### Section 5: Main asymptotic lower bound across all block ranks -/

/-- Universal asymptotic lower bound for arbitrary commuting unitary pinching pairs
`(pinchOp B, pinchOp C)` on the prime affine-plane family `(1, U q)`, with no
common-basis, block-rank, flatness, or support assumptions. -/
theorem affine_commuting_pair_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      ∀ B C : Matrix (Idx q) (Idx q) ℂ,
        Bᴴ * B = 1 → Cᴴ * C = 1 →
        pinchOp B * pinchOp C = pinchOp C * pinchOp B →
          Real.sqrt 3 / 2 - ε ≤
            max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
                ‖pinchOp (U q) - pinchOp C‖ := by
  by_cases hc : Real.sqrt 3 / 2 - ε ≤ 0
  · refine ⟨0, fun q _ _ B C _ _ _ => ?_⟩
    exact le_trans hc (le_max_of_le_left (norm_nonneg _))
  · push Not at hc
    set c : ℝ := Real.sqrt 3 / 2 - ε with hc_def
    have hc_pos : 0 < c := hc
    have hc_lt : c < Real.sqrt 3 / 2 := by linarith
    have hc_sq_lt : c ^ 2 < 3 / 4 := by
      have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      nlinarith [hc_pos, hc_lt]
    set δ : ℝ := 3 / 4 - c ^ 2 with hδ_def
    have hδ_pos : 0 < δ := by linarith
    set τ : ℝ := δ / 2 with hτ_def
    have hτ_pos : 0 < τ := by linarith
    set m : ℝ := min 1 (δ / 2) with hm_def
    have hm_pos : 0 < m := lt_min one_pos (by linarith)
    let Q₁ : ℝ := (4 * (1 / τ ^ 2 + 1 / τ) / m ^ 2) ^ 2
    let Q₂ : ℝ := 16 / (τ ^ 4 * m ^ 4)
    refine ⟨Nat.ceil (max Q₁ Q₂) + 1, fun q _ hq B C hB hC hcomm => ?_⟩
    have hq_prime : q.Prime := Fact.out
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
    have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
    have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
    set D : ℝ := max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
        ‖pinchOp (U q) - pinchOp C‖ with hD_def
    have hD_nonneg : 0 ≤ D := le_max_of_le_left (norm_nonneg _)
    have hD1 : ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖ ≤ D := le_max_left _ _
    have hD2 : ‖pinchOp (U q) - pinchOp C‖ ≤ D := le_max_right _ _
    -- Extract flat common block `(I, J)` from `pinchOp B * pinchOp C = pinchOp C * pinchOp B`
    obtain ⟨I, J, hI_ne, hJ_ne, hcard, hflat, hzero_right, hzero_left⟩ :=
      exists_flat_common_block B C hB hC hcomm
    let r : ℝ := (I.card : ℝ)
    have hr_pos : 0 < r := Nat.cast_pos.mpr hI_ne.card_pos
    let a : ℝ := (∑ k ∈ I, ∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0) / r
    let b : ℝ := (∑ j ∈ J, ∑ y : Idx q,
      if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0) / r
    -- Lower bound `2 * √(max 0 (1 - D² - τ)) ≤ a + b`
    have ha_ge : Real.sqrt (max 0 (1 - D ^ 2 - τ)) ≤ a := by
      dsimp [a]
      rw [le_div_iff₀ hr_pos]
      calc Real.sqrt (max 0 (1 - D ^ 2 - τ)) * r
          = ∑ _k ∈ I, Real.sqrt (max 0 (1 - D ^ 2 - τ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ I, ∑ x : Idx q, if τ ≤ ‖B x k‖ ^ 2 then ‖B x k‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hcoll : 1 - D ^ 2 ≤ ∑ x : Idx q, ‖B x k‖ ^ 4 := by
              simpa using col_collision_sum_ge_of_opNorm_le 1 B hI hB hD1 k
            exact heavy_mass_ge_sqrt (fun x => B x k) (sum_norm_sq_col_unitary B hB k) hτ_pos hcoll
    have hb_ge : Real.sqrt (max 0 (1 - D ^ 2 - τ)) ≤ b := by
      have hUC : ((U q)ᴴ * C)ᴴ * ((U q)ᴴ * C) = 1 := by
        calc ((U q)ᴴ * C)ᴴ * ((U q)ᴴ * C) = (Cᴴ * U q) * ((U q)ᴴ * C) := by
              simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          _ = Cᴴ * (U q * (U q)ᴴ) * C := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [unitary_mul_conjTranspose (U q) hU]; simpa using hC
      dsimp [b]
      rw [le_div_iff₀ hr_pos]
      calc Real.sqrt (max 0 (1 - D ^ 2 - τ)) * r
          = ∑ _j ∈ J, Real.sqrt (max 0 (1 - D ^ 2 - τ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← hcard, mul_comm]
        _ ≤ ∑ j ∈ J, ∑ y : Idx q,
              if τ ≤ ‖((U q)ᴴ * C) y j‖ ^ 2 then ‖((U q)ᴴ * C) y j‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hcoll : 1 - D ^ 2 ≤ ∑ y : Idx q, ‖((U q)ᴴ * C) y j‖ ^ 4 :=
              col_collision_sum_ge_of_opNorm_le (U q) C hU hC hD2 j
            exact heavy_mass_ge_sqrt (fun y => ((U q)ᴴ * C) y j)
              (sum_norm_sq_col_unitary ((U q)ᴴ * C) hUC j) hτ_pos hcoll
    -- Upper bound `a + b ≤ 1 + m` in both branches `r² ≤ q⁵` and `q⁵ < r²`
    have hq_ge_max : max Q₁ Q₂ ≤ (q : ℝ) := by
      have hceil : max Q₁ Q₂ ≤ (Nat.ceil (max Q₁ Q₂) : ℝ) := Nat.le_ceil _
      have hq' : (Nat.ceil (max Q₁ Q₂) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _) hq)
      linarith
    have hab_le : a + b ≤ 1 + m := by
      by_cases hsmall : r ^ 2 ≤ (q : ℝ) ^ 5
      · have hsb := small_block_bound q B C hB hC I J hI_ne hcard hzero_right hzero_left hτ_pos hsmall
        have hq_ge1 : Q₁ ≤ (q : ℝ) := le_trans (le_max_left _ _) hq_ge_max
        have hsqrtq_ge : 4 * (1 / τ ^ 2 + 1 / τ) / m ^ 2 ≤ Real.sqrt (q : ℝ) := by
          have hnonneg : 0 ≤ 4 * (1 / τ ^ 2 + 1 / τ) / m ^ 2 := by positivity
          calc 4 * (1 / τ ^ 2 + 1 / τ) / m ^ 2
              = Real.sqrt Q₁ := (Real.sqrt_sq hnonneg).symm
            _ ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hq_ge1
        have hinner_le : 1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ)) ≤
            (m / 2) ^ 2 := by
          have hrewrite : 1 / (τ ^ 2 * Real.sqrt (q : ℝ)) + 1 / (τ * Real.sqrt (q : ℝ)) =
              (1 / τ ^ 2 + 1 / τ) / Real.sqrt (q : ℝ) := by ring
          rw [hrewrite, div_le_iff₀ (Real.sqrt_pos.mpr hq_pos)]
          have hmul := (div_le_iff₀ (sq_pos_of_pos hm_pos)).mp hsqrtq_ge
          nlinarith
        have h2sqrt : 2 * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) +
            1 / (τ * Real.sqrt (q : ℝ))) ≤ m := by
          calc 2 * Real.sqrt (1 / (τ ^ 2 * Real.sqrt (q : ℝ)) +
                1 / (τ * Real.sqrt (q : ℝ)))
              ≤ 2 * Real.sqrt ((m / 2) ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner_le) zero_le_two
            _ = 2 * (m / 2) := by rw [Real.sqrt_sq (by positivity)]
            _ = m := by ring
        linarith
      · push Not at hsmall
        have hlb := large_block_bound q B C hB hC I J hI_ne hcard hflat hzero_right hzero_left hτ_pos
        have hq_ge2 : Q₂ ≤ (q : ℝ) := le_trans (le_max_right _ _) hq_ge_max
        have herr_le : 2 * (q : ℝ) / (τ * Real.sqrt r) ≤ m := by
          have hnonneg : 0 ≤ 2 * (q : ℝ) / (τ * Real.sqrt r) := by positivity
          have hpow4 : (2 * (q : ℝ) / (τ * Real.sqrt r)) ^ 4 ≤ m ^ 4 := by
            have h1 : (2 * (q : ℝ) / (τ * Real.sqrt r)) ^ 4 =
                16 * (q : ℝ) ^ 4 / (τ ^ 4 * r ^ 2) := by
              rw [div_pow, mul_pow, mul_pow,
                show (Real.sqrt r) ^ 4 = ((Real.sqrt r) ^ 2) ^ 2 by ring,
                Real.sq_sqrt hr_pos.le]
              ring
            rw [h1, div_le_iff₀ (by positivity)]
            have hq2_mul : 16 ≤ (q : ℝ) * (τ ^ 4 * m ^ 4) := by
              have h := (div_le_iff₀ (by positivity : 0 < τ ^ 4 * m ^ 4)).mp hq_ge2
              linarith
            have hq5_le : (q : ℝ) ^ 5 ≤ r ^ 2 := hsmall.le
            have hstep1 : 16 * (q : ℝ) ^ 4 ≤ (τ ^ 4 * m ^ 4) * (q : ℝ) ^ 5 := by
              calc 16 * (q : ℝ) ^ 4
                  ≤ ((q : ℝ) * (τ ^ 4 * m ^ 4)) * (q : ℝ) ^ 4 :=
                    mul_le_mul_of_nonneg_right hq2_mul (pow_nonneg hq_pos.le 4)
                _ = (τ ^ 4 * m ^ 4) * (q : ℝ) ^ 5 := by ring
            have hstep2 : (τ ^ 4 * m ^ 4) * (q : ℝ) ^ 5 ≤ m ^ 4 * (τ ^ 4 * r ^ 2) := by
              have := mul_le_mul_of_nonneg_left hq5_le (by positivity : 0 ≤ τ ^ 4 * m ^ 4)
              linarith
            linarith
          have hpow2 : (2 * (q : ℝ) / (τ * Real.sqrt r)) ^ 2 ≤ m ^ 2 := by
            nlinarith [sq_nonneg (2 * (q : ℝ) / (τ * Real.sqrt r)), sq_nonneg m, hpow4]
          nlinarith [hnonneg, hm_pos, hpow2]
        linarith
    -- Combine `2 * √(max 0 (1 - D² - τ)) ≤ a + b ≤ 1 + m` to conclude `c ≤ D`
    have hsqrt_le : Real.sqrt (max 0 (1 - D ^ 2 - τ)) ≤ (1 + m) / 2 := by linarith
    have hsq_le : 1 - D ^ 2 - τ ≤ ((1 + m) / 2) ^ 2 := by
      calc 1 - D ^ 2 - τ ≤ max 0 (1 - D ^ 2 - τ) := le_max_right _ _
        _ = (Real.sqrt (max 0 (1 - D ^ 2 - τ))) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
        _ ≤ ((1 + m) / 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hm_le_one : m ≤ 1 := min_le_left _ _
    have hm_le_half_δ : m ≤ δ / 2 := min_le_right _ _
    have hbound_le : ((1 + m) / 2) ^ 2 + τ ≤ 1 - c ^ 2 := by
      have hm_sq : m ^ 2 ≤ m := by rw [sq]; exact mul_le_of_le_one_right hm_pos.le hm_le_one
      have hexp : ((1 + m) / 2) ^ 2 + τ = 1 / 4 + m / 2 + m ^ 2 / 4 + δ / 2 := by
        rw [hτ_def]; ring
      have hδ_eq : 1 / 4 + δ = 1 - c ^ 2 := by rw [hδ_def]; ring
      linarith
    have hD_sq : c ^ 2 ≤ D ^ 2 := by linarith
    have hle : c ≤ D := by
      by_contra hlt
      push Not at hlt
      have : D ^ 2 < c ^ 2 := sq_lt_sq' (by linarith) hlt
      linarith
    exact hle

end HelperCommutingPair
