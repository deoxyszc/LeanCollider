import HelperMidpoint

namespace HelperScaleCut

open scoped BigOperators Matrix
open HelperMidpoint

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

lemma sum_norm_sq_col_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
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

lemma sum_norm_sq_row_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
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
