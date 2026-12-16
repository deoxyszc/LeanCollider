import HelperMidpoint
import HelperScaleCut
import HelperRankTail

open scoped BigOperators Matrix
open Matrix HelperMidpoint HelperScaleCut HelperRankTail

/-!
# D-007.11: Localized Multiscale Balanced-Coloring Rank-Tail Bounds for Commuting MASA Repairs

This file removes the global block-rank bound from D-007.10 by proving a localized
low-rank dimension distribution bound for near-optimal commuting MASA repairs:

1. `localized_multiscale_skew_bound`: a pure matrix bridge requiring no sparsity, distance,
   or commutation hypotheses. For any unitary matrices `U, K`, monomial unitaries `P, Q`,
   `λ`-mixing `U`, color-balanced row partition `c : ι → Fin m` (`m ≥ 2`), multiscale
   separation `δ ≥ 0`, and equicardinal `S, T` isolating `K` on `S × Tᶜ` and `Sᶜ × T` with
   row support `≤ R` on `S` and column support `≤ R` on `T`, setting `s = |S| / n` and
   `V = Pᴴ * U * Q * Kᴴ` gives
   `n * s * (s - R / m) ≤ frobNormSq (V + Vᴴ) / 2 + 2 * n * s * R * δ + n * λ * s * (1 - s)`.
2. `multiscale_repair_rank_tail`: for an absolute constant `A > 0` (`A = A₀ / 2` from
   `HelperMidpoint.all_rank_midpoint_skew_rigidity_core`), any near-optimal commuting MASA
   repair (`repairDist U D G ^ 2 ≤ 3 / 4 + t`) of a `t⁵`-mixing, column-sparse unitary `U`
   with a multiscale balanced row coloring forces
   `s * (s - R / m) ≤ A * t + 2 * s * R * δ + t ^ 5 * s * (1 - s)`
   for every threshold `R ≥ 1`, where `K = Dᴴ * G`, `S = {i | #supp(K(i, ·)) ≤ R}`, and
   `s = |S| / n`, without any global support bound or extra block-structure assumption.
3. `multiscale_repair_rank_tail_explicit`: under the same hypotheses, deduces the explicit
   rank-tail bound `s ≤ R / m + 2 * R * δ + t ^ 5 + Real.sqrt (A * t)` without dividing by `s`.
-/

/-- Pure matrix localized multiscale skew-Hermitian energy bridge: requires `λ`-mixing,
color-balanced columns, multiscale row separation, and isolation of `K` on `S × Tᶜ` and
`Sᶜ × T` with `S`-row and `T`-column support `≤ R`, with no sparsity, distance, or
commutation hypotheses. -/
theorem localized_multiscale_skew_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U K P Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hK : Kᴴ * K = 1)
    (hP : IsMonomialUnitary P) (hQ : IsMonomialUnitary Q)
    {m R : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R)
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
      frobNormSq (V + Vᴴ) / 2 + 2 * n * s * (R : ℝ) * δ + n * lam * s * (1 - s) :=
  localized_multiscale_skew_bound_core U K P Q hU hK hP hQ hm hR c hδ hlam hmix hbal hsep
    S T hcard hST hScT hK_row hK_col

/-- Main theorem: without any global block-rank bound or extra block-structure assumption,
near-optimal commuting MASA repairs of `t⁵`-mixing, column-sparse unitaries with a multiscale
balanced row coloring satisfy the quadratic low-rank dimension distribution bound
`s * (s - R / m) ≤ A * t + 2 * s * R * δ + t ^ 5 * s * (1 - s)` for an absolute constant
`A > 0` and every `R ≥ 1`. -/
theorem multiscale_repair_rank_tail :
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
        ∀ {m R : ℕ}, 2 ≤ m → 1 ≤ R →
        ∀ (c : ι → Fin m) {δ : ℝ}, 0 ≤ δ →
        (∀ (a : Fin m) (j : ι),
          ∑ i ∈ Finset.univ.filter (fun i : ι => c i = a), ‖U i j‖ ^ 2 = 1 / (m : ℝ)) →
        (∀ i k j : ι, c i < c k → (∑ l : ι, ‖U i l‖) * ‖U k j‖ ≤ δ) →
        let K : Matrix ι ι ℂ := Dᴴ * G
        let S : Finset ι := Finset.univ.filter fun i : ι =>
          (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R
        let s : ℝ := (S.card : ℝ) / (Fintype.card ι : ℝ)
        s * (s - (R : ℝ) / (m : ℝ)) ≤
          A * t + 2 * s * (R : ℝ) * δ + t ^ 5 * s * (1 - s) := by
  obtain ⟨A₀, hA₀_pos, hrigid⟩ := all_rank_midpoint_skew_rigidity_core
  refine ⟨A₀ / 2, by linarith, ?_⟩
  intro ι _ _ _ U D G hU hD hG t ht0 ht1 hmix hsp hcomm hdist
    m R hm hR c δ hδ hbal hsep K S s
  obtain ⟨P, Q, hP, hQ, hdef⟩ := hrigid U D G hU hD hG ht0 ht1 hmix hsp hcomm hdist
  dsimp only at hdef
  have hK_unit : Kᴴ * K = 1 := by
    have hD_mul : D * Dᴴ = 1 := unitary_mul_conjTranspose D hD
    calc
      Kᴴ * K = Gᴴ * (D * Dᴴ) * G := by
        simp [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hG]
  obtain ⟨hcard, hST, hScT, hK_row, hK_col⟩ :=
    isolated_support_of_commuting_pinchOp D G hD hG hcomm R
  have ht5_nn : 0 ≤ t ^ 5 := pow_nonneg ht0.le 5
  have hbridge := localized_multiscale_skew_bound U K P Q hU hK_unit hP hQ hm hR c hδ ht5_nn
    hmix hbal hsep S
    (Finset.univ.filter fun j : ι => (Finset.univ.filter fun i : ι => K i j ≠ 0).card ≤ R)
    hcard hST hScT hK_row hK_col
  dsimp only at hbridge
  have hmid_nn : 0 ≤ frobNormSq (D - (1 / (Real.sqrt 2 : ℂ)) • (P + U * Q * (Dᴴ * G)ᴴ)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hskew_le :
      frobNormSq (Pᴴ * U * Q * Kᴴ + (Pᴴ * U * Q * Kᴴ)ᴴ) ≤
        A₀ * (Fintype.card ι : ℝ) * t := by
    change frobNormSq (Pᴴ * U * Q * (Dᴴ * G)ᴴ + (Pᴴ * U * Q * (Dᴴ * G)ᴴ)ᴴ) ≤ _
    linarith
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hmul_le :
      (Fintype.card ι : ℝ) * (s * (s - (R : ℝ) / (m : ℝ))) ≤
        (Fintype.card ι : ℝ) * ((A₀ / 2) * t + 2 * s * (R : ℝ) * δ + t ^ 5 * s * (1 - s)) := by
    have h1 : (Fintype.card ι : ℝ) * (s * (s - (R : ℝ) / (m : ℝ))) =
        (Fintype.card ι : ℝ) * s * (s - (R : ℝ) / (m : ℝ)) := by ring
    rw [h1]
    linarith
  exact le_of_mul_le_mul_left hmul_le hn_pos

/-- Explicit rank-tail corollary: under the hypotheses of `multiscale_repair_rank_tail`, the
low-rank fraction `s = |S| / n` satisfies `s ≤ R / m + 2 * R * δ + t ^ 5 + Real.sqrt (A * t)`
without dividing by `s` (valid for all `s ∈ [0, 1]`, including `s = 0`). -/
theorem multiscale_repair_rank_tail_explicit :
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
        ∀ {m R : ℕ}, 2 ≤ m → 1 ≤ R →
        ∀ (c : ι → Fin m) {δ : ℝ}, 0 ≤ δ →
        (∀ (a : Fin m) (j : ι),
          ∑ i ∈ Finset.univ.filter (fun i : ι => c i = a), ‖U i j‖ ^ 2 = 1 / (m : ℝ)) →
        (∀ i k j : ι, c i < c k → (∑ l : ι, ‖U i l‖) * ‖U k j‖ ≤ δ) →
        let K : Matrix ι ι ℂ := Dᴴ * G
        let S : Finset ι := Finset.univ.filter fun i : ι =>
          (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R
        let s : ℝ := (S.card : ℝ) / (Fintype.card ι : ℝ)
        s ≤ (R : ℝ) / (m : ℝ) + 2 * (R : ℝ) * δ + t ^ 5 + Real.sqrt (A * t) := by
  obtain ⟨A, hA_pos, htail⟩ := multiscale_repair_rank_tail
  refine ⟨A, hA_pos, ?_⟩
  intro ι _ _ _ U D G hU hD hG t ht0 ht1 hmix hsp hcomm hdist
    m R hm hR c δ hδ hbal hsep K S s
  have hquad := htail U D G hU hD hG ht0 ht1 hmix hsp hcomm hdist hm hR c hδ hbal hsep
  dsimp only [K, S, s] at hquad
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hs_nn : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hs_le_one : s ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast Finset.card_le_univ S
  have ht5_nn : 0 ≤ t ^ 5 := pow_nonneg ht0.le 5
  let B : ℝ := (R : ℝ) / (m : ℝ) + 2 * (R : ℝ) * δ + t ^ 5
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ (R : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg m)
    have h2 : 0 ≤ 2 * (R : ℝ) * δ := by positivity
    linarith
  have hquad_B : s * (s - B) ≤ A * t := by
    have ht5_le : t ^ 5 * s * (1 - s) ≤ t ^ 5 * s := by
      have hsub : 0 ≤ t ^ 5 * s ^ 2 := by positivity
      nlinarith
    dsimp [B]
    linarith
  by_cases hsB : s ≤ B
  · linarith [Real.sqrt_nonneg (A * t)]
  · have hsB' : B < s := lt_of_not_ge hsB
    have hsq : (s - B) ^ 2 ≤ A * t := by
      have h1 : (s - B) ^ 2 ≤ s * (s - B) := by nlinarith
      exact h1.trans hquad_B
    have hle : s - B ≤ Real.sqrt (A * t) := Real.le_sqrt_of_sq_le hsq
    linarith

/-! ### Non-Degenerate Concrete Witnesses and Discriminating Controls -/

/-- Witness 1 (Mixed-rank isolated block `1 ⊕ 1 ⊕ H₂` on `Fin 4`, `m = 4`, `R = 1`, `s = 1/2`):
verifies genuine mixed-rank block isolation (`S = T = {0, 1}`, while rows/cols `{2, 3}` have
support `2 > R`) and instantiates `localized_multiscale_skew_bound` with `λ = 0`, `δ = 1`. -/
example :
    ∃ (U K P Q : Matrix (Fin 4) (Fin 4) ℂ) (_c : Fin 4 → Fin 4) (S T : Finset (Fin 4)),
      Uᴴ * U = 1 ∧ Kᴴ * K = 1 ∧
      IsMonomialUnitary P ∧ IsMonomialUnitary Q ∧
      S.card = 2 ∧ S.card = T.card ∧
      (∀ i ∈ S, ∀ j ∉ T, K i j = 0) ∧
      (∀ i ∉ S, ∀ j ∈ T, K i j = 0) ∧
      (∀ i ∈ S, (Finset.univ.filter fun j : Fin 4 => K i j ≠ 0).card ≤ 1) ∧
      (∀ j ∈ T, (Finset.univ.filter fun i : Fin 4 => K i j ≠ 0).card ≤ 1) ∧
      (∃ i ∉ S, (Finset.univ.filter fun j : Fin 4 => K i j ≠ 0).card = 2) ∧
      let n : ℝ := (Fintype.card (Fin 4) : ℝ)
      let s : ℝ := (S.card : ℝ) / n
      let V : Matrix (Fin 4) (Fin 4) ℂ := Pᴴ * U * Q * Kᴴ
      n * s * (s - (1 : ℝ) / (4 : ℝ)) ≤
        frobNormSq (V + Vᴴ) / 2 + 2 * n * s * (1 : ℝ) * (1 : ℝ) + n * (0 : ℝ) * s * (1 - s) := by
  let half : ℂ := (1 / 2 : ℂ)
  let r : ℝ := 1 / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_ne : r ≠ 0 := div_ne_zero one_ne_zero hsqrt2_pos.ne'
  have hr_sq : r ^ 2 = 1 / 2 := by
    dsimp [r]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let rc : ℂ := (r : ℂ)
  have hrc_ne : rc ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hrc_sq : rc * rc = (1 / 2 : ℂ) := by
    have h : r * r = (1 / 2 : ℝ) := by rw [← sq]; exact hr_sq
    change (r : ℂ) * (r : ℂ) = 1 / 2
    rw [← Complex.ofReal_mul, h]
    norm_num
  let H4 : Matrix (Fin 4) (Fin 4) ℂ :=
    half • !![1, 1, 1, 1;
              1, -1, 1, -1;
              1, 1, -1, -1;
              1, -1, -1, 1]
  let K : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, rc, rc;
       0, 0, rc, -rc]
  have hH4_adj : H4ᴴ = H4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H4, half, Matrix.conjTranspose_apply]
  have hH4_unit : H4ᴴ * H4 = 1 := by
    rw [hH4_adj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H4, half, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hK_adj : Kᴴ = K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, rc, Matrix.conjTranspose_apply]
  have hK_unit : Kᴴ * K = 1 := by
    rw [hK_adj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, Fin.sum_univ_four] <;>
      linear_combination (2 : ℂ) * hrc_sq
  have h1_mono : IsMonomialUnitary (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    ⟨Equiv.refl _, fun _ => 1, fun _ => by simp, fun i j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩
  have hH4_norm : ∀ i j : Fin 4, ‖H4 i j‖ = 1 / (2 : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [H4, half]
  have hH4_norm_sq : ∀ i j : Fin 4, ‖H4 i j‖ ^ 2 = 1 / (4 : ℝ) := by
    intro i j
    rw [hH4_norm i j]
    norm_num
  have hmix : ∀ v : Fin 4 → ℝ,
      ∑ i : Fin 4, (∑ j : Fin 4, (‖H4 i j‖ ^ 2 - 1 / (Fintype.card (Fin 4) : ℝ)) * v j) ^ 2 ≤
        (0 : ℝ) ^ 2 * ∑ j : Fin 4, v j ^ 2 := by
    intro v
    simp [hH4_norm_sq]
  have hbal : ∀ (a : Fin 4) (j : Fin 4),
      ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i = a), ‖H4 i j‖ ^ 2 = 1 / (4 : ℝ) := by
    intro a j
    simp [Finset.filter_eq', hH4_norm_sq]
  have hsep : ∀ i k j : Fin 4, i < k → (∑ l : Fin 4, ‖H4 i l‖) * ‖H4 k j‖ ≤ (1 : ℝ) := by
    intro i k j _
    simp [hH4_norm]
    norm_num
  let S : Finset (Fin 4) := {0, 1}
  have hST : ∀ i ∈ S, ∀ j ∉ S, K i j = 0 := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [S, K] at hi hj ⊢
  have hScT : ∀ i ∉ S, ∀ j ∈ S, K i j = 0 := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [S, K] at hi hj ⊢
  have hK_row : ∀ i ∈ S, (Finset.univ.filter fun j : Fin 4 => K i j ≠ 0).card ≤ 1 := by
    intro i hi
    fin_cases i <;> simp [S] at hi
    · have hsub : (Finset.univ.filter fun j : Fin 4 => K 0 j ≠ 0) ⊆ ({0} : Finset (Fin 4)) := by
        intro j hj
        fin_cases j <;> simp [K] at hj ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (Finset.univ.filter fun j : Fin 4 => K 1 j ≠ 0) ⊆ ({1} : Finset (Fin 4)) := by
        intro j hj
        fin_cases j <;> simp [K] at hj ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
  have hK_col : ∀ j ∈ S, (Finset.univ.filter fun i : Fin 4 => K i j ≠ 0).card ≤ 1 := by
    intro j hj
    fin_cases j <;> simp [S] at hj
    · have hsub : (Finset.univ.filter fun i : Fin 4 => K i 0 ≠ 0) ⊆ ({0} : Finset (Fin 4)) := by
        intro i hi
        fin_cases i <;> simp [K] at hi ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (Finset.univ.filter fun i : Fin 4 => K i 1 ≠ 0) ⊆ ({1} : Finset (Fin 4)) := by
        intro i hi
        fin_cases i <;> simp [K] at hi ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
  have hbig : ∃ i ∉ S, (Finset.univ.filter fun j : Fin 4 => K i j ≠ 0).card = 2 := by
    refine ⟨2, by simp [S], ?_⟩
    have heq : (Finset.univ.filter fun j : Fin 4 => K 2 j ≠ 0) = ({2, 3} : Finset (Fin 4)) := by
      ext j
      fin_cases j <;> simp [K, hrc_ne]
    rw [heq]
    decide
  have hbridge := localized_multiscale_skew_bound H4 K 1 1 hH4_unit hK_unit h1_mono h1_mono
    (m := 4) (R := 1) (by decide) (by decide) id (by norm_num) (le_refl 0) hmix hbal hsep
    S S rfl hST hScT hK_row hK_col
  exact ⟨H4, K, 1, 1, id, S, S, hH4_unit, hK_unit, h1_mono, h1_mono, by decide, rfl,
    hST, hScT, hK_row, hK_col, hbig, hbridge⟩

/-- Witness 2 (Edge cases `s = 1` lossless parent recovery and `s = 0` without division by zero):
for `S = T = univ`, `localized_multiscale_skew_bound` reduces identically to the parent bound
with zero mixing penalty; for `S = T = ∅`, it holds without dividing by `s`. -/
example
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U K P Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hK : Kᴴ * K = 1)
    (hP : IsMonomialUnitary P) (hQ : IsMonomialUnitary Q)
    {m R : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R)
    (c : ι → Fin m) {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hmix : ∀ v : ι → ℝ,
      ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
        lam ^ 2 * ∑ j : ι, v j ^ 2)
    (hbal : ∀ (a : Fin m) (j : ι),
      ∑ i ∈ Finset.univ.filter (fun i : ι => c i = a), ‖U i j‖ ^ 2 = 1 / (m : ℝ))
    (hsep : ∀ i k j : ι, c i < c k → (∑ l : ι, ‖U i l‖) * ‖U k j‖ ≤ δ)
    (hK_row : ∀ i : ι, (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R)
    (hK_col : ∀ j : ι, (Finset.univ.filter fun i : ι => K i j ≠ 0).card ≤ R) :
    let V := Pᴴ * U * Q * Kᴴ
    (Fintype.card ι : ℝ) * (1 - (R : ℝ) / (m : ℝ)) ≤
      frobNormSq (V + Vᴴ) / 2 + 2 * (Fintype.card ι : ℝ) * (R : ℝ) * δ ∧
    (0 : ℝ) ≤ frobNormSq (V + Vᴴ) / 2 := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have h1 := localized_multiscale_skew_bound U K P Q hU hK hP hQ hm hR c hδ hlam hmix hbal hsep
    Finset.univ Finset.univ rfl (by simp) (by simp) (fun i _ => hK_row i) (fun j _ => hK_col j)
  have h0 := localized_multiscale_skew_bound U K P Q hU hK hP hQ hm hR c hδ hlam hmix hbal hsep
    ∅ ∅ rfl (by simp) (by simp) (by simp) (by simp)
  dsimp only at h1 h0
  rw [Finset.card_univ, div_self hn_pos.ne'] at h1
  simp only [Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero] at h0
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

/-- Witness 3 (Numerical discriminating test `m = 4, R = 2, s = 0.9`): if 90% of dimensions lie
in rank-2 blocks and the remaining 10% in blocks of rank > 4, then `multiscale_repair_rank_tail`
forces `0.36 ≤ A * t + 3.6 * δ + 0.09 * t ^ 5`. -/
example (A t δ : ℝ)
    (h : (9 / 10 : ℝ) * ((9 / 10 : ℝ) - (2 : ℝ) / (4 : ℝ)) ≤
      A * t + 2 * (9 / 10 : ℝ) * (2 : ℝ) * δ + t ^ 5 * (9 / 10 : ℝ) * (1 - (9 / 10 : ℝ))) :
    (0.36 : ℝ) ≤ A * t + 3.6 * δ + 0.09 * t ^ 5 := by
  linarith

#print axioms localized_multiscale_skew_bound
#print axioms multiscale_repair_rank_tail
#print axioms multiscale_repair_rank_tail_explicit
