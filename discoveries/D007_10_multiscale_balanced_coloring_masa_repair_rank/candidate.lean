import HelperMidpoint
import HelperScaleCut

open scoped BigOperators Matrix
open Matrix HelperMidpoint HelperScaleCut

/-!
# D-007.9: Multiscale Balanced-Coloring Rank Growth for Near-Optimal Commuting MASA Repairs

This file establishes three results building on the all-rank midpoint and skew-Hermitian
rigidity theorem (`HelperMidpoint.all_rank_midpoint_skew_rigidity_core`):

1. `multiscale_skew_energy_bound`: a pure matrix bridge requiring no mixing, distance, or
   commutation hypotheses. For any unitary matrices `U, K`, monomial unitaries `P, Q`,
   color-balanced row partition `c : ι → Fin m` (`m ≥ 2`), multiscale row separation `δ ≥ 0`,
   and row/column support bound `R ≥ 1` on `K`, the twisted matrix `V = Pᴴ * U * Q * Kᴴ`
   satisfies `n * (1 - R / m) ≤ frobNormSq (V + Vᴴ) / 2 + 2 * n * R * δ`.
2. `multiscale_repair_rank_bound`: combining the bridge with parent rigidity yields an
   absolute constant `A > 0` such that any near-optimal commuting MASA repair
   (`repairDist U D G ^ 2 ≤ 3 / 4 + t`) of a `t⁵`-mixing, column-sparse unitary `U` forces
   `1 - R / m ≤ A * t + 2 * R * δ`, where `R` bounds the row/column support of `K = Dᴴ * G`.
3. `multiscale_bounded_rank_gap`: for the same absolute constant `A > 0`, whenever
   `2 * R ≤ m` and `A * t + 2 * R * δ < 1 / 2`, every such commuting MASA repair satisfies
   the strict gap `3 / 4 + t < repairDist U D G ^ 2`.
-/

/-- Pure matrix multiscale skew-Hermitian energy bridge: no mixing, distance, or commutation
hypotheses are needed. -/
theorem multiscale_skew_energy_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U K P Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hK : Kᴴ * K = 1)
    (hP : IsMonomialUnitary P) (hQ : IsMonomialUnitary Q)
    {m R : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R)
    (c : ι → Fin m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbal : ∀ (a : Fin m) (j : ι),
      ∑ i ∈ Finset.univ.filter (fun i : ι => c i = a), ‖U i j‖ ^ 2 = 1 / (m : ℝ))
    (hsep : ∀ i k j : ι, c i < c k → (∑ l : ι, ‖U i l‖) * ‖U k j‖ ≤ δ)
    (hK_row : ∀ i : ι, (Finset.univ.filter fun j : ι => K i j ≠ 0).card ≤ R)
    (hK_col : ∀ j : ι, (Finset.univ.filter fun i : ι => K i j ≠ 0).card ≤ R) :
    let V := Pᴴ * U * Q * Kᴴ
    (Fintype.card ι : ℝ) * (1 - (R : ℝ) / (m : ℝ)) ≤
      frobNormSq (V + Vᴴ) / 2 + 2 * (Fintype.card ι : ℝ) * (R : ℝ) * δ :=
  multiscale_skew_energy_bound_core U K P Q hU hK hP hQ hm hR c hδ hbal hsep hK_row hK_col

/-- Main theorem: near-optimal commuting MASA repairs of `t⁵`-mixing, column-sparse unitaries
with a multiscale balanced row coloring satisfy the quantitative block-rank lower bound
`1 - R / m ≤ A * t + 2 * R * δ` for an absolute constant `A > 0`. -/
theorem multiscale_repair_rank_bound :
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
        (∀ i : ι, (Finset.univ.filter fun j : ι => (Dᴴ * G) i j ≠ 0).card ≤ R) →
        (∀ j : ι, (Finset.univ.filter fun i : ι => (Dᴴ * G) i j ≠ 0).card ≤ R) →
        1 - (R : ℝ) / (m : ℝ) ≤ A * t + 2 * (R : ℝ) * δ := by
  obtain ⟨A₀, hA₀_pos, hrigid⟩ := all_rank_midpoint_skew_rigidity_core
  refine ⟨A₀ / 2, by linarith, ?_⟩
  intro ι _ _ _ U D G hU hD hG t ht0 ht1 hmix hsp hcomm hdist
    m R hm hR c δ hδ hbal hsep hK_row hK_col
  obtain ⟨P, Q, hP, hQ, hdef⟩ := hrigid U D G hU hD hG ht0 ht1 hmix hsp hcomm hdist
  dsimp only at hdef
  have hK_unit : (Dᴴ * G)ᴴ * (Dᴴ * G) = 1 := by
    have hD_mul : D * Dᴴ = 1 := unitary_mul_conjTranspose D hD
    calc
      (Dᴴ * G)ᴴ * (Dᴴ * G) = Gᴴ * (D * Dᴴ) * G := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hG]
  have hbridge := multiscale_skew_energy_bound U (Dᴴ * G) P Q hU hK_unit hP hQ hm hR c hδ
    hbal hsep hK_row hK_col
  dsimp only at hbridge
  have hmid_nn : 0 ≤ frobNormSq (D - (1 / (Real.sqrt 2 : ℂ)) • (P + U * Q * (Dᴴ * G)ᴴ)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hskew_le :
      frobNormSq (Pᴴ * U * Q * (Dᴴ * G)ᴴ + (Pᴴ * U * Q * (Dᴴ * G)ᴴ)ᴴ) ≤
        A₀ * (Fintype.card ι : ℝ) * t := by
    linarith
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hmul_le :
      (Fintype.card ι : ℝ) * (1 - (R : ℝ) / (m : ℝ)) ≤
        (Fintype.card ι : ℝ) * ((A₀ / 2) * t + 2 * (R : ℝ) * δ) := by
    linarith
  exact le_of_mul_le_mul_left hmul_le hn_pos

/-- Gap corollary: with the same absolute constant `A > 0`, dropping the distance assumption
and requiring `2 * R ≤ m` and `A * t + 2 * R * δ < 1 / 2` forces the strict repair distance
lower bound `3 / 4 + t < repairDist U D G ^ 2`. -/
theorem multiscale_bounded_rank_gap :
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
        ∀ {m R : ℕ}, 2 ≤ m → 1 ≤ R → 2 * R ≤ m →
        ∀ (c : ι → Fin m) {δ : ℝ}, 0 ≤ δ →
        A * t + 2 * (R : ℝ) * δ < 1 / 2 →
        (∀ (a : Fin m) (j : ι),
          ∑ i ∈ Finset.univ.filter (fun i : ι => c i = a), ‖U i j‖ ^ 2 = 1 / (m : ℝ)) →
        (∀ i k j : ι, c i < c k → (∑ l : ι, ‖U i l‖) * ‖U k j‖ ≤ δ) →
        (∀ i : ι, (Finset.univ.filter fun j : ι => (Dᴴ * G) i j ≠ 0).card ≤ R) →
        (∀ j : ι, (Finset.univ.filter fun i : ι => (Dᴴ * G) i j ≠ 0).card ≤ R) →
        3 / 4 + t < repairDist U D G ^ 2 := by
  obtain ⟨A, hA_pos, hbound⟩ := multiscale_repair_rank_bound
  refine ⟨A, hA_pos, ?_⟩
  intro ι _ _ _ U D G hU hD hG t ht0 ht1 hmix hsp hcomm
    m R hm hR h2R c δ hδ hsmall hbal hsep hK_row hK_col
  by_contra hnot
  have hdist : repairDist U D G ^ 2 ≤ 3 / 4 + t := not_lt.mp hnot
  have hrank := hbound U D G hU hD hG ht0 ht1 hmix hsp hcomm hdist hm hR c hδ
    hbal hsep hK_row hK_col
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hRm : (R : ℝ) / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hm_pos]
    have h2R' : (2 : ℝ) * (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2R
    linarith
  linarith

/-! ### Non-Degenerate Concrete Witnesses and Discriminating Controls -/

/-- Witness 1 (`Fin 2`, `m = 2`, `R = 1`): concrete 2-color bridge instantiation on the 2×2
Hadamard matrix `H₂` with `K = P = Q = 1` and `δ = 1`. -/
example :
    ∃ (U K P Q : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2 → Fin 2),
      Uᴴ * U = 1 ∧ Kᴴ * K = 1 ∧
      IsMonomialUnitary P ∧ IsMonomialUnitary Q ∧
      (∀ (a : Fin 2) (j : Fin 2),
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => c i = a), ‖U i j‖ ^ 2 = 1 / (2 : ℝ)) ∧
      (∀ i k j : Fin 2, c i < c k → (∑ l : Fin 2, ‖U i l‖) * ‖U k j‖ ≤ (1 : ℝ)) ∧
      (∀ i : Fin 2, (Finset.univ.filter fun j : Fin 2 => K i j ≠ 0).card ≤ 1) ∧
      (∀ j : Fin 2, (Finset.univ.filter fun i : Fin 2 => K i j ≠ 0).card ≤ 1) ∧
      let V := Pᴴ * U * Q * Kᴴ
      (Fintype.card (Fin 2) : ℝ) * (1 - (1 : ℝ) / (2 : ℝ)) ≤
        frobNormSq (V + Vᴴ) / 2 + 2 * (Fintype.card (Fin 2) : ℝ) * (1 : ℝ) * (1 : ℝ) := by
  let s : ℝ := 1 / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hsqrt2_pos.ne'
  have hs_nonneg : 0 ≤ s := div_nonneg zero_le_one hsqrt2_pos.le
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let sc : ℂ := (s : ℂ)
  have hsc_sq : sc * sc = (1 / 2 : ℂ) := by
    have h : s * s = (1 / 2 : ℝ) := by rw [← sq]; exact hs_sq
    change (s : ℂ) * (s : ℂ) = 1 / 2
    rw [← Complex.ofReal_mul, h]
    norm_num
  let H2 : Matrix (Fin 2) (Fin 2) ℂ := sc • !![1, 1; 1, -1]
  have hH2_adj : H2ᴴ = H2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H2, sc, Matrix.conjTranspose_apply]
  have hH2_unit : H2ᴴ * H2 = 1 := by
    rw [hH2_adj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination (2 : ℂ) * hsc_sq
  have hH2_norm : ∀ i j : Fin 2, ‖H2 i j‖ = s := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, sc, Real.norm_of_nonneg hs_nonneg]
  have h1_mono : IsMonomialUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨Equiv.refl _, fun _ => 1, fun _ => by simp, fun i j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩
  have hbal : ∀ (a : Fin 2) (j : Fin 2),
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i = a), ‖H2 i j‖ ^ 2 = 1 / (2 : ℝ) := by
    intro a j
    simp [Finset.filter_eq', hH2_norm, hs_sq]
  have hsep : ∀ i k j : Fin 2, i < k → (∑ l : Fin 2, ‖H2 i l‖) * ‖H2 k j‖ ≤ (1 : ℝ) := by
    intro i k j _
    simp only [Fin.sum_univ_two, hH2_norm]
    nlinarith [hs_sq]
  have hK_row : ∀ i : Fin 2,
      (Finset.univ.filter fun j : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j ≠ 0).card ≤ 1 := by
    intro i
    have hsub :
        (Finset.univ.filter fun j : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j ≠ 0) ⊆ {i} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hj (Matrix.one_apply_ne (Ne.symm hne))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hK_col : ∀ j : Fin 2,
      (Finset.univ.filter fun i : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j ≠ 0).card ≤ 1 := by
    intro j
    have hsub :
        (Finset.univ.filter fun i : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j ≠ 0) ⊆ {j} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hi (Matrix.one_apply_ne hne)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hbridge := multiscale_skew_energy_bound H2 1 1 1 hH2_unit (by simp) h1_mono h1_mono
    (m := 2) (R := 1) (by decide) (by decide) id (by norm_num) hbal hsep hK_row hK_col
  exact ⟨H2, 1, 1, 1, id, hH2_unit, by simp, h1_mono, h1_mono, hbal, hsep, hK_row, hK_col, hbridge⟩

/-- Witness 2 (`Fin 4`, `m = 4`, `R = 2` discriminating test): for `U = H₄` (4×4 Hadamard) and
block-diagonal `K = diag(H₂, H₂)` of support `R = 2`, the total same-color energy is at most
`n / 2 = 2`. -/
example :
    ∃ (X K : Matrix (Fin 4) (Fin 4) ℂ) (c : Fin 4 → Fin 4),
      Xᴴ * X = 1 ∧ Kᴴ * K = 1 ∧
      (∀ (a : Fin 4) (l : Fin 4),
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => c i = a), ‖X i l‖ ^ 2 = 1 / (4 : ℝ)) ∧
      (∀ j : Fin 4, (Finset.univ.filter fun l : Fin 4 => K j l ≠ 0).card ≤ 2) ∧
      let V := X * Kᴴ
      ∑ j : Fin 4, ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => c i = c j), ‖V i j‖ ^ 2 ≤
        (Fintype.card (Fin 4) : ℝ) / 2 := by
  let half : ℂ := (1 / 2 : ℂ)
  let s : ℝ := 1 / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let sc : ℂ := (s : ℂ)
  have hsc_sq : sc * sc = (1 / 2 : ℂ) := by
    have h : s * s = (1 / 2 : ℝ) := by rw [← sq]; exact hs_sq
    change (s : ℂ) * (s : ℂ) = 1 / 2
    rw [← Complex.ofReal_mul, h]
    norm_num
  let H4 : Matrix (Fin 4) (Fin 4) ℂ :=
    half • !![1, 1, 1, 1;
              1, -1, 1, -1;
              1, 1, -1, -1;
              1, -1, -1, 1]
  let K : Matrix (Fin 4) (Fin 4) ℂ :=
    sc • !![1, 1, 0, 0;
            1, -1, 0, 0;
            0, 0, 1, 1;
            0, 0, 1, -1]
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
    fin_cases i <;> fin_cases j <;> simp [K, sc, Matrix.conjTranspose_apply]
  have hK_unit : Kᴴ * K = 1 := by
    rw [hK_adj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, Fin.sum_univ_four] <;>
      linear_combination (2 : ℂ) * hsc_sq
  have hH4_norm_sq : ∀ i j : Fin 4, ‖H4 i j‖ ^ 2 = 1 / (4 : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [H4, half] <;> norm_num
  have hbal : ∀ (a : Fin 4) (l : Fin 4),
      ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i = a), ‖H4 i l‖ ^ 2 = 1 / (4 : ℝ) := by
    intro a l
    simp [Finset.filter_eq', hH4_norm_sq]
  have hK_row : ∀ j : Fin 4, (Finset.univ.filter fun l : Fin 4 => K j l ≠ 0).card ≤ 2 := by
    intro j
    fin_cases j
    · have hsub : (Finset.univ.filter fun l : Fin 4 => K 0 l ≠ 0) ⊆ ({0, 1} : Finset (Fin 4)) := by
        intro l hl
        fin_cases l <;> simp [K] at hl ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (Finset.univ.filter fun l : Fin 4 => K 1 l ≠ 0) ⊆ ({0, 1} : Finset (Fin 4)) := by
        intro l hl
        fin_cases l <;> simp [K] at hl ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (Finset.univ.filter fun l : Fin 4 => K 2 l ≠ 0) ⊆ ({2, 3} : Finset (Fin 4)) := by
        intro l hl
        fin_cases l <;> simp [K] at hl ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (Finset.univ.filter fun l : Fin 4 => K 3 l ≠ 0) ⊆ ({2, 3} : Finset (Fin 4)) := by
        intro l hl
        fin_cases l <;> simp [K] at hl ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
  have hsame := same_color_energy_le H4 K hK_unit (m := 4) (R := 2) (by decide) id hbal hK_row
  have hsame' :
      ∑ j : Fin 4, ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i = j), ‖(H4 * Kᴴ) i j‖ ^ 2 ≤
        (Fintype.card (Fin 4) : ℝ) / 2 := by
    dsimp only [id] at hsame
    push_cast at hsame
    linarith
  exact ⟨H4, K, id, hH4_unit, hK_unit, hbal, hK_row, hsame'⟩

/-- Witness 3 (`Fin 2`, `m = 2`, `R = m = 2` positive control): full color mixing (`K = H₂`)
achieves `V + Vᴴ = 0` with `P = 1`, `Q = i • 1`, confirming that `R = m` is not excluded by
the multiscale bridge. -/
example :
    ∃ (U K P Q : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2 → Fin 2),
      Uᴴ * U = 1 ∧ Kᴴ * K = 1 ∧
      IsMonomialUnitary P ∧ IsMonomialUnitary Q ∧
      (∀ (a : Fin 2) (j : Fin 2),
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => c i = a), ‖U i j‖ ^ 2 = 1 / (2 : ℝ)) ∧
      (∀ i : Fin 2, (Finset.univ.filter fun j : Fin 2 => K i j ≠ 0).card ≤ 2) ∧
      (∀ j : Fin 2, (Finset.univ.filter fun i : Fin 2 => K i j ≠ 0).card ≤ 2) ∧
      let V := Pᴴ * U * Q * Kᴴ
      frobNormSq (V + Vᴴ) = 0 ∧
      (Fintype.card (Fin 2) : ℝ) * (1 - (2 : ℝ) / (2 : ℝ)) = 0 := by
  let s : ℝ := 1 / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_nonneg : 0 ≤ s := div_nonneg zero_le_one hsqrt2_pos.le
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let sc : ℂ := (s : ℂ)
  have hsc_sq : sc * sc = (1 / 2 : ℂ) := by
    have h : s * s = (1 / 2 : ℝ) := by rw [← sq]; exact hs_sq
    change (s : ℂ) * (s : ℂ) = 1 / 2
    rw [← Complex.ofReal_mul, h]
    norm_num
  let H2 : Matrix (Fin 2) (Fin 2) ℂ := sc • !![1, 1; 1, -1]
  have hH2_adj : H2ᴴ = H2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H2, sc, Matrix.conjTranspose_apply]
  have hH2_unit : H2ᴴ * H2 = 1 := by
    rw [hH2_adj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination (2 : ℂ) * hsc_sq
  have hH2_norm : ∀ i j : Fin 2, ‖H2 i j‖ = s := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, sc, Real.norm_of_nonneg hs_nonneg]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have h1_mono : IsMonomialUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨Equiv.refl _, fun _ => 1, fun _ => by simp, fun i j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩
  have hQ_mono : IsMonomialUnitary Q :=
    ⟨Equiv.refl _, fun _ => Complex.I, fun _ => by simp, fun i j => by
      by_cases h : i = j <;> simp [Q, h]⟩
  have hbal : ∀ (a : Fin 2) (j : Fin 2),
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i = a), ‖H2 i j‖ ^ 2 = 1 / (2 : ℝ) := by
    intro a j
    simp [Finset.filter_eq', hH2_norm, hs_sq]
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * H2 * Q * H2ᴴ = Q := by
    rw [hH2_adj]
    have hsq : H2 * H2 = 1 := by simpa [hH2_adj] using hH2_unit
    calc
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * H2 * Q * H2
          = Complex.I • (H2 * H2) := by simp [Q]
      _ = Q := by rw [hsq]
  have hVskew : Q + Qᴴ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  refine ⟨H2, H2, 1, Q, id, hH2_unit, hH2_unit, h1_mono, hQ_mono, hbal,
    fun _ => (Finset.card_le_univ _).trans (by decide),
    fun _ => (Finset.card_le_univ _).trans (by decide), ?_, ?_⟩
  · rw [hV, hVskew]
    simp [frobNormSq]
  · norm_num

#print axioms multiscale_skew_energy_bound
#print axioms multiscale_repair_rank_bound
#print axioms multiscale_bounded_rank_gap
