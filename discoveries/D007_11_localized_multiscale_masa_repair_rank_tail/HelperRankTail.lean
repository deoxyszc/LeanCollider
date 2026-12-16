import HelperMidpoint
import HelperScaleCut

namespace HelperRankTail

open scoped BigOperators Matrix
open Matrix HelperMidpoint HelperScaleCut

/-!
# HelperRankTail: Localized Commuting-MASA Rank-Tail Infrastructure

This module proves the four structural components needed to remove the global block-rank bound
from D-007.10:

1. **Isolation & Equicardinality** (`commuting_pinchOp_support_eq_of_ne_zero`,
   `isolated_support_of_commuting_pinchOp`, `card_eq_of_unitary_isolated`):
   from `HelperMidpoint.per_row_flat_block_decomp`, every nonzero entry `K i j ≠ 0` of
   `K = Dᴴ * G` has equal row-`i` and column-`j` support sizes; hence the threshold sets
   `S = {i | #supp(row i) ≤ R}` and `T = {j | #supp(col j) ≤ R}` isolate `K` on `S × Tᶜ` and
   `Sᶜ × T` and satisfy `S.card = T.card`.
2. **Local Parseval** (`sum_norm_sq_mulVec_unitary`, `local_parseval_isolated`):
   for any unitary `K` isolated by `(S, T)` and any `X`, `V = X * Kᴴ` preserves the localized
   Frobenius energy `∑ i ∈ S, ∑ j ∈ S, ‖V i j‖² = ∑ i ∈ S, ∑ l ∈ T, ‖X i l‖²`.
3. **Centered Expander Mixing** (`centered_mixing_energy_ge`):
   for `X = Pᴴ * U * Q` with `U` unitary and `λ`-mixing, and `S.card = T.card`,
   `∑ i ∈ S, ∑ l ∈ T, ‖X i l‖² ≥ n s² - λ n s (1 - s)` where `s = |S| / n`.
4. **Localized Multiscale Skew Bridge** (`localized_multiscale_skew_bound_core`):
   combines local Parseval, centered mixing, localized same-color energy `≤ n s R / m`, and
   directed cross-color pairing inside `S × S` (`≤ frobNormSq (V + Vᴴ) / 2 + 2 n s R δ`).
-/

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
