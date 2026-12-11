import PaperLib.NumberTheory.MultipleZeta.PosetIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exact Integrability Criterion for Poset Beta Integrals with a Coordinate-Difference Singularity

For a finite poset `P`, elements `p < q`, real exponent `s ≥ 0`, and weight functions
`a b : P → ℝ`, we classify the Lebesgue integrability of
`(t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)`
on `MultipleZeta.orderPolytope P`.

Integrability holds if and only if:
1. `s < |[p, q]| - 1`, where `[p, q] = {x ∈ P | p ≤ x ∧ x ≤ q}`;
2. for every nonempty upper set `U`, `∑ u ∈ U, a u > s * 1[{p, q} ⊆ U]`;
3. for every nonempty lower set `D`, `∑ d ∈ D, b d > s * 1[{p, q} ⊆ D]`.
-/

open MeasureTheory Set BigOperators
open scoped Classical

namespace PosetDifferenceIntegral

section Rank

private noncomputable def posetRank {P : Type*} [Fintype P] [PartialOrder P] (x : P) : ℕ :=
  letI := Classical.decPred (· < x)
  (Finset.univ.filter (· < x)).card

private lemma posetRank_lt_card {P : Type*} [Fintype P] [PartialOrder P] (x : P) :
    posetRank x < Fintype.card P := by
  classical
  unfold posetRank
  rw [← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro h
  have hx : x ∈ Finset.univ.filter (· < x) := by
    convert h.symm ▸ Finset.mem_univ x
  exact (Finset.mem_filter.mp hx).2.false

private lemma posetRank_strictMono {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (hyx : y < x) : posetRank y < posetRank x := by
  classical
  unfold posetRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hyx
  · intro h
    have hy : y ∈ Finset.univ.filter (· < x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
    have h' : y ∈ Finset.univ.filter (· < y) := by
      convert h.symm ▸ hy
    exact (Finset.mem_filter.mp h').2.false

end Rank

section Necessity

private lemma rpow_ge_min_on_Ioo {c d p : ℝ} (hc : 0 < c) (_hcd : c < d) {u : ℝ}
    (hu : u ∈ Set.Ioo c d) : min (c ^ p) (d ^ p) ≤ u ^ p := by
  by_cases hp : 0 ≤ p
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc.le hu.1.le hp)
  · exact (min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos (hc.trans hu.1) hu.2.le (le_of_not_ge hp))

private lemma rpow_pos_min_on_Ioo {c d p : ℝ} (hc : 0 < c) (hcd : c < d) :
    0 < min (c ^ p) (d ^ p) :=
  lt_min (Real.rpow_pos_of_pos hc p) (Real.rpow_pos_of_pos (hc.trans hcd) p)

private lemma necessity_upper {P : Type*} [Fintype P] [PartialOrder P]
    {p q : P} (_hpq : p < q) {s : ℝ} (hs : 0 ≤ s) {a b : P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦ (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (MultipleZeta.orderPolytope P))
    (U : Finset P) (hUne : U.Nonempty) (hU : IsUpperSet (U : Set P)) :
    (if p ∈ U ∧ q ∈ U then s else 0) < ∑ u ∈ U, a u := by
  classical
  by_contra hle
  push Not at hle
  let N : ℝ := (Fintype.card P : ℝ) + 1
  have hN : 0 < N := by positivity
  let α : P → ℝ := fun x ↦ 1 - ((posetRank x : ℝ) + 1) / (4 * N)
  let β : P → ℝ := fun x ↦ α x + 1 / (8 * N)
  have hα_gt : ∀ x, (3 / 4 : ℝ) < α x := fun x ↦ by
    have hrk : (posetRank x : ℝ) + 1 ≤ Fintype.card P := by
      exact_mod_cast posetRank_lt_card x
    have hdiv : ((posetRank x : ℝ) + 1) / (4 * N) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    dsimp [α]; linarith
  have hβ_lt : ∀ x, β x < 1 := fun x ↦ by
    have h0 : 0 ≤ (posetRank x : ℝ) := Nat.cast_nonneg _
    dsimp [β, α]
    have : 1 / (8 * N) < 1 / (4 * N) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
    have : 1 / (4 * N) ≤ ((posetRank x : ℝ) + 1) / (4 * N) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    linarith
  have hα_lt_β : ∀ x, α x < β x := fun x ↦ by
    dsimp [β]; linarith [show (0 : ℝ) < 1 / (8 * N) by positivity]
  have hβ_lt_2α : ∀ x, β x < 2 * α x := fun x ↦ by
    linarith [hα_gt x, hβ_lt x]
  have hβ_lt_α_of_lt : ∀ {x y : P}, y < x → β x < α y := fun {x y} hyx ↦ by
    have hrk : (posetRank y : ℝ) + 1 ≤ posetRank x := by
      exact_mod_cast posetRank_strictMono hyx
    dsimp [β, α]
    have hstep : 1 / (4 * N) ≤ ((posetRank x : ℝ) + 1) / (4 * N) - ((posetRank y : ℝ) + 1) / (4 * N) := by
      rw [← sub_div, div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have h84 : 1 / (8 * N) < 1 / (4 * N) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
    linarith
  let l : ℕ → P → ℝ := fun n x ↦
    if x ∈ U then (1 / 2 : ℝ) ^ (n + 2) * α x else α x
  let r : ℕ → P → ℝ := fun n x ↦
    if x ∈ U then (1 / 2 : ℝ) ^ (n + 2) * β x else β x
  let S : ℕ → Set (P → ℝ) := fun n ↦ Set.univ.pi fun x ↦ Set.Ioo (l n x) (r n x)
  have hS_sub : ∀ n, S n ⊆ MultipleZeta.orderPolytope P := fun n t ht ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (n + 2)
          = (1 / 2 : ℝ) ^ n * (1 / 4) := by ring
        _ ≤ 1 * (1 / 4) := by
            gcongr; exact pow_le_one₀ (by positivity) (by norm_num)
        _ = 1 / 4 := one_mul _
    refine ⟨fun x ↦ ?_, fun x y hyx ↦ ?_⟩
    · have htx := ht x (Set.mem_univ x)
      by_cases hx : x ∈ U
      · simp only [l, r, hx, ↓reduceIte] at htx
        exact ⟨(mul_pos hpow_pos (by linarith [hα_gt x])).trans htx.1,
          htx.2.trans ((mul_lt_of_lt_one_right hpow_pos (hβ_lt x)).trans_le (hpow_le.trans (by norm_num)))⟩
      · simp only [l, r, hx, ↓reduceIte] at htx
        exact ⟨(by linarith [hα_gt x] : (0 : ℝ) < α x).trans htx.1, htx.2.trans (hβ_lt x)⟩
    · have htx := ht x (Set.mem_univ x)
      have hty := ht y (Set.mem_univ y)
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        have hlt : (1 / 2 : ℝ) ^ (n + 2) * β x < (1 / 2 : ℝ) ^ (n + 2) * α y :=
          mul_lt_mul_of_pos_left (hβ_lt_α_of_lt hyx) hpow_pos
        linarith [htx.2, hty.1]
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        have h1 : (1 / 2 : ℝ) ^ (n + 2) * β x < 1 / 4 := by
          have : (1 / 2 : ℝ) ^ (n + 2) * β x < (1 / 2 : ℝ) ^ (n + 2) * 1 :=
            mul_lt_mul_of_pos_left (hβ_lt x) hpow_pos
          linarith
        linarith [htx.2, hty.1, hα_gt y]
      · exfalso
        exact hx (hU hyx.le hy)
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        linarith [htx.2, hty.1, hβ_lt_α_of_lt hyx]
  obtain ⟨u₀, hu₀⟩ := hUne
  have hS_disj : Pairwise fun m n ↦ Disjoint (S m) (S n) := fun m n hmn ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro t htm htn
    have hm := htm u₀ (Set.mem_univ u₀)
    have hn := htn u₀ (Set.mem_univ u₀)
    simp only [l, r, hu₀, ↓reduceIte] at hm hn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (m + 3) := by
        have : m + 3 ≤ n + 2 := by omega
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) this
      have h1 : (1 / 2 : ℝ) ^ (n + 2) * β u₀ ≤ (1 / 2 : ℝ) ^ (m + 3) * β u₀ :=
        mul_le_mul_of_nonneg_right hpow (by linarith [hα_gt u₀, hα_lt_β u₀])
      have h2 : (1 / 2 : ℝ) ^ (m + 3) * β u₀ < (1 / 2 : ℝ) ^ (m + 2) * α u₀ := by
        have : (1 / 2 : ℝ) ^ (m + 3) * β u₀ = (1 / 2 : ℝ) ^ (m + 2) * ((1 / 2 : ℝ) * β u₀) := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left (by linarith [hβ_lt_2α u₀]) (by positivity)
      linarith [hm.1, hn.2]
    · have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (n + 3) := by
        have : n + 3 ≤ m + 2 := by omega
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) this
      have h1 : (1 / 2 : ℝ) ^ (m + 2) * β u₀ ≤ (1 / 2 : ℝ) ^ (n + 3) * β u₀ :=
        mul_le_mul_of_nonneg_right hpow (by linarith [hα_gt u₀, hα_lt_β u₀])
      have h2 : (1 / 2 : ℝ) ^ (n + 3) * β u₀ < (1 / 2 : ℝ) ^ (n + 2) * α u₀ := by
        have : (1 / 2 : ℝ) ^ (n + 3) * β u₀ = (1 / 2 : ℝ) ^ (n + 2) * ((1 / 2 : ℝ) * β u₀) := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left (by linarith [hβ_lt_2α u₀]) (by positivity)
      linarith [hm.2, hn.1]
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  let F : (P → ℝ) → ℝ := fun t ↦
    (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)
  let c_x : P → ℝ := fun x ↦
    if x ∈ U then
      min ((3 / 4 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
        min ((1 / 2 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1))
    else
      min ((3 / 4 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
        min ((1 - β x) ^ (b x - 1)) ((1 - α x) ^ (b x - 1))
  have hc_pos : ∀ x, 0 < c_x x := fun x ↦ by
    dsimp [c_x]
    split_ifs
    · exact mul_pos (rpow_pos_min_on_Ioo (by norm_num) (by norm_num))
        (rpow_pos_min_on_Ioo (by norm_num) (by norm_num))
    · exact mul_pos (rpow_pos_min_on_Ioo (by norm_num) (by norm_num))
        (rpow_pos_min_on_Ioo (sub_pos.mpr (hβ_lt x)) (sub_lt_sub_left (hα_lt_β x) 1))
  let C_val : ℝ := ∏ x : P, c_x x
  have hC_val_pos : 0 < C_val := Finset.prod_pos fun x _ ↦ hc_pos x
  let s_eff : ℝ := if p ∈ U ∧ q ∈ U then s else 0
  have hF_ge : ∀ n, ∀ t ∈ S n,
      C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ u ∈ U, (a u - 1)) - s_eff) ≤ ‖F t‖ := fun n t ht ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (n + 2)
          = (1 / 2 : ℝ) ^ n * (1 / 4) := by ring
        _ ≤ 1 * (1 / 4) := by
            gcongr; exact pow_le_one₀ (by positivity) (by norm_num)
        _ = 1 / 4 := one_mul _
    have hmem := hS_sub n ht
    have hdiff_pos : 0 < t p - t q := sub_pos.mpr (hmem.2 q p _hpq)
    have hdiff_ge : ((1 / 2 : ℝ) ^ (n + 2)) ^ (-s_eff) ≤ (t p - t q) ^ (-s) := by
      by_cases hpqU : p ∈ U ∧ q ∈ U
      · simp only [s_eff, hpqU, and_self, ↓reduceIte]
        have htp := ht p (Set.mem_univ p)
        simp only [l, r, hpqU.1, ↓reduceIte] at htp
        have hdiff_lt : t p - t q < (1 / 2 : ℝ) ^ (n + 2) := by
          have : t p < (1 / 2 : ℝ) ^ (n + 2) * 1 :=
            htp.2.trans (mul_lt_mul_of_pos_left (hβ_lt p) hpow_pos)
          linarith [(hmem.1 q).1]
        exact Real.rpow_le_rpow_of_nonpos hdiff_pos hdiff_lt.le (neg_nonpos.mpr hs)
      · simp only [s_eff, hpqU, ↓reduceIte, neg_zero, Real.rpow_zero]
        have hdiff_lt : t p - t q < 1 := by linarith [(hmem.1 p).2, (hmem.1 q).1]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hdiff_pos hdiff_lt.le (neg_nonpos.mpr hs)
    have hterm : ∀ x : P,
        c_x x * (if x ∈ U then ((1 / 2 : ℝ) ^ (n + 2)) ^ (a x - 1) else 1) ≤
          (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1) := fun x ↦ by
      have htx := ht x (Set.mem_univ x)
      by_cases hx : x ∈ U
      · simp only [l, r, hx, ↓reduceIte] at htx
        simp only [c_x, hx, ↓reduceIte]
        set p₀ := (1 / 2 : ℝ) ^ (n + 2)
        have hdiv_mem : t x / p₀ ∈ Set.Ioo (3 / 4 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rw [lt_div_iff₀ hpow_pos]
            calc (3 / 4 : ℝ) * p₀ = p₀ * (3 / 4) := mul_comm _ _
              _ < p₀ * α x := mul_lt_mul_of_pos_left (hα_gt x) hpow_pos
              _ < t x := htx.1
          · rw [div_lt_one hpow_pos]
            exact htx.2.trans (mul_lt_of_lt_one_right hpow_pos (hβ_lt x))
        have h1 : min ((3 / 4 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) ≤ (t x / p₀) ^ (a x - 1) :=
          rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hdiv_mem
        have htx_pos : 0 < t x := (mul_pos hpow_pos (by linarith [hα_gt x])).trans htx.1
        have hsub_mem : 1 - t x ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
          have htx_lt : t x < 1 / 4 := htx.2.trans (by nlinarith [hβ_lt x])
          exact ⟨by linarith, by linarith⟩
        have h2 : min ((1 / 2 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) ≤ (1 - t x) ^ (b x - 1) :=
          rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hsub_mem
        have htx_eq : (t x) ^ (a x - 1) = (t x / p₀) ^ (a x - 1) * p₀ ^ (a x - 1) := by
          rw [← Real.mul_rpow (div_nonneg htx_pos.le hpow_pos.le) hpow_pos.le,
            div_mul_cancel₀ _ hpow_pos.ne']
        rw [htx_eq]
        have h1' : min ((3 / 4 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
            min ((1 / 2 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) ≤
            (t x / p₀) ^ (a x - 1) * (1 - t x) ^ (b x - 1) :=
          mul_le_mul h1 h2 (rpow_pos_min_on_Ioo (by norm_num) (by norm_num)).le
            (Real.rpow_nonneg (by linarith [hdiv_mem.1]) _)
        calc min ((3 / 4 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
              min ((1 / 2 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) * p₀ ^ (a x - 1)
            ≤ ((t x / p₀) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) * p₀ ^ (a x - 1) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hpow_pos.le _)
          _ = (t x / p₀) ^ (a x - 1) * p₀ ^ (a x - 1) * (1 - t x) ^ (b x - 1) := by ring
      · simp only [l, r, hx, ↓reduceIte] at htx
        simp only [c_x, hx, ↓reduceIte, mul_one]
        have htx_mem : t x ∈ Set.Ioo (3 / 4 : ℝ) 1 :=
          ⟨(hα_gt x).trans htx.1, htx.2.trans (hβ_lt x)⟩
        have hsub_mem : 1 - t x ∈ Set.Ioo (1 - β x) (1 - α x) :=
          ⟨sub_lt_sub_left htx.2 1, sub_lt_sub_left htx.1 1⟩
        exact mul_le_mul
          (rpow_ge_min_on_Ioo (by norm_num) (by norm_num) htx_mem)
          (rpow_ge_min_on_Ioo (sub_pos.mpr (hβ_lt x)) (sub_lt_sub_left (hα_lt_β x) 1) hsub_mem)
          (rpow_pos_min_on_Ioo (sub_pos.mpr (hβ_lt x)) (sub_lt_sub_left (hα_lt_β x) 1)).le
          (Real.rpow_nonneg (by linarith [htx_mem.1]) _)
    have hprod_ge :
        ∏ x : P, (c_x x * (if x ∈ U then ((1 / 2 : ℝ) ^ (n + 2)) ^ (a x - 1) else 1)) ≤
          ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1) :=
      Finset.prod_le_prod₀ (fun x _ ↦ mul_nonneg (hc_pos x).le (by split_ifs <;> positivity))
        fun x _ ↦ hterm x
    have hrhs_nonneg : 0 ≤ F t :=
      mul_nonneg (Real.rpow_nonneg hdiff_pos.le _)
        (Finset.prod_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (hmem.1 x).1.le _)
            (Real.rpow_nonneg (sub_pos.mpr (hmem.1 x).2).le _))
    rw [Real.norm_of_nonneg hrhs_nonneg]
    have hprod_eq : C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, (a u - 1)) ≤
        ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1) := by
      refine le_trans ?_ hprod_ge
      rw [Finset.prod_mul_distrib]
      refine mul_le_mul_of_nonneg_left ?_ hC_val_pos.le
      rw [← Finset.prod_filter (p := (· ∈ U)) (f := fun x ↦ ((1 / 2 : ℝ) ^ (n + 2)) ^ (a x - 1))]
      have hfilt : Finset.univ.filter (· ∈ U) = U := by ext x; simp
      rw [hfilt, Real.rpow_sum_of_pos hpow_pos]
    have hsplit_exp :
        C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ u ∈ U, (a u - 1)) - s_eff) =
          ((1 / 2 : ℝ) ^ (n + 2)) ^ (-s_eff) *
            (C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, (a u - 1))) := by
      rw [sub_eq_add_neg, Real.rpow_add hpow_pos]
      ring
    rw [hsplit_exp]
    exact mul_le_mul hdiff_ge hprod_eq (by positivity) (Real.rpow_nonneg hdiff_pos.le _)
  let C_vol : ℝ := (1 / (8 * N)) ^ (Fintype.card P)
  have hC_vol_pos : 0 < C_vol := by positivity
  have hvol : ∀ n, volume (S n) = ENNReal.ofReal (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ U.card) := by
    intro n
    dsimp [S]
    rw [volume_pi, Measure.pi_pi]
    have hfac : ∀ x : P, volume (Set.Ioo (l n x) (r n x)) =
        ENNReal.ofReal ((1 / (8 * N)) * (if x ∈ U then (1 / 2 : ℝ) ^ (n + 2) else 1)) := by
      intro x
      rw [Real.volume_Ioo]
      congr 1
      by_cases hx : x ∈ U
      · simp only [l, r, hx, ↓reduceIte, β]; ring
      · simp only [l, r, hx, ↓reduceIte, β, mul_one]; ring
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg fun x _ ↦ by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [← Finset.prod_filter (p := (· ∈ U)) (f := fun _ ↦ (1 / 2 : ℝ) ^ (n + 2))]
    have hfilt : Finset.univ.filter (· ∈ U) = U := by ext x; simp
    rw [hfilt, Finset.prod_const]
  have hlint_ge : ∀ n : ℕ,
      ENNReal.ofReal (C_val * C_vol) ≤ ∫⁻ t in S n, ‖F t‖₊ := fun n ↦ by
    let M_n : ℝ := C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ u ∈ U, (a u - 1)) - s_eff)
    have hM_nonneg : 0 ≤ M_n := by positivity
    have h1 : ∀ᵐ t ∂(volume.restrict (S n)), ENNReal.ofReal M_n ≤ (‖F t‖₊ : ENNReal) := by
      filter_upwards [ae_restrict_mem (hS_meas n)] with t ht
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (hF_ge n t ht)
    have h2 : ENNReal.ofReal M_n * volume (S n) ≤ ∫⁻ t in S n, (‖F t‖₊ : ENNReal) := by
      calc ENNReal.ofReal M_n * volume (S n)
          = ∫⁻ _ in S n, ENNReal.ofReal M_n := (setLIntegral_const (S n) _).symm
        _ ≤ ∫⁻ t in S n, (‖F t‖₊ : ENNReal) := lintegral_mono_ae h1
    refine le_trans ?_ h2
    rw [hvol n, ← ENNReal.ofReal_mul hM_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hpow_le1 : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    have hrpow_ge1 : 1 ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ u ∈ U, a u) - s_eff) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpow_pos hpow_le1 (sub_nonpos.mpr hle)
    have hprod_eq : M_n * (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ U.card) =
        C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ u ∈ U, a u) - s_eff) := by
      dsimp [M_n]
      have hcard : ((1 / 2 : ℝ) ^ (n + 2)) ^ U.card =
          ((1 / 2 : ℝ) ^ (n + 2)) ^ (U.card : ℝ) := (Real.rpow_natCast _ _).symm
      rw [hcard]
      have hsum : ((∑ u ∈ U, (a u - 1)) - s_eff) + (U.card : ℝ) = (∑ u ∈ U, a u) - s_eff := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      calc C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ u ∈ U, (a u - 1)) - s_eff) *
            (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ (U.card : ℝ))
          = C_val * C_vol * (((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ u ∈ U, (a u - 1)) - s_eff) *
              ((1 / 2 : ℝ) ^ (n + 2)) ^ (U.card : ℝ)) := by ring
        _ = C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ u ∈ U, a u) - s_eff) := by
            rw [← Real.rpow_add hpow_pos, hsum]
    rw [hprod_eq]
    exact le_mul_of_one_le_right (mul_nonneg hC_val_pos.le hC_vol_pos.le) hrpow_ge1
  have hsum_top : (⊤ : ENNReal) ≤ ∫⁻ t in MultipleZeta.orderPolytope P, (‖F t‖₊ : ENNReal) := by
    have hunion : (⋃ n : ℕ, S n) ⊆ MultipleZeta.orderPolytope P := Set.iUnion_subset hS_sub
    calc (⊤ : ENNReal)
        = ∑' _ : ℕ, ENNReal.ofReal (C_val * C_vol) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos hC_val_pos hC_vol_pos)).ne').symm
      _ ≤ ∑' n : ℕ, ∫⁻ t in S n, (‖F t‖₊ : ENNReal) :=
          tsum_le_tsum hlint_ge
      _ = ∫⁻ t in (⋃ n : ℕ, S n), (‖F t‖₊ : ENNReal) :=
          (lintegral_iUnion hS_meas hS_disj _).symm
      _ ≤ ∫⁻ t in MultipleZeta.orderPolytope P, (‖F t‖₊ : ENNReal) :=
          lintegral_mono_set hunion
  exact absurd (lt_of_le_of_lt hsum_top hint.2) (lt_irrefl ⊤)

private lemma necessity_lower {P : Type*} [Fintype P] [PartialOrder P]
    {p q : P} (_hpq : p < q) {s : ℝ} (hs : 0 ≤ s) {a b : P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦ (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (MultipleZeta.orderPolytope P))
    (D : Finset P) (hDne : D.Nonempty) (hD : IsLowerSet (D : Set P)) :
    (if p ∈ D ∧ q ∈ D then s else 0) < ∑ d ∈ D, b d := by
  classical
  by_contra hle
  push Not at hle
  let N : ℝ := (Fintype.card P : ℝ) + 1
  have hN : 0 < N := by positivity
  let α : P → ℝ := fun x ↦ 1 - (N - 1 / 2 - (posetRank x : ℝ)) / (4 * N)
  let β : P → ℝ := fun x ↦ α x + 1 / (8 * N)
  have hα_gt : ∀ x, (3 / 4 : ℝ) < α x := fun x ↦ by
    have h0 : 0 ≤ (posetRank x : ℝ) := Nat.cast_nonneg _
    have hdiv : (N - 1 / 2 - (posetRank x : ℝ)) / (4 * N) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp [α]; linarith
  have hβ_lt : ∀ x, β x < 1 := fun x ↦ by
    have hrk : (posetRank x : ℝ) + 1 ≤ Fintype.card P := by
      exact_mod_cast posetRank_lt_card x
    have hdiv : 1 / (4 * N) ≤ (N - 1 / 2 - (posetRank x : ℝ)) / (4 * N) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      dsimp [N]; linarith
    have h84 : 1 / (8 * N) < 1 / (4 * N) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
    dsimp [β, α]; linarith
  have hα_lt_β : ∀ x, α x < β x := fun x ↦ by
    dsimp [β]; linarith [show (0 : ℝ) < 1 / (8 * N) by positivity]
  have hβ_lt_2α : ∀ x, β x < 2 * α x := fun x ↦ by
    linarith [hα_gt x, hβ_lt x]
  have hβ_lt_α_of_lt : ∀ {x y : P}, y < x → β y < α x := fun {x y} hyx ↦ by
    have hrk : (posetRank y : ℝ) + 1 ≤ posetRank x := by
      exact_mod_cast posetRank_strictMono hyx
    dsimp [β, α]
    have hstep : 1 / (4 * N) ≤
        (N - 1 / 2 - (posetRank y : ℝ)) / (4 * N) - (N - 1 / 2 - (posetRank x : ℝ)) / (4 * N) := by
      rw [← sub_div, div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have h84 : 1 / (8 * N) < 1 / (4 * N) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
    linarith
  let l : ℕ → P → ℝ := fun n x ↦
    if x ∈ D then 1 - (1 / 2 : ℝ) ^ (n + 2) * β x else 1 - β x
  let r : ℕ → P → ℝ := fun n x ↦
    if x ∈ D then 1 - (1 / 2 : ℝ) ^ (n + 2) * α x else 1 - α x
  let S : ℕ → Set (P → ℝ) := fun n ↦ Set.univ.pi fun x ↦ Set.Ioo (l n x) (r n x)
  have hS_sub : ∀ n, S n ⊆ MultipleZeta.orderPolytope P := fun n t ht ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (n + 2)
          = (1 / 2 : ℝ) ^ n * (1 / 4) := by ring
        _ ≤ 1 * (1 / 4) := by gcongr; exact pow_le_one₀ (by positivity) (by norm_num)
        _ = 1 / 4 := one_mul _
    refine ⟨fun x ↦ ?_, fun x y hyx ↦ ?_⟩
    · have htx := ht x (Set.mem_univ x)
      by_cases hx : x ∈ D
      · simp only [l, r, hx, ↓reduceIte] at htx
        have h1 : 0 < 1 - (1 / 2 : ℝ) ^ (n + 2) * β x := by nlinarith [hβ_lt x]
        have h2 : 1 - (1 / 2 : ℝ) ^ (n + 2) * α x < 1 := by
          have : 0 < (1 / 2 : ℝ) ^ (n + 2) * α x := mul_pos hpow_pos (by linarith [hα_gt x])
          linarith
        exact ⟨h1.trans htx.1, htx.2.trans h2⟩
      · simp only [l, r, hx, ↓reduceIte] at htx
        exact ⟨(sub_pos.mpr (hβ_lt x)).trans htx.1, htx.2.trans (by linarith [hα_gt x])⟩
    · have htx := ht x (Set.mem_univ x)
      have hty := ht y (Set.mem_univ y)
      by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        have hlt : (1 / 2 : ℝ) ^ (n + 2) * β y < (1 / 2 : ℝ) ^ (n + 2) * α x :=
          mul_lt_mul_of_pos_left (hβ_lt_α_of_lt hyx) hpow_pos
        linarith [htx.2, hty.1]
      · exfalso
        exact hy (hD hyx.le hx)
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        have h1 : 1 - α x < 1 / 4 := by linarith [hα_gt x]
        have h2 : 3 / 4 < 1 - (1 / 2 : ℝ) ^ (n + 2) * β y := by nlinarith [hβ_lt y]
        linarith [htx.2, hty.1]
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        have hlt : β y < α x := hβ_lt_α_of_lt hyx
        linarith [htx.2, hty.1]
  obtain ⟨d₀, hd₀⟩ := hDne
  have hS_disj : Pairwise fun m n ↦ Disjoint (S m) (S n) := fun m n hmn ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro t htm htn
    have hm := htm d₀ (Set.mem_univ d₀)
    have hn := htn d₀ (Set.mem_univ d₀)
    simp only [l, r, hd₀, ↓reduceIte] at hm hn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (m + 3) := by
        have : m + 3 ≤ n + 2 := by omega
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) this
      have h1 : (1 / 2 : ℝ) ^ (n + 2) * β d₀ ≤ (1 / 2 : ℝ) ^ (m + 3) * β d₀ :=
        mul_le_mul_of_nonneg_right hpow (by linarith [hα_gt d₀, hα_lt_β d₀])
      have h2 : (1 / 2 : ℝ) ^ (m + 3) * β d₀ < (1 / 2 : ℝ) ^ (m + 2) * α d₀ := by
        have : (1 / 2 : ℝ) ^ (m + 3) * β d₀ = (1 / 2 : ℝ) ^ (m + 2) * ((1 / 2 : ℝ) * β d₀) := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left (by linarith [hβ_lt_2α d₀]) (by positivity)
      linarith [hm.2, hn.1]
    · have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (n + 3) := by
        have : n + 3 ≤ m + 2 := by omega
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) this
      have h1 : (1 / 2 : ℝ) ^ (m + 2) * β d₀ ≤ (1 / 2 : ℝ) ^ (n + 3) * β d₀ :=
        mul_le_mul_of_nonneg_right hpow (by linarith [hα_gt d₀, hα_lt_β d₀])
      have h2 : (1 / 2 : ℝ) ^ (n + 3) * β d₀ < (1 / 2 : ℝ) ^ (n + 2) * α d₀ := by
        have : (1 / 2 : ℝ) ^ (n + 3) * β d₀ = (1 / 2 : ℝ) ^ (n + 2) * ((1 / 2 : ℝ) * β d₀) := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left (by linarith [hβ_lt_2α d₀]) (by positivity)
      linarith [hm.1, hn.2]
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  let F : (P → ℝ) → ℝ := fun t ↦
    (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)
  let c_x : P → ℝ := fun x ↦
    if x ∈ D then
      min ((1 / 2 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
        min ((3 / 4 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1))
    else
      min ((1 - β x) ^ (a x - 1)) ((1 - α x) ^ (a x - 1)) *
        min ((3 / 4 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1))
  have hc_pos : ∀ x, 0 < c_x x := fun x ↦ by
    dsimp [c_x]
    split_ifs
    · exact mul_pos (rpow_pos_min_on_Ioo (by norm_num) (by norm_num))
        (rpow_pos_min_on_Ioo (by norm_num) (by norm_num))
    · exact mul_pos (rpow_pos_min_on_Ioo (sub_pos.mpr (hβ_lt x)) (sub_lt_sub_left (hα_lt_β x) 1))
        (rpow_pos_min_on_Ioo (by norm_num) (by norm_num))
  let C_val : ℝ := ∏ x : P, c_x x
  have hC_val_pos : 0 < C_val := Finset.prod_pos fun x _ ↦ hc_pos x
  let s_eff : ℝ := if p ∈ D ∧ q ∈ D then s else 0
  have hF_ge : ∀ n, ∀ t ∈ S n,
      C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ d ∈ D, (b d - 1)) - s_eff) ≤ ‖F t‖ := fun n t ht ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (n + 2)
          = (1 / 2 : ℝ) ^ n * (1 / 4) := by ring
        _ ≤ 1 * (1 / 4) := by gcongr; exact pow_le_one₀ (by positivity) (by norm_num)
        _ = 1 / 4 := one_mul _
    have hmem := hS_sub n ht
    have hdiff_pos : 0 < t p - t q := sub_pos.mpr (hmem.2 q p _hpq)
    have hdiff_ge : ((1 / 2 : ℝ) ^ (n + 2)) ^ (-s_eff) ≤ (t p - t q) ^ (-s) := by
      by_cases hpqD : p ∈ D ∧ q ∈ D
      · simp only [s_eff, hpqD, and_self, ↓reduceIte]
        have htq := ht q (Set.mem_univ q)
        simp only [l, r, hpqD.2, ↓reduceIte] at htq
        have hsub_lt : 1 - t q < (1 / 2 : ℝ) ^ (n + 2) := by
          have : (1 / 2 : ℝ) ^ (n + 2) * β q < (1 / 2 : ℝ) ^ (n + 2) * 1 :=
            mul_lt_mul_of_pos_left (hβ_lt q) hpow_pos
          linarith [htq.1]
        have hdiff_lt : t p - t q < (1 / 2 : ℝ) ^ (n + 2) := by
          have : t p - t q < 1 - t q := by linarith [(hmem.1 p).2]
          linarith
        exact Real.rpow_le_rpow_of_nonpos hdiff_pos hdiff_lt.le (neg_nonpos.mpr hs)
      · simp only [s_eff, hpqD, ↓reduceIte, neg_zero, Real.rpow_zero]
        have hdiff_lt : t p - t q < 1 := by linarith [(hmem.1 p).2, (hmem.1 q).1]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hdiff_pos hdiff_lt.le (neg_nonpos.mpr hs)
    have hterm : ∀ x : P,
        c_x x * (if x ∈ D then ((1 / 2 : ℝ) ^ (n + 2)) ^ (b x - 1) else 1) ≤
          (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1) := fun x ↦ by
      have htx := ht x (Set.mem_univ x)
      by_cases hx : x ∈ D
      · simp only [l, r, hx, ↓reduceIte] at htx
        simp only [c_x, hx, ↓reduceIte]
        set p₀ := (1 / 2 : ℝ) ^ (n + 2)
        have hsub_pos : 0 < 1 - t x := by linarith [htx.2, mul_pos hpow_pos (by linarith [hα_gt x] : 0 < α x)]
        have hdiv_mem : (1 - t x) / p₀ ∈ Set.Ioo (3 / 4 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rw [lt_div_iff₀ hpow_pos]
            calc (3 / 4 : ℝ) * p₀ = p₀ * (3 / 4) := mul_comm _ _
              _ < p₀ * α x := mul_lt_mul_of_pos_left (hα_gt x) hpow_pos
              _ < 1 - t x := by linarith [htx.2]
          · rw [div_lt_one hpow_pos]
            have h1 : 1 - t x < p₀ * β x := by linarith [htx.1]
            exact h1.trans (mul_lt_of_lt_one_right hpow_pos (hβ_lt x))
        have h2 : min ((3 / 4 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) ≤ ((1 - t x) / p₀) ^ (b x - 1) :=
          rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hdiv_mem
        have htx_mem : t x ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
          have h1 : 1 / 2 < t x := by nlinarith [htx.1, hβ_lt x]
          have h2 : t x < 1 := by linarith [htx.2, mul_pos hpow_pos (by linarith [hα_gt x] : 0 < α x)]
          exact ⟨h1, h2⟩
        have h1 : min ((1 / 2 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) ≤ (t x) ^ (a x - 1) :=
          rpow_ge_min_on_Ioo (by norm_num) (by norm_num) htx_mem
        have hsub_eq : (1 - t x) ^ (b x - 1) = ((1 - t x) / p₀) ^ (b x - 1) * p₀ ^ (b x - 1) := by
          rw [← Real.mul_rpow (div_nonneg hsub_pos.le hpow_pos.le) hpow_pos.le,
            div_mul_cancel₀ _ hpow_pos.ne']
        rw [hsub_eq]
        have h1' : min ((1 / 2 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
            min ((3 / 4 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) ≤
            (t x) ^ (a x - 1) * ((1 - t x) / p₀) ^ (b x - 1) :=
          mul_le_mul h1 h2 (rpow_pos_min_on_Ioo (by norm_num) (by norm_num)).le
            (Real.rpow_nonneg (by linarith [htx_mem.1]) _)
        calc min ((1 / 2 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
              min ((3 / 4 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) * p₀ ^ (b x - 1)
            ≤ ((t x) ^ (a x - 1) * ((1 - t x) / p₀) ^ (b x - 1)) * p₀ ^ (b x - 1) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hpow_pos.le _)
          _ = (t x) ^ (a x - 1) * (((1 - t x) / p₀) ^ (b x - 1) * p₀ ^ (b x - 1)) := by ring
      · simp only [l, r, hx, ↓reduceIte] at htx
        simp only [c_x, hx, ↓reduceIte, mul_one]
        have htx_mem : t x ∈ Set.Ioo (1 - β x) (1 - α x) := ⟨htx.1, htx.2⟩
        have hsub_mem : 1 - t x ∈ Set.Ioo (3 / 4 : ℝ) 1 :=
          ⟨by linarith [htx.2, hα_gt x], by linarith [htx.1, hβ_lt x]⟩
        exact mul_le_mul
          (rpow_ge_min_on_Ioo (sub_pos.mpr (hβ_lt x)) (sub_lt_sub_left (hα_lt_β x) 1) htx_mem)
          (rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hsub_mem)
          (rpow_pos_min_on_Ioo (by norm_num) (by norm_num)).le
          (Real.rpow_nonneg (by linarith [htx_mem.1, hβ_lt x]) _)
    have hprod_ge :
        ∏ x : P, (c_x x * (if x ∈ D then ((1 / 2 : ℝ) ^ (n + 2)) ^ (b x - 1) else 1)) ≤
          ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1) :=
      Finset.prod_le_prod₀ (fun x _ ↦ mul_nonneg (hc_pos x).le (by split_ifs <;> positivity))
        fun x _ ↦ hterm x
    have hrhs_nonneg : 0 ≤ F t :=
      mul_nonneg (Real.rpow_nonneg hdiff_pos.le _)
        (Finset.prod_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (hmem.1 x).1.le _)
            (Real.rpow_nonneg (sub_pos.mpr (hmem.1 x).2).le _))
    rw [Real.norm_of_nonneg hrhs_nonneg]
    have hprod_eq : C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, (b d - 1)) ≤
        ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1) := by
      refine le_trans ?_ hprod_ge
      rw [Finset.prod_mul_distrib]
      refine mul_le_mul_of_nonneg_left ?_ hC_val_pos.le
      rw [← Finset.prod_filter (p := (· ∈ D)) (f := fun x ↦ ((1 / 2 : ℝ) ^ (n + 2)) ^ (b x - 1))]
      have hfilt : Finset.univ.filter (· ∈ D) = D := by ext x; simp
      rw [hfilt, Real.rpow_sum_of_pos hpow_pos]
    have hsplit_exp :
        C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ d ∈ D, (b d - 1)) - s_eff) =
          ((1 / 2 : ℝ) ^ (n + 2)) ^ (-s_eff) *
            (C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, (b d - 1))) := by
      rw [sub_eq_add_neg, Real.rpow_add hpow_pos]
      ring
    rw [hsplit_exp]
    exact mul_le_mul hdiff_ge hprod_eq (by positivity) (Real.rpow_nonneg hdiff_pos.le _)
  let C_vol : ℝ := (1 / (8 * N)) ^ (Fintype.card P)
  have hC_vol_pos : 0 < C_vol := by positivity
  have hvol : ∀ n, volume (S n) = ENNReal.ofReal (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ D.card) := by
    intro n
    dsimp [S]
    rw [volume_pi, Measure.pi_pi]
    have hfac : ∀ x : P, volume (Set.Ioo (l n x) (r n x)) =
        ENNReal.ofReal ((1 / (8 * N)) * (if x ∈ D then (1 / 2 : ℝ) ^ (n + 2) else 1)) := by
      intro x
      rw [Real.volume_Ioo]
      congr 1
      by_cases hx : x ∈ D
      · simp only [l, r, hx, ↓reduceIte, β]; ring
      · simp only [l, r, hx, ↓reduceIte, β, mul_one]; ring
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg fun x _ ↦ by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [← Finset.prod_filter (p := (· ∈ D)) (f := fun _ ↦ (1 / 2 : ℝ) ^ (n + 2))]
    have hfilt : Finset.univ.filter (· ∈ D) = D := by ext x; simp
    rw [hfilt, Finset.prod_const]
  have hlint_ge : ∀ n : ℕ,
      ENNReal.ofReal (C_val * C_vol) ≤ ∫⁻ t in S n, ‖F t‖₊ := fun n ↦ by
    let M_n : ℝ := C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ d ∈ D, (b d - 1)) - s_eff)
    have hM_nonneg : 0 ≤ M_n := by positivity
    have h1 : ∀ᵐ t ∂(volume.restrict (S n)), ENNReal.ofReal M_n ≤ (‖F t‖₊ : ENNReal) := by
      filter_upwards [ae_restrict_mem (hS_meas n)] with t ht
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (hF_ge n t ht)
    have h2 : ENNReal.ofReal M_n * volume (S n) ≤ ∫⁻ t in S n, (‖F t‖₊ : ENNReal) := by
      calc ENNReal.ofReal M_n * volume (S n)
          = ∫⁻ _ in S n, ENNReal.ofReal M_n := (setLIntegral_const (S n) _).symm
        _ ≤ ∫⁻ t in S n, (‖F t‖₊ : ENNReal) := lintegral_mono_ae h1
    refine le_trans ?_ h2
    rw [hvol n, ← ENNReal.ofReal_mul hM_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hpow_le1 : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    have hrpow_ge1 : 1 ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ d ∈ D, b d) - s_eff) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpow_pos hpow_le1 (sub_nonpos.mpr hle)
    have hprod_eq : M_n * (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ D.card) =
        C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ d ∈ D, b d) - s_eff) := by
      dsimp [M_n]
      have hcard : ((1 / 2 : ℝ) ^ (n + 2)) ^ D.card =
          ((1 / 2 : ℝ) ^ (n + 2)) ^ (D.card : ℝ) := (Real.rpow_natCast _ _).symm
      rw [hcard]
      have hsum : ((∑ d ∈ D, (b d - 1)) - s_eff) + (D.card : ℝ) = (∑ d ∈ D, b d) - s_eff := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      calc C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ d ∈ D, (b d - 1)) - s_eff) *
            (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ (D.card : ℝ))
          = C_val * C_vol * (((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ d ∈ D, (b d - 1)) - s_eff) *
              ((1 / 2 : ℝ) ^ (n + 2)) ^ (D.card : ℝ)) := by ring
        _ = C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ ((∑ d ∈ D, b d) - s_eff) := by
            rw [← Real.rpow_add hpow_pos, hsum]
    rw [hprod_eq]
    exact le_mul_of_one_le_right (mul_nonneg hC_val_pos.le hC_vol_pos.le) hrpow_ge1
  have hsum_top : (⊤ : ENNReal) ≤ ∫⁻ t in MultipleZeta.orderPolytope P, (‖F t‖₊ : ENNReal) := by
    have hunion : (⋃ n : ℕ, S n) ⊆ MultipleZeta.orderPolytope P := Set.iUnion_subset hS_sub
    calc (⊤ : ENNReal)
        = ∑' _ : ℕ, ENNReal.ofReal (C_val * C_vol) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos hC_val_pos hC_vol_pos)).ne').symm
      _ ≤ ∑' n : ℕ, ∫⁻ t in S n, (‖F t‖₊ : ENNReal) :=
          tsum_le_tsum hlint_ge
      _ = ∫⁻ t in (⋃ n : ℕ, S n), (‖F t‖₊ : ENNReal) :=
          (lintegral_iUnion hS_meas hS_disj _).symm
      _ ≤ ∫⁻ t in MultipleZeta.orderPolytope P, (‖F t‖₊ : ENNReal) :=
          lintegral_mono_set hunion
  exact absurd (lt_of_le_of_lt hsum_top hint.2) (lt_irrefl ⊤)

private lemma necessity_interval {P : Type*} [Fintype P] [PartialOrder P]
    {p q : P} (hpq : p < q) {s : ℝ} (hs : 0 ≤ s) {a b : P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦ (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (MultipleZeta.orderPolytope P)) :
    s < ((Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q).card : ℝ) - 1 := by
  classical
  let I : Finset P := Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q
  have hpI : p ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hpq.le⟩
  have hqI : q ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.le, le_rfl⟩
  by_contra hle
  push Not at hle
  let N : ℝ := (Fintype.card P : ℝ) + 1
  have hN : 0 < N := by positivity
  let γ : P → ℝ := fun x ↦ 1 - ((posetRank x : ℝ) + 1) / (2 * N)
  let δ : P → ℝ := fun x ↦ γ x + 1 / (8 * N)
  have hγ_pos : ∀ x, 0 < γ x := fun x ↦ by
    have hrk : (posetRank x : ℝ) + 1 ≤ Fintype.card P := by
      exact_mod_cast posetRank_lt_card x
    have hdiv : ((posetRank x : ℝ) + 1) / (2 * N) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp [γ]; linarith
  have hδ_lt_one : ∀ x, δ x < 1 := fun x ↦ by
    have h0 : 0 ≤ (posetRank x : ℝ) := Nat.cast_nonneg _
    have h1 : 1 / (8 * N) < 1 / (2 * N) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
    have h2 : 1 / (2 * N) ≤ ((posetRank x : ℝ) + 1) / (2 * N) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    dsimp [δ, γ]; linarith
  have hγ_lt_δ : ∀ x, γ x < δ x := fun x ↦ by
    dsimp [δ]; linarith [show (0 : ℝ) < 1 / (8 * N) by positivity]
  have hδ_lt_γ_of_lt : ∀ {x y : P}, y < x → δ x < γ y := fun {x y} hyx ↦ by
    have hrk : (posetRank y : ℝ) + 1 ≤ posetRank x := by
      exact_mod_cast posetRank_strictMono hyx
    have hstep : 1 / (2 * N) ≤ ((posetRank x : ℝ) + 1) / (2 * N) - ((posetRank y : ℝ) + 1) / (2 * N) := by
      rw [← sub_div, div_le_div_iff_of_pos_right (by positivity)]; linarith
    have h82 : 1 / (8 * N) < 1 / (2 * N) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
    dsimp [δ, γ]; linarith
  let c : P → ℝ := fun x ↦ γ x - δ q
  let d : P → ℝ := fun x ↦ δ x - δ q
  have hc_pos : ∀ x ∈ I, x ≠ q → 0 < c x := fun x hx hxq ↦ by
    have hx_le : x ≤ q := (Finset.mem_filter.mp hx).2.2
    have hx_lt : x < q := lt_of_le_of_ne hx_le hxq
    exact sub_pos.mpr (hδ_lt_γ_of_lt hx_lt)
  have hd_lt_one : ∀ x ∈ I, x ≠ q → d x < 1 := fun x hx hxq ↦ by
    have h1 : δ x < 1 := hδ_lt_one x
    have h2 : 0 < δ q := (hγ_pos q).trans (hγ_lt_δ q)
    dsimp [d]; linarith
  have hd_lt_2c_p : d p < 2 * c p := by
    have hrk : (posetRank p : ℝ) + 1 ≤ posetRank q := by
      exact_mod_cast posetRank_strictMono hpq
    have h1 : 1 / (2 * N) ≤ γ p - γ q := by
      have hsub : γ p - γ q =
          ((posetRank q : ℝ) + 1) / (2 * N) - ((posetRank p : ℝ) + 1) / (2 * N) := by
        dsimp [γ]; ring
      rw [hsub, ← sub_div, div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have h2 : 3 * (1 / (8 * N)) < 1 / (2 * N) := by
      have h4 : 1 / (2 * N) = 4 * (1 / (8 * N)) := by field_simp; norm_num
      linarith [show (0 : ℝ) < 1 / (8 * N) by positivity]
    dsimp [d, c, δ] at *
    linarith [show (0 : ℝ) < 1 / (8 * N) by positivity]
  -- Shear equivalence Ψ : (P → ℝ) ≃ᵐ (P → ℝ) adding t q to x ∈ I \ {q}
  let Ψ_fun : (P → ℝ) → (P → ℝ) := fun u x ↦
    if x ∈ I ∧ x ≠ q then u x + u q else u x
  let Ψ_inv : (P → ℝ) → (P → ℝ) := fun t x ↦
    if x ∈ I ∧ x ≠ q then t x - t q else t x
  have hΨ_left : Function.LeftInverse Ψ_inv Ψ_fun := fun u ↦ by
    ext x; dsimp [Ψ_inv, Ψ_fun]
    have hq : ¬ (q ∈ I ∧ q ≠ q) := fun h' ↦ h'.2 rfl
    split_ifs with h <;> simp only [hq, ↓reduceIte, add_sub_cancel_right]
  have hΨ_right : Function.RightInverse Ψ_inv Ψ_fun := fun t ↦ by
    ext x; dsimp [Ψ_inv, Ψ_fun]
    have hq : ¬ (q ∈ I ∧ q ≠ q) := fun h' ↦ h'.2 rfl
    split_ifs with h <;> simp only [hq, ↓reduceIte, sub_add_cancel]
  let Ψ : (P → ℝ) ≃ᵐ (P → ℝ) :=
    { toFun := Ψ_fun
      invFun := Ψ_inv
      left_inv := hΨ_left
      right_inv := hΨ_right
      measurable_toFun := measurable_pi_iff.mpr fun x ↦ by
        dsimp [Ψ_fun]; split_ifs
        · exact (measurable_pi_apply x).add (measurable_pi_apply q)
        · exact measurable_pi_apply x
      measurable_invFun := measurable_pi_iff.mpr fun x ↦ by
        dsimp [Ψ_inv]; split_ifs
        · exact (measurable_pi_apply x).sub (measurable_pi_apply q)
        · exact measurable_pi_apply x }
  have hΨ_mp : MeasurePreserving Ψ volume volume := by
    let σ : Unit ⊕ {x : P // x ≠ q} ≃ P :=
      { toFun := Sum.elim (fun _ ↦ q) Subtype.val
        invFun := fun x ↦ if h : x = q then Sum.inl () else Sum.inr ⟨x, h⟩
        left_inv := fun s ↦ by
          rcases s with ⟨⟩ | ⟨x, hx⟩
          · simp
          · simp [hx]
        right_inv := fun x ↦ by
          dsimp; split_ifs with h <;> simp [h] }
    let e_sum : (Unit ⊕ {x : P // x ≠ q} → ℝ) ≃ᵐ (P → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ
    let e_split : (Unit ⊕ {x : P // x ≠ q} → ℝ) ≃ᵐ ℝ × ({x : P // x ≠ q} → ℝ) :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {x : P // x ≠ q} ↦ ℝ)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit ℝ) (MeasurableEquiv.refl _))
    let Φ : ℝ × ({x : P // x ≠ q} → ℝ) ≃ᵐ (P → ℝ) := e_split.symm.trans e_sum
    have hΦ_mp : MeasurePreserving Φ volume volume := by
      have he_sum : MeasurePreserving e_sum volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ
      have he_split : MeasurePreserving
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {x : P // x ≠ q} ↦ ℝ)).symm volume volume :=
        (volume_measurePreserving_sumPiEquivProdPi _).symm
      have he_unit : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ).symm volume volume :=
        ⟨(MeasurableEquiv.funUnique Unit ℝ).symm.measurable, by
          rw [volume_pi]; symm
          refine Measure.pi_eq fun s hs ↦ ?_
          rw [Measure.map_apply (MeasurableEquiv.funUnique Unit ℝ).symm.measurable
            (MeasurableSet.univ_pi hs)]
          have hpre : (MeasurableEquiv.funUnique Unit ℝ).symm ⁻¹' (Set.univ.pi s) = s () := by
            ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
              MeasurableEquiv.funUnique_symm_apply]
            exact ⟨fun h ↦ h (), fun h () ↦ h⟩
          rw [hpre, Fintype.prod_unique]⟩
      exact he_sum.comp (he_split.comp (he_unit.prod (MeasurePreserving.id volume)))
    let shear : ℝ × ({x : P // x ≠ q} → ℝ) ≃ᵐ ℝ × ({x : P // x ≠ q} → ℝ) :=
      { toFun := fun ⟨y, v⟩ ↦ ⟨y, v + fun i ↦ if i.1 ∈ I then y else 0⟩
        invFun := fun ⟨y, v⟩ ↦ ⟨y, v - fun i ↦ if i.1 ∈ I then y else 0⟩
        left_inv := fun ⟨y, v⟩ ↦ by ext <;> simp
        right_inv := fun ⟨y, v⟩ ↦ by ext <;> simp
        measurable_toFun := by
          refine measurable_fst.prodMk (measurable_snd.add ?_)
          refine measurable_pi_iff.mpr fun i ↦ ?_
          exact Measurable.ite (by by_cases h : i.1 ∈ I <;> simp [h]) measurable_fst measurable_const
        measurable_invFun := by
          refine measurable_fst.prodMk (measurable_snd.sub ?_)
          refine measurable_pi_iff.mpr fun i ↦ ?_
          exact Measurable.ite (by by_cases h : i.1 ∈ I <;> simp [h]) measurable_fst measurable_const }
    have hshear_mp : MeasurePreserving shear volume volume := by
      rw [Measure.volume_eq_prod]
      refine ⟨shear.measurable, ?_⟩
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply shear.measurable (hs.prod ht), Measure.prod_apply (shear.measurable (hs.prod ht))]
      have hsec : ∀ y : ℝ, volume (Prod.mk y ⁻¹' (shear ⁻¹' (s ×ˢ t))) =
          s.indicator (fun _ ↦ volume t) y := fun y ↦ by
        by_cases hy : y ∈ s
        · simp only [Set.indicator_of_mem hy]
          have hpre : Prod.mk y ⁻¹' (shear ⁻¹' (s ×ˢ t)) =
              (fun v : {x : P // x ≠ q} → ℝ ↦ v + fun i ↦ if i.1 ∈ I then y else 0) ⁻¹' t := by
            ext v; simp [shear, hy]
          rw [hpre, (measurePreserving_add_right volume _).measure_preimage ht.nullMeasurableSet]
        · simp only [Set.indicator_of_notMem hy]
          have hpre : Prod.mk y ⁻¹' (shear ⁻¹' (s ×ˢ t)) = ∅ := by
            ext v; simp [shear, hy]
          rw [hpre, measure_empty]
      simp_rw [hsec, lintegral_indicator hs, setLIntegral_const, mul_comm]
    have hΨ_eq : (Ψ : (P → ℝ) → (P → ℝ)) = Φ ∘ shear ∘ Φ.symm := by
      ext u x
      dsimp [Φ, shear, e_sum, e_split, Ψ, Ψ_fun]
      by_cases hx : x = q
      · have hnq : ¬ (x ∈ I ∧ x ≠ q) := fun h ↦ h.2 hx
        simp only [hnq, ↓reduceIte]
        have hσ : x = σ (Sum.inl ()) := hx
        rw [hσ]
        change _ = Equiv.piCongrLeft (fun _ ↦ ℝ) σ (e_split.symm _) (σ (Sum.inl ()))
        rw [Equiv.piCongrLeft_apply_apply]
        rfl
      · have hσ : x = σ (Sum.inr ⟨x, hx⟩) := rfl
        rw [hσ]
        change _ = Equiv.piCongrLeft (fun _ ↦ ℝ) σ (e_split.symm _) (σ (Sum.inr ⟨x, hx⟩))
        rw [Equiv.piCongrLeft_apply_apply]
        have h_eval : (e_split.symm
            ((e_split (e_sum.symm u)).1,
              (e_split (e_sum.symm u)).2 + fun i ↦ if i.1 ∈ I then (e_split (e_sum.symm u)).1 else 0))
            (Sum.inr ⟨x, hx⟩) = u x + (if x ∈ I then u q else 0) := by
          have h1 : (e_split (e_sum.symm u)).1 = u q := rfl
          have h2 : (e_split (e_sum.symm u)).2 ⟨x, hx⟩ = u x := rfl
          change ((e_split (e_sum.symm u)).2 ⟨x, hx⟩ +
            if x ∈ I then (e_split (e_sum.symm u)).1 else 0) = u x + (if x ∈ I then u q else 0)
          rw [h1, h2]
        change _ = e_split.symm
          ((e_split (e_sum.symm u)).1,
            (e_split (e_sum.symm u)).2 + fun i ↦ if i.1 ∈ I then (e_split (e_sum.symm u)).1 else 0)
          (Sum.inr ⟨x, hx⟩)
        rw [h_eval]
        by_cases hxI : x ∈ I
        · simp [← hσ, hxI, hx]
        · simp [← hσ, hxI]
    -- Simpler: Ψ = Φ ∘ shear ∘ Φ.symm is MeasurePreserving
    have hΨ_eq' : (Ψ : (P → ℝ) → (P → ℝ)) = (Φ.symm.trans (shear.trans Φ)) := hΨ_eq
    rw [hΨ_eq']
    exact hΦ_mp.comp (hshear_mp.comp hΦ_mp.symm)
  let box_l : ℕ → P → ℝ := fun n x ↦
    if x = q then 1 / 2
    else if x ∈ I then (1 / 2 : ℝ) ^ (n + 4) * c x
    else if x < q then 3 / 4 + (1 / 8) * γ x
    else 1 / 4 + (1 / 8) * γ x
  let box_r : ℕ → P → ℝ := fun n x ↦
    if x = q then 9 / 16
    else if x ∈ I then (1 / 2 : ℝ) ^ (n + 4) * d x
    else if x < q then 3 / 4 + (1 / 8) * δ x
    else 1 / 4 + (1 / 8) * δ x
  let Box : ℕ → Set (P → ℝ) := fun n ↦ Set.univ.pi fun x ↦ Set.Ioo (box_l n x) (box_r n x)
  let S : ℕ → Set (P → ℝ) := fun n ↦ Ψ '' Box n
  have hBox_meas : ∀ n, MeasurableSet (Box n) := fun n ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    Ψ.measurableEmbedding.measurableSet_image.mpr (hBox_meas n)
  have hS_sub : ∀ n, S n ⊆ MultipleZeta.orderPolytope P := fun n t ht ↦ by
    rcases ht with ⟨u, hu, rfl⟩
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 4) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (n + 4) ≤ 1 / 16 := by
      calc (1 / 2 : ℝ) ^ (n + 4)
          = (1 / 2 : ℝ) ^ n * (1 / 16) := by ring
        _ ≤ 1 * (1 / 16) := by gcongr; exact pow_le_one₀ (by positivity) (by norm_num)
        _ = 1 / 16 := one_mul _
    have huq := hu q (Set.mem_univ q)
    simp only [box_l, box_r, ↓reduceIte] at huq
    have hΨ_I : ∀ x ∈ I, Ψ u x ∈ Set.Ioo (1 / 2 : ℝ) (5 / 8) := fun x hx ↦ by
      by_cases hxq : x = q
      · have hΨq : Ψ u x = u q := by simp [Ψ, Ψ_fun, hxq]
        rw [hΨq]; exact ⟨huq.1, by linarith [huq.2]⟩
      · have hux := hu x (Set.mem_univ x)
        simp only [box_l, box_r, hxq, ↓reduceIte, hx] at hux
        have hΨx : Ψ u x = u x + u q := by simp [Ψ, Ψ_fun, hx, hxq]
        rw [hΨx]
        have hux_pos : 0 < u x := (mul_pos hpow_pos (hc_pos x hx hxq)).trans hux.1
        have hux_lt : u x < 1 / 16 := by
          have : u x < (1 / 2 : ℝ) ^ (n + 4) * 1 :=
            hux.2.trans (mul_lt_mul_of_pos_left (hd_lt_one x hx hxq) hpow_pos)
          linarith
        exact ⟨by linarith [huq.1], by linarith [huq.2]⟩
    have hΨ_notI : ∀ x ∉ I, (x < q → Ψ u x ∈ Set.Ioo (3 / 4 : ℝ) (7 / 8)) ∧
        (¬ x < q → Ψ u x ∈ Set.Ioo (1 / 4 : ℝ) (3 / 8)) := fun x hx ↦ by
      have hxq : x ≠ q := fun h ↦ hx (h ▸ hqI)
      have hux := hu x (Set.mem_univ x)
      simp only [box_l, box_r, hxq, ↓reduceIte, hx] at hux
      have hΨx : Ψ u x = u x := by simp [Ψ, Ψ_fun, hx]
      rw [hΨx]
      split_ifs at hux with hltq
      · exact ⟨fun _ ↦ ⟨by linarith [hux.1, hγ_pos x], by linarith [hux.2, hδ_lt_one x]⟩,
          fun h ↦ absurd hltq h⟩
      · exact ⟨fun h ↦ absurd h hltq,
          fun _ ↦ ⟨by linarith [hux.1, hγ_pos x], by linarith [hux.2, hδ_lt_one x]⟩⟩
    refine ⟨fun x ↦ ?_, fun x y hyx ↦ ?_⟩
    · by_cases hx : x ∈ I
      · exact ⟨by linarith [(hΨ_I x hx).1], by linarith [(hΨ_I x hx).2]⟩
      · by_cases hltq : x < q
        · exact ⟨by linarith [((hΨ_notI x hx).1 hltq).1], by linarith [((hΨ_notI x hx).1 hltq).2]⟩
        · exact ⟨by linarith [((hΨ_notI x hx).2 hltq).1], by linarith [((hΨ_notI x hx).2 hltq).2]⟩
    · by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
      · by_cases hxq : x = q
        · have hyq : y ≠ q := hxq ▸ hyx.ne
          have huy := hu y (Set.mem_univ y)
          simp only [box_l, box_r, hyq, ↓reduceIte, hy] at huy
          have hΨq : Ψ u x = u q := by simp [Ψ, Ψ_fun, hxq]
          have hΨy : Ψ u y = u y + u q := by simp [Ψ, Ψ_fun, hy, hyq]
          rw [hΨq, hΨy]
          linarith [(mul_pos hpow_pos (hc_pos y hy hyq)).trans huy.1]
        · by_cases hyq : y = q
          · exfalso
            have hxp : p ≤ x := (Finset.mem_filter.mp hx).2.1
            have hxq' : x ≤ q := (Finset.mem_filter.mp hx).2.2
            exact hxq (le_antisymm hxq' (hyq ▸ hyx.le))
          · have hux := hu x (Set.mem_univ x)
            have huy := hu y (Set.mem_univ y)
            simp only [box_l, box_r, hxq, hyq, ↓reduceIte, hx, hy] at hux huy
            have hΨx : Ψ u x = u x + u q := by simp [Ψ, Ψ_fun, hx, hxq]
            have hΨy : Ψ u y = u y + u q := by simp [Ψ, Ψ_fun, hy, hyq]
            rw [hΨx, hΨy]
            have hlt : (1 / 2 : ℝ) ^ (n + 4) * d x < (1 / 2 : ℝ) ^ (n + 4) * c y :=
              mul_lt_mul_of_pos_left (sub_lt_sub_right (hδ_lt_γ_of_lt hyx) (δ q)) hpow_pos
            linarith [hux.2, huy.1]
      · have hxq : x ≤ q := (Finset.mem_filter.mp hx).2.2
        have hyq : y < q := hyx.trans_le hxq
        have hlt : Ψ u x < 5 / 8 := (hΨ_I x hx).2
        have hgt : 3 / 4 < Ψ u y := ((hΨ_notI y hy).1 hyq).1
        linarith
      · by_cases hxq : x < q
        · exfalso
          have hyp : p ≤ y := (Finset.mem_filter.mp hy).2.1
          have hxp : p < x := hyp.trans_lt hyx
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp.le, hxq.le⟩)
        · have hlt : Ψ u x < 3 / 8 := ((hΨ_notI x hx).2 hxq).2
          have hgt : 1 / 2 < Ψ u y := (hΨ_I y hy).1
          linarith
      · by_cases hxq : x < q
        · have hyq : y < q := hyx.trans hxq
          have hux := hu x (Set.mem_univ x)
          have huy := hu y (Set.mem_univ y)
          have hx_ne : x ≠ q := hxq.ne
          have hy_ne : y ≠ q := hyq.ne
          simp only [box_l, box_r, hx_ne, hy_ne, ↓reduceIte, hx, hy, hxq, hyq] at hux huy
          have hΨx : Ψ u x = u x := by simp [Ψ, Ψ_fun, hx]
          have hΨy : Ψ u y = u y := by simp [Ψ, Ψ_fun, hy]
          rw [hΨx, hΨy]
          have hlt : 3 / 4 + (1 / 8) * δ x < 3 / 4 + (1 / 8) * γ y := by
            linarith [hδ_lt_γ_of_lt hyx]
          linarith [hux.2, huy.1]
        · by_cases hyq : y < q
          · have hlt : Ψ u x < 3 / 8 := ((hΨ_notI x hx).2 hxq).2
            have hgt : 3 / 4 < Ψ u y := ((hΨ_notI y hy).1 hyq).1
            linarith
          · have hux := hu x (Set.mem_univ x)
            have huy := hu y (Set.mem_univ y)
            have hx_ne : x ≠ q := fun h ↦ hx (h ▸ hqI)
            have hy_ne : y ≠ q := fun h ↦ hy (h ▸ hqI)
            simp only [box_l, box_r, hx_ne, hy_ne, ↓reduceIte, hx, hy, hxq, hyq] at hux huy
            have hΨx : Ψ u x = u x := by simp [Ψ, Ψ_fun, hx]
            have hΨy : Ψ u y = u y := by simp [Ψ, Ψ_fun, hy]
            rw [hΨx, hΨy]
            have hlt : 1 / 4 + (1 / 8) * δ x < 1 / 4 + (1 / 8) * γ y := by
              linarith [hδ_lt_γ_of_lt hyx]
            linarith [hux.2, huy.1]
  have hS_disj : Pairwise fun m n ↦ Disjoint (S m) (S n) := fun m n hmn ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro t htm htn
    rcases htm with ⟨u₁, hu₁, rfl⟩
    rcases htn with ⟨u₂, hu₂, hEq⟩
    have hp_ne : p ≠ q := hpq.ne
    have h1 : u₁ p = Ψ u₁ p - Ψ u₁ q := by
      simp [Ψ, Ψ_fun, hpI, hp_ne]
    have h2 : u₂ p = Ψ u₂ p - Ψ u₂ q := by
      simp [Ψ, Ψ_fun, hpI, hp_ne]
    have hup_eq : u₁ p = u₂ p := by rw [h1, h2, hEq]
    have hm := hu₁ p (Set.mem_univ p)
    have hn := hu₂ p (Set.mem_univ p)
    simp only [box_l, box_r, hp_ne, ↓reduceIte, hpI] at hm hn
    rw [← hup_eq] at hn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hpow : (1 / 2 : ℝ) ^ (n + 4) ≤ (1 / 2 : ℝ) ^ (m + 5) := by
        have : m + 5 ≤ n + 4 := by omega
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) this
      have ha1 : (1 / 2 : ℝ) ^ (n + 4) * d p ≤ (1 / 2 : ℝ) ^ (m + 5) * d p :=
        mul_le_mul_of_nonneg_right hpow (by linarith [hc_pos p hpI hp_ne, hγ_lt_δ p])
      have ha2 : (1 / 2 : ℝ) ^ (m + 5) * d p < (1 / 2 : ℝ) ^ (m + 4) * c p := by
        have : (1 / 2 : ℝ) ^ (m + 5) * d p = (1 / 2 : ℝ) ^ (m + 4) * ((1 / 2 : ℝ) * d p) := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left (by linarith [hd_lt_2c_p]) (by positivity)
      linarith [hm.1, hn.2]
    · have hpow : (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ (n + 5) := by
        have : n + 5 ≤ m + 4 := by omega
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) this
      have ha1 : (1 / 2 : ℝ) ^ (m + 4) * d p ≤ (1 / 2 : ℝ) ^ (n + 5) * d p :=
        mul_le_mul_of_nonneg_right hpow (by linarith [hc_pos p hpI hp_ne, hγ_lt_δ p])
      have ha2 : (1 / 2 : ℝ) ^ (n + 5) * d p < (1 / 2 : ℝ) ^ (n + 4) * c p := by
        have : (1 / 2 : ℝ) ^ (n + 5) * d p = (1 / 2 : ℝ) ^ (n + 4) * ((1 / 2 : ℝ) * d p) := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left (by linarith [hd_lt_2c_p]) (by positivity)
      linarith [hm.2, hn.1]
  let F : (P → ℝ) → ℝ := fun t ↦
    (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)
  let c_x : P → ℝ := fun x ↦
    min ((1 / 4 : ℝ) ^ (a x - 1)) ((7 / 8 : ℝ) ^ (a x - 1)) *
      min ((1 / 8 : ℝ) ^ (b x - 1)) ((3 / 4 : ℝ) ^ (b x - 1))
  have hc_x_pos : ∀ x, 0 < c_x x := fun x ↦ by
    dsimp [c_x]
    exact mul_pos (rpow_pos_min_on_Ioo (by norm_num) (by norm_num))
      (rpow_pos_min_on_Ioo (by norm_num) (by norm_num))
  let C_val : ℝ := ∏ x : P, c_x x
  have hC_val_pos : 0 < C_val := Finset.prod_pos fun x _ ↦ hc_x_pos x
  have hF_ge : ∀ n, ∀ t ∈ S n,
      C_val * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-s) ≤ ‖F t‖ := fun n t ht ↦ by
    have hmem := hS_sub n ht
    rcases ht with ⟨u, hu, rfl⟩
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 4) := by positivity
    have hdiff_pos : 0 < Ψ u p - Ψ u q := sub_pos.mpr (hmem.2 q p hpq)
    have hup := hu p (Set.mem_univ p)
    simp only [box_l, box_r, hpq.ne, ↓reduceIte, hpI] at hup
    have hdiff_eq : Ψ u p - Ψ u q = u p := by simp [Ψ, Ψ_fun, hpI, hpq.ne]
    have hdiff_lt : Ψ u p - Ψ u q < (1 / 2 : ℝ) ^ (n + 4) := by
      rw [hdiff_eq]
      exact hup.2.trans (mul_lt_of_lt_one_right hpow_pos (hd_lt_one p hpI hpq.ne))
    have hdiff_ge : ((1 / 2 : ℝ) ^ (n + 4)) ^ (-s) ≤ (Ψ u p - Ψ u q) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hdiff_pos hdiff_lt.le (neg_nonpos.mpr hs)
    have hterm : ∀ x : P, c_x x ≤ (Ψ u x) ^ (a x - 1) * (1 - Ψ u x) ^ (b x - 1) := fun x ↦ by
      have hux := hu x (Set.mem_univ x)
      have hx_mem : Ψ u x ∈ Set.Ioo (1 / 4 : ℝ) (7 / 8) := by
        by_cases hxI : x ∈ I
        · have hpow_le : (1 / 2 : ℝ) ^ (n + 4) ≤ 1 / 16 := by
            calc (1 / 2 : ℝ) ^ (n + 4) = (1 / 2 : ℝ) ^ n * (1 / 16) := by ring
              _ ≤ 1 * (1 / 16) := by gcongr; exact pow_le_one₀ (by positivity) (by norm_num)
              _ = 1 / 16 := one_mul _
          have huq := hu q (Set.mem_univ q)
          simp only [box_l, box_r, ↓reduceIte] at huq
          by_cases hxq : x = q
          · have hΨq : Ψ u x = u q := by simp [Ψ, Ψ_fun, hxq]
            rw [hΨq]; exact ⟨by linarith [huq.1], by linarith [huq.2]⟩
          · simp only [box_l, box_r, hxq, ↓reduceIte, hxI] at hux
            have : Ψ u x = u x + u q := by simp [Ψ, Ψ_fun, hxI, hxq]
            rw [this]
            have h1 : 0 < u x := (mul_pos hpow_pos (hc_pos x hxI hxq)).trans hux.1
            have h2 : u x < 1 / 16 :=
              hux.2.trans ((mul_lt_of_lt_one_right hpow_pos (hd_lt_one x hxI hxq)).trans_le hpow_le)
            exact ⟨by linarith [huq.1], by linarith [huq.2]⟩
        · have hxq : x ≠ q := fun h ↦ hxI (h ▸ hqI)
          simp only [box_l, box_r, hxq, ↓reduceIte, hxI] at hux
          have : Ψ u x = u x := by simp [Ψ, Ψ_fun, hxI]
          rw [this]
          split_ifs at hux
          · exact ⟨by linarith [hux.1, hγ_pos x], by linarith [hux.2, hδ_lt_one x]⟩
          · exact ⟨by linarith [hux.1, hγ_pos x], by linarith [hux.2, hδ_lt_one x]⟩
      have hsub_mem : 1 - Ψ u x ∈ Set.Ioo (1 / 8 : ℝ) (3 / 4) :=
        ⟨by linarith [hx_mem.2], by linarith [hx_mem.1]⟩
      exact mul_le_mul
        (rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hx_mem)
        (rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hsub_mem)
        (rpow_pos_min_on_Ioo (by norm_num) (by norm_num)).le
        (Real.rpow_nonneg (by linarith [hx_mem.1]) _)
    have hprod_ge : C_val ≤ ∏ x : P, (Ψ u x) ^ (a x - 1) * (1 - Ψ u x) ^ (b x - 1) :=
      Finset.prod_le_prod₀ (fun x _ ↦ (hc_x_pos x).le) fun x _ ↦ hterm x
    have hrhs_nonneg : 0 ≤ F (Ψ u) :=
      mul_nonneg (Real.rpow_nonneg hdiff_pos.le _)
        (Finset.prod_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (hmem.1 x).1.le _)
            (Real.rpow_nonneg (sub_pos.mpr (hmem.1 x).2).le _))
    rw [Real.norm_of_nonneg hrhs_nonneg]
    dsimp [F]
    rw [mul_comm C_val]
    exact mul_le_mul hdiff_ge hprod_ge hC_val_pos.le (Real.rpow_nonneg hdiff_pos.le _)
  let w_x : P → ℝ := fun x ↦
    if x = q then 1 / 16
    else if x ∈ I then 1 / (8 * N)
    else 1 / (64 * N)
  have hw_pos : ∀ x, 0 < w_x x := fun x ↦ by dsimp [w_x]; split_ifs <;> positivity
  let C_vol : ℝ := ∏ x : P, w_x x
  have hC_vol_pos : 0 < C_vol := Finset.prod_pos fun x _ ↦ hw_pos x
  have hvol : ∀ n, volume (S n) =
      ENNReal.ofReal (C_vol * ((1 / 2 : ℝ) ^ (n + 4)) ^ (I.card - 1)) := by
    intro n
    dsimp [S]
    rw [Ψ.image_eq_preimage_symm, hΨ_mp.symm.measure_preimage (hBox_meas n).nullMeasurableSet]
    dsimp [Box]
    rw [volume_pi, Measure.pi_pi]
    have hfac : ∀ x : P, volume (Set.Ioo (box_l n x) (box_r n x)) =
        ENNReal.ofReal (w_x x * (if x ∈ I ∧ x ≠ q then (1 / 2 : ℝ) ^ (n + 4) else 1)) := by
      intro x
      rw [Real.volume_Ioo]
      congr 1
      dsimp [box_l, box_r, w_x]
      by_cases hxq : x = q
      · subst hxq; simp; ring
      · by_cases hxI : x ∈ I
        · simp only [hxq, ↓reduceIte, hxI, ne_eq, not_false_eq_true, and_self]
          dsimp [c, d, δ]; ring
        · simp only [hxq, ↓reduceIte, hxI, false_and, mul_one]
          split_ifs <;> · dsimp [δ]; ring
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg fun x _ ↦ by positivity]
    congr 1
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter (p := fun x ↦ x ∈ I ∧ x ≠ q) (f := fun _ ↦ (1 / 2 : ℝ) ^ (n + 4))]
    have hfilt : Finset.univ.filter (fun x ↦ x ∈ I ∧ x ≠ q) = I.erase q := by
      ext x; simp [Finset.mem_erase, and_comm]
    rw [hfilt, Finset.prod_const, Finset.card_erase_of_mem hqI]
  have hlint_ge : ∀ n : ℕ,
      ENNReal.ofReal (C_val * C_vol) ≤ ∫⁻ t in S n, ‖F t‖₊ := fun n ↦ by
    let M_n : ℝ := C_val * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-s)
    have hM_nonneg : 0 ≤ M_n := by positivity
    have h1 : ∀ᵐ t ∂(volume.restrict (S n)), ENNReal.ofReal M_n ≤ (‖F t‖₊ : ENNReal) := by
      filter_upwards [ae_restrict_mem (hS_meas n)] with t ht
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (hF_ge n t ht)
    have h2 : ENNReal.ofReal M_n * volume (S n) ≤ ∫⁻ t in S n, (‖F t‖₊ : ENNReal) := by
      calc ENNReal.ofReal M_n * volume (S n)
          = ∫⁻ _ in S n, ENNReal.ofReal M_n := (setLIntegral_const (S n) _).symm
        _ ≤ ∫⁻ t in S n, (‖F t‖₊ : ENNReal) := lintegral_mono_ae h1
    refine le_trans ?_ h2
    rw [hvol n, ← ENNReal.ofReal_mul hM_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 4) := by positivity
    have hpow_le1 : (1 / 2 : ℝ) ^ (n + 4) ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr ⟨q, hqI⟩
    have hexp_nonpos : ((I.card : ℝ) - 1) - s ≤ 0 := by
      have : ((I.card - 1 : ℕ) : ℝ) = (I.card : ℝ) - 1 := by
        rw [Nat.cast_sub hI_pos, Nat.cast_one]
      linarith
    have hrpow_ge1 : 1 ≤ ((1 / 2 : ℝ) ^ (n + 4)) ^ (((I.card : ℝ) - 1) - s) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpow_pos hpow_le1 hexp_nonpos
    have hprod_eq : M_n * (C_vol * ((1 / 2 : ℝ) ^ (n + 4)) ^ (I.card - 1)) =
        C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 4)) ^ (((I.card : ℝ) - 1) - s) := by
      dsimp [M_n]
      have hcard : ((1 / 2 : ℝ) ^ (n + 4)) ^ (I.card - 1) =
          ((1 / 2 : ℝ) ^ (n + 4)) ^ ((I.card - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      rw [hcard, Nat.cast_sub hI_pos, Nat.cast_one]
      calc C_val * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-s) *
            (C_vol * ((1 / 2 : ℝ) ^ (n + 4)) ^ ((I.card : ℝ) - 1))
          = C_val * C_vol * (((1 / 2 : ℝ) ^ (n + 4)) ^ (-s) *
              ((1 / 2 : ℝ) ^ (n + 4)) ^ ((I.card : ℝ) - 1)) := by ring
        _ = C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 4)) ^ (((I.card : ℝ) - 1) - s) := by
            rw [← Real.rpow_add hpow_pos, neg_add_eq_sub]
    rw [hprod_eq]
    exact le_mul_of_one_le_right (mul_nonneg hC_val_pos.le hC_vol_pos.le) hrpow_ge1
  have hsum_top : (⊤ : ENNReal) ≤ ∫⁻ t in MultipleZeta.orderPolytope P, (‖F t‖₊ : ENNReal) := by
    have hunion : (⋃ n : ℕ, S n) ⊆ MultipleZeta.orderPolytope P := Set.iUnion_subset hS_sub
    calc (⊤ : ENNReal)
        = ∑' _ : ℕ, ENNReal.ofReal (C_val * C_vol) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos hC_val_pos hC_vol_pos)).ne').symm
      _ ≤ ∑' n : ℕ, ∫⁻ t in S n, (‖F t‖₊ : ENNReal) :=
          tsum_le_tsum hlint_ge
      _ = ∫⁻ t in (⋃ n : ℕ, S n), (‖F t‖₊ : ENNReal) :=
          (lintegral_iUnion hS_meas hS_disj _).symm
      _ ≤ ∫⁻ t in MultipleZeta.orderPolytope P, (‖F t‖₊ : ENNReal) :=
          lintegral_mono_set hunion
  exact absurd (lt_of_le_of_lt hsum_top hint.2) (lt_irrefl ⊤)

end Necessity

section Sufficiency

private def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {u | (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono u}

private lemma measurableSet_simplex (m : ℕ) : MeasurableSet (simplex m) := by
  have heq : simplex m = (⋂ i : Fin m, {u : Fin m → ℝ | u i ∈ Set.Ioo (0 : ℝ) 1}) ∩
      ⋂ i : Fin m, ⋂ j : Fin m, {u : Fin m → ℝ | i < j → u i < u j} := by
    ext u
    simp only [simplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, StrictMono]
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i))
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  by_cases hij : i < j
  · simp only [hij, forall_const]
    exact (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  · simp only [hij, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

private lemma abel_prod_le_one {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i < 1) (hmono : StrictMono u)
    {w : Fin (m + 1) → ℝ}
    (hw : ∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), w i) :
    ∏ i : Fin (m + 1), (u i) ^ (w i) ≤ 1 := by
  have hstep : ∀ k : ℕ, ∀ hk : k < m + 1,
      ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), (u i) ^ (w i) ≤
        (u ⟨k, hk⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ 0) = {⟨0, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.prod_singleton, Finset.sum_singleton]
    | succ k ih =>
      intro hk1
      have hk : k < m + 1 := Nat.lt_of_succ_lt hk1
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k + 1) =
          insert ⟨k + 1, hk1⟩ (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : ⟨k + 1, hk1⟩ ∉ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k) := by
        simp
      rw [hfilt, Finset.prod_insert hnot, Finset.sum_insert hnot]
      have ihk := ih hk
      have hpow_nonneg : 0 ≤ (u ⟨k + 1, hk1⟩) ^ (w ⟨k + 1, hk1⟩) :=
        Real.rpow_nonneg (hu _).1.le _
      have hr_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i := by
        have hEq : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k) =
            Finset.univ.filter (· ≤ ⟨k, hk⟩) := by
          ext i; simp [Fin.le_def]
        rw [hEq]
        exact hw ⟨k, hk⟩
      have hle_u : (u ⟨k, hk⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) ≤
          (u ⟨k + 1, hk1⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) :=
        Real.rpow_le_rpow (hu _).1.le (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le hr_nonneg
      calc (u ⟨k + 1, hk1⟩) ^ (w ⟨k + 1, hk1⟩) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), (u i) ^ (w i)
          ≤ (u ⟨k + 1, hk1⟩) ^ (w ⟨k + 1, hk1⟩) *
              (u ⟨k, hk⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) :=
            mul_le_mul_of_nonneg_left ihk hpow_nonneg
        _ ≤ (u ⟨k + 1, hk1⟩) ^ (w ⟨k + 1, hk1⟩) *
              (u ⟨k + 1, hk1⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) :=
            mul_le_mul_of_nonneg_left hle_u hpow_nonneg
        _ = (u ⟨k + 1, hk1⟩) ^
              (w ⟨k + 1, hk1⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) :=
            (Real.rpow_add (hu _).1 _ _).symm
  have hall : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ m) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hlast := hstep m (Nat.lt_succ_self m)
  rw [hall] at hlast
  refine hlast.trans ?_
  have hlast_r : 0 ≤ ∑ i : Fin (m + 1), w i := by
    have hEq : (Finset.univ : Finset (Fin (m + 1))) = Finset.univ.filter (· ≤ ⟨m, Nat.lt_succ_self m⟩) := by
      ext i; simp [Fin.le_def]; omega
    rw [hEq]
    exact hw ⟨m, Nat.lt_succ_self m⟩
  exact Real.rpow_le_one (hu _).1.le (hu _).2.le hlast_r

private lemma integrableOn_univ_pi_Ioo {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun u : ι → ℝ ↦ ∏ i : ι, (u i) ^ (d - 1))
      (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1) := by
  let g : ι → ℝ → ℝ := fun _ r ↦ r ^ (d - 1)
  have hg : ∀ i : ι, Integrable (g i) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun _ ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith) (a := 0) (b := 1))
  change IntegrableOn (fun u : ι → ℝ ↦ ∏ i : ι, g i (u i))
    (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1)
  unfold IntegrableOn
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod hg

private lemma integrableOn_simplex {m : ℕ} {c : Fin m → ℝ}
    (hc : ∀ j : Fin m, 0 < ∑ i ∈ Finset.univ.filter (· ≤ j), c i) :
    IntegrableOn (fun u : Fin m → ℝ ↦ ∏ i : Fin m, (u i) ^ (c i - 1)) (simplex m) := by
  cases m with
  | zero =>
    have : IsFiniteMeasure (volume.restrict (simplex 0)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          (by rw [volume_pi, Measure.pi_univ]; norm_num)⟩
    exact Integrable.of_finite
  | succ m =>
    let S : Fin (m + 1) → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (· ≤ j), c i
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty S
    have hδ : 0 < δ := by
      dsimp [δ]
      rw [Finset.lt_inf'_iff]
      exact fun j _ ↦ hc j
    let d : ℝ := δ / ((m + 1 : ℕ) : ℝ)
    have hd_pos : 0 < d := by positivity
    have hw : ∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), (c i - d) := fun j ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (· ≤ j)).card : ℝ) ≤ (m + 1 : ℕ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hmul : ((Finset.univ.filter (· ≤ j)).card : ℝ) * d ≤ ((m + 1 : ℕ) : ℝ) * d :=
        mul_le_mul_of_nonneg_right hcard hd_pos.le
      have hmd : ((m + 1 : ℕ) : ℝ) * d = δ := by
        dsimp [d]; field_simp
      have hδS : δ ≤ S j := Finset.inf'_le _ (Finset.mem_univ j)
      linarith
    have hcube : IntegrableOn (fun u : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (u i) ^ (d - 1))
        (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioo (0 : ℝ) 1) :=
      integrableOn_univ_pi_Ioo hd_pos
    have hdom : IntegrableOn (fun u : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (u i) ^ (d - 1))
        (simplex (m + 1)) :=
      hcube.mono_set fun u hu i _ ↦ hu.1 i
    have hmeas : AEStronglyMeasurable
        (fun u : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (u i) ^ (c i - 1))
        (volume.restrict (simplex (m + 1))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_simplex (m + 1))
      exact continuousOn_finsetProd Finset.univ fun i _ ↦
        (continuousOn_id.rpow_const fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne').comp
          (continuous_apply i).continuousOn fun u hu ↦ hu.1 i
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplex (m + 1))] with u hu
    have hu_pos : ∀ i, 0 < u i := fun i ↦ (hu.1 i).1
    have hprod_nonneg : 0 ≤ ∏ i : Fin (m + 1), (u i) ^ (c i - 1) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu_pos i).le _
    rw [Real.norm_of_nonneg hprod_nonneg]
    have hsplit : ∏ i : Fin (m + 1), (u i) ^ (c i - 1) =
        (∏ i : Fin (m + 1), (u i) ^ (d - 1)) * ∏ i : Fin (m + 1), (u i) ^ (c i - d) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_add (hu_pos i)]
      congr 1; ring
    rw [hsplit]
    exact mul_le_of_le_one_right
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu_pos i).le _)
      (abel_prod_le_one hu.1 hu.2 hw)

private def gapSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {Δ | (∀ i, 0 < Δ i) ∧ ∑ i : Fin n, Δ i < 1}

private lemma measurableSet_gapSimplex (n : ℕ) : MeasurableSet (gapSimplex n) := by
  have heq : gapSimplex n = (⋂ i : Fin n, {Δ : Fin n → ℝ | 0 < Δ i}) ∩
      {Δ : Fin n → ℝ | ∑ i : Fin n, Δ i < 1} := by
    ext Δ; simp [gapSimplex]
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun i ↦ (isOpen_lt continuous_const (continuous_apply i)).measurableSet)
    (measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)

private noncomputable def toU (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun Δ i := ∑ j ∈ Finset.univ.filter (· ≤ i), Δ j
  invFun u i := if h : i.1 = 0 then u i else u i - u ⟨i.1 - 1, by omega⟩
  left_inv Δ := by
    ext i
    dsimp
    split_ifs with h
    · have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
        omega
      rw [hfilt, Finset.sum_singleton]
    · have hfilt : Finset.univ.filter (· ≤ i) =
          insert i (Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n))) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.le_def]
        omega
      have hnot : i ∉ Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n)) := by
        simp [Fin.le_def]; omega
      rw [hfilt, Finset.sum_insert hnot, add_sub_cancel_right]
  right_inv u := by
    ext i
    dsimp
    have hsum : ∀ k : ℕ, ∀ hk : k < n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k),
          (if h : j.1 = 0 then u j else u j - u ⟨j.1 - 1, by omega⟩) = u ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton]
        simp only [↓reduceDIte]
      | succ k ih =>
        intro hk1
        have hk : k < n := Nat.lt_of_succ_lt hk1
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k + 1) =
            insert ⟨k + 1, hk1⟩ (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)) := by
          ext j; simp [Fin.ext_iff]; omega
        have hnot : ⟨k + 1, hk1⟩ ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k) := by
          simp
        rw [hfilt, Finset.sum_insert hnot, ih hk]
        simp
    have hEq : Finset.univ.filter (· ≤ i) = Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) := by
      ext j; simp only [Fin.le_def]
    rw [hEq]
    exact hsum i.1 i.2
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp; exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp
    by_cases h : i.1 = 0
    · simp only [h, ↓reduceDIte]; exact measurable_pi_apply i
    · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply i).sub (measurable_pi_apply _)

private lemma toU_measurePreserving (n : ℕ) : MeasurePreserving (toU n) volume volume := by
  induction n with
  | zero =>
    refine ⟨(toU 0).measurable, ?_⟩
    ext s _
    rw [Measure.map_apply (toU 0).measurable (MeasurableSet.of_discrete)]
    congr 1; ext f; simp only [Set.mem_preimage]; rw [Subsingleton.elim (toU 0 f) f]
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨(toU 1).measurable, ?_⟩
      have h_id : (toU 1 : (Fin 1 → ℝ) → (Fin 1 → ℝ)) = id := by
        ext Δ i
        dsimp [toU]
        have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ ↦ Subsingleton.elim j i, fun h ↦ h ▸ le_rfl⟩
        rw [hfilt, Finset.sum_singleton]
      rw [h_id, Measure.map_id]
    | succ n' =>
      let e_succ : (Fin (n' + 2) → ℝ) ≃ᵐ ℝ × (Fin (n' + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (n' + 1)))
      have he_succ : MeasurePreserving e_succ volume volume :=
        volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (n' + 1))
      let shear : ℝ × (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin (n' + 1) → ℝ) :=
        { toFun := fun p ↦ ⟨(toU (n' + 1) p.2) ⟨n', Nat.lt_succ_self n'⟩ + p.1, toU (n' + 1) p.2⟩
          invFun := fun p ↦ ⟨p.1 - p.2 ⟨n', Nat.lt_succ_self n'⟩, (toU (n' + 1)).symm p.2⟩
          left_inv := fun ⟨d, Δ'⟩ ↦ by ext <;> simp
          right_inv := fun ⟨y, u'⟩ ↦ by ext <;> simp
          measurable_toFun := Measurable.prodMk
            (((measurable_pi_apply _).comp ((toU (n' + 1)).measurable.comp measurable_snd)).add measurable_fst)
            ((toU (n' + 1)).measurable.comp measurable_snd)
          measurable_invFun := Measurable.prodMk
            (measurable_fst.sub ((measurable_pi_apply _).comp measurable_snd))
            ((toU (n' + 1)).symm.measurable.comp measurable_snd) }
      have hshear_mp : MeasurePreserving shear volume volume := by
        let step1 : ℝ × (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin (n' + 1) → ℝ) :=
          MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (toU (n' + 1))
        have hstep1 : MeasurePreserving step1 volume volume :=
          (MeasurePreserving.id volume).prod ih
        let step2 : ℝ × (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin (n' + 1) → ℝ) :=
          { toFun := fun p ↦ ⟨p.2 ⟨n', Nat.lt_succ_self n'⟩ + p.1, p.2⟩
            invFun := fun p ↦ ⟨p.1 - p.2 ⟨n', Nat.lt_succ_self n'⟩, p.2⟩
            left_inv := fun ⟨d, u'⟩ ↦ by simp
            right_inv := fun ⟨y, u'⟩ ↦ by simp
            measurable_toFun := Measurable.prodMk
              (((measurable_pi_apply _).comp measurable_snd).add measurable_fst) measurable_snd
            measurable_invFun := Measurable.prodMk
              (measurable_fst.sub ((measurable_pi_apply _).comp measurable_snd)) measurable_snd }
        have hstep2 : MeasurePreserving step2 volume volume := by
          rw [Measure.volume_eq_prod]
          refine ⟨step2.measurable, ?_⟩
          refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
          rw [Measure.map_apply step2.measurable (hs.prod ht),
            Measure.prod_apply_symm (step2.measurable (hs.prod ht))]
          have hsec : ∀ u' : Fin (n' + 1) → ℝ,
              volume ((fun d : ℝ ↦ (d, u')) ⁻¹' (step2 ⁻¹' (s ×ˢ t))) =
                t.indicator (fun _ ↦ volume s) u' := fun u' ↦ by
            by_cases hu' : u' ∈ t
            · simp only [Set.indicator_of_mem hu']
              have hpre : (fun d : ℝ ↦ (d, u')) ⁻¹' (step2 ⁻¹' (s ×ˢ t)) =
                  (fun d : ℝ ↦ u' ⟨n', Nat.lt_succ_self n'⟩ + d) ⁻¹' s := by
                ext d; simp [step2, hu']
              rw [hpre, (measurePreserving_add_left volume _).measure_preimage hs.nullMeasurableSet]
            · simp only [Set.indicator_of_notMem hu']
              have hpre : (fun d : ℝ ↦ (d, u')) ⁻¹' (step2 ⁻¹' (s ×ˢ t)) = ∅ := by
                ext d; simp [step2, hu']
              rw [hpre, measure_empty]
          simp_rw [hsec, lintegral_indicator ht, setLIntegral_const]
        have hshear_eq : (shear : ℝ × (Fin (n' + 1) → ℝ) → ℝ × (Fin (n' + 1) → ℝ)) = step2 ∘ step1 := by
          ext ⟨d, Δ'⟩ <;> rfl
        rw [hshear_eq]
        exact hstep2.comp hstep1
      have htoU_eq : (toU (n' + 2) : (Fin (n' + 2) → ℝ) → (Fin (n' + 2) → ℝ)) =
          e_succ.symm ∘ shear ∘ e_succ := by
        ext Δ i
        by_cases hi : i = Fin.last (n' + 1)
        · subst hi
          have heq1 : (e_succ.symm (shear (e_succ Δ))) (Fin.last (n' + 1)) =
              (shear (e_succ Δ)).1 := by
            simp [e_succ]
          have hshear1 : (shear (e_succ Δ)).1 =
              ∑ j ∈ Finset.univ.filter (· ≤ (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1))), (e_succ Δ).2 j +
                (e_succ Δ).1 := rfl
          change ∑ j ∈ Finset.univ.filter (· ≤ Fin.last (n' + 1)), Δ j =
            e_succ.symm (shear (e_succ Δ)) (Fin.last (n' + 1))
          rw [heq1, hshear1]
          have hfilt : Finset.univ.filter (· ≤ Fin.last (n' + 1)) = Finset.univ := by
            ext j; simp [Fin.le_last]
          rw [hfilt]
          have hsum_init : ∑ j ∈ Finset.univ.filter (· ≤ (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1))),
              (e_succ Δ).2 j = ∑ j : Fin (n' + 1), Δ (Fin.castSucc j) := by
            have hfilt' : Finset.univ.filter (· ≤ (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1))) = Finset.univ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
              exact iff_true_intro (Nat.le_of_lt_succ j.2)
            rw [hfilt']
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change Δ ((Fin.last (n' + 1)).succAbove j) = Δ j.castSucc
            rw [Fin.succAbove_last]
          rw [hsum_init, Fin.sum_univ_castSucc]
          simp [e_succ, add_comm]
        · obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          have heq2 : (e_succ.symm (shear (e_succ Δ))) i₀.castSucc =
              (shear (e_succ Δ)).2 i₀ := by
            simp [e_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hshear2 : (shear (e_succ Δ)).2 i₀ =
              ∑ j ∈ Finset.univ.filter (· ≤ i₀), (e_succ Δ).2 j := rfl
          change ∑ j ∈ Finset.univ.filter (· ≤ i₀.castSucc), Δ j =
            e_succ.symm (shear (e_succ Δ)) i₀.castSucc
          rw [heq2, hshear2]
          symm
          refine Finset.sum_bij (fun (j : Fin (n' + 1)) _ ↦ j.castSucc) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_le_castSucc_iff] at hj ⊢
            exact hj
          · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj_ne : j ≠ Fin.last (n' + 1) := by
              intro h; subst h; exact absurd hj (not_le.mpr i₀.castSucc_lt_last)
            obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hj_ne
            exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_le_castSucc_iff.mp hj⟩, rfl⟩
          · intro j _; change Δ ((Fin.last (n' + 1)).succAbove j) = Δ j.castSucc; rw [Fin.succAbove_last]
      have htoU_eq' : (toU (n' + 2) : (Fin (n' + 2) → ℝ) → (Fin (n' + 2) → ℝ)) =
          (e_succ.trans (shear.trans e_succ.symm)) := htoU_eq
      rw [htoU_eq']
      exact he_succ.symm.comp (hshear_mp.comp he_succ)

private lemma toU_mem_simplex_iff {n : ℕ} {Δ : Fin n → ℝ} :
    toU n Δ ∈ simplex n ↔ Δ ∈ gapSimplex n := by
  constructor
  · intro ⟨hIoo, hmono⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i.1 = 0
      · have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
          ext j; simp [Fin.ext_iff]; omega
        have h0 := (hIoo i).1
        dsimp [toU] at h0
        rw [hfilt, Finset.sum_singleton] at h0
        exact h0
      · have hlt : (⟨i.1 - 1, by omega⟩ : Fin n) < i := Fin.mk_lt_mk.mpr (by omega)
        have hdiff := hmono hlt
        dsimp [toU] at hdiff
        have hfilt : Finset.univ.filter (· ≤ i) =
            insert i (Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n))) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.le_def]; omega
        have hnot : i ∉ Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
        rw [hfilt, Finset.sum_insert hnot] at hdiff
        linarith
    · cases n with
      | zero => simp
      | succ n =>
        have hlt := (hIoo (Fin.last n)).2
        dsimp [toU] at hlt
        have hfilt : Finset.univ.filter (· ≤ Fin.last n) = Finset.univ := by
          ext j; simp [Fin.le_last]
        rw [hfilt] at hlt
        exact hlt
  · intro ⟨hpos, hsum⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · dsimp [toU]
      exact Finset.sum_pos (fun k _ ↦ hpos k) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    · calc ∑ k ∈ Finset.univ.filter (· ≤ i), Δ k
          ≤ ∑ k : Fin n, Δ k := Finset.sum_le_univ_sum_of_nonneg fun k ↦ (hpos k).le
        _ < 1 := hsum
    · have hss : Finset.univ.filter (· ≤ i) ⊂ Finset.univ.filter (· ≤ j) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun k hk ↦ ?_, fun h ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk ⊢
          exact hk.trans hij.le
        · have hj : j ∈ Finset.univ.filter (· ≤ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          rw [← h] at hj
          exact absurd (Finset.mem_filter.mp hj).2 (not_le.mpr hij)
      exact Finset.sum_lt_sum_of_subset hss.subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
        (by simp [not_le.mpr hij]) (hpos j) (fun k _ _ ↦ (hpos k).le)

private noncomputable def Δ_full {n : ℕ} (Δ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  if h : k.1 < n then Δ ⟨k.1, h⟩ else 1 - ∑ i : Fin n, Δ i

private lemma Δ_full_pos {n : ℕ} {Δ : Fin n → ℝ} (hΔ : Δ ∈ gapSimplex n) (k : Fin (n + 1)) :
    0 < Δ_full Δ k := by
  dsimp [Δ_full]
  split_ifs with h
  · exact hΔ.1 ⟨k.1, h⟩
  · exact sub_pos.mpr hΔ.2

private lemma Δ_full_sum {n : ℕ} (Δ : Fin n → ℝ) :
    ∑ k : Fin (n + 1), Δ_full Δ k = 1 := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ k : Fin n, Δ_full Δ k.castSucc = ∑ k : Fin n, Δ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [Δ_full]
    simp [k.2]
  have h2 : Δ_full Δ (Fin.last n) = 1 - ∑ i : Fin n, Δ i := by
    dsimp [Δ_full]
    simp
  rw [h1, h2, add_sub_cancel]

private lemma toU_eq_sum_Δ_full {n : ℕ} (Δ : Fin n → ℝ) (i : Fin n) :
    toU n Δ i = ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i.1), Δ_full Δ k := by
  dsimp [toU]
  refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_lt : k.1 < n := lt_of_le_of_lt hk i.2
    refine ⟨⟨k.1, hk_lt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    exact hk
  · intro j _
    dsimp [Δ_full]
    simp [j.2]

private lemma one_sub_toU_eq_sum_Δ_full {n : ℕ} (Δ : Fin n → ℝ) (i : Fin n) :
    1 - toU n Δ i = ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ i.1 < k.1), Δ_full Δ k := by
  rw [toU_eq_sum_Δ_full, ← Δ_full_sum Δ]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
    (fun k : Fin (n + 1) ↦ k.1 ≤ i.1) (Δ_full Δ)
  have hnot : Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k.1 ≤ i.1) =
      Finset.univ.filter (fun k : Fin (n + 1) ↦ i.1 < k.1) := by
    ext k; simp [not_le]
  rw [hnot] at hpart
  linarith

private lemma toU_sub_toU_eq_sum_Δ_full {n : ℕ} (Δ : Fin n → ℝ) {i_q i_p : Fin n} (hqp : i_q < i_p) :
    toU n Δ i_p - toU n Δ i_q =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ i_q.1 < k.1 ∧ k.1 ≤ i_p.1), Δ_full Δ k := by
  rw [toU_eq_sum_Δ_full, toU_eq_sum_Δ_full]
  have hsplit : Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i_p.1) =
      Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i_q.1) ∪
      Finset.univ.filter (fun k : Fin (n + 1) ↦ i_q.1 < k.1 ∧ k.1 ≤ i_p.1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have : i_q.1 < i_p.1 := hqp
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i_q.1))
      (Finset.univ.filter (fun k : Fin (n + 1) ↦ i_q.1 < k.1 ∧ k.1 ≤ i_p.1)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]

private def chamber (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) : Set (Fin n → ℝ) :=
  {Δ ∈ gapSimplex n | ∀ k₁ k₂ : Fin (n + 1), k₁ < k₂ → Δ_full Δ (π k₁) < Δ_full Δ (π k₂)}

private lemma measurableSet_chamber (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    MeasurableSet (chamber n π) := by
  have heq : chamber n π = gapSimplex n ∩
      ⋂ k₁ : Fin (n + 1), ⋂ k₂ : Fin (n + 1),
        {Δ : Fin n → ℝ | k₁ < k₂ → Δ_full Δ (π k₁) < Δ_full Δ (π k₂)} := by
    ext Δ; simp [chamber]
  rw [heq]
  refine MeasurableSet.inter (measurableSet_gapSimplex n)
    (MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦ ?_)
  by_cases h : k₁ < k₂
  · simp only [h, forall_const]
    have hm : ∀ k : Fin (n + 1), Measurable (fun Δ : Fin n → ℝ ↦ Δ_full Δ k) := fun k ↦ by
      dsimp [Δ_full]; by_cases h : k.1 < n
      · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [h, ↓reduceDIte]
        exact measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    exact measurableSet_lt (hm (π k₁)) (hm (π k₂))
  · simp only [h, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

private noncomputable def shear_m_aux (n : ℕ) (m₀ : Fin n) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun Δ i := if i = m₀ then 1 - ∑ j : Fin n, Δ j else Δ i
  invFun Δ i := if i = m₀ then 1 - ∑ j : Fin n, Δ j else Δ i
  left_inv Δ := by
    ext i
    dsimp
    by_cases hi : i = m₀
    · subst hi
      simp only [↓reduceIte]
      have hsum : ∑ j : Fin n, (if j = i then 1 - ∑ k : Fin n, Δ k else Δ j) =
          (1 - ∑ k : Fin n, Δ k) + ∑ j ∈ Finset.univ.erase i, Δ j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [hsum]
      have hsum2 : ∑ k : Fin n, Δ k = Δ i + ∑ j ∈ Finset.univ.erase i, Δ j :=
        (Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ i)).symm
      linarith
    · simp [hi]
  right_inv Δ := by
    ext i
    dsimp
    by_cases hi : i = m₀
    · subst hi
      simp only [↓reduceIte]
      have hsum : ∑ j : Fin n, (if j = i then 1 - ∑ k : Fin n, Δ k else Δ j) =
          (1 - ∑ k : Fin n, Δ k) + ∑ j ∈ Finset.univ.erase i, Δ j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [hsum]
      have hsum2 : ∑ k : Fin n, Δ k = Δ i + ∑ j ∈ Finset.univ.erase i, Δ j :=
        (Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ i)).symm
      linarith
    · simp [hi]
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp
    by_cases hi : i = m₀
    · simp only [hi, ↓reduceIte]
      exact measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    · simp only [hi, ↓reduceIte]
      exact measurable_pi_apply i
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp
    by_cases hi : i = m₀
    · simp only [hi, ↓reduceIte]
      exact measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    · simp only [hi, ↓reduceIte]
      exact measurable_pi_apply i

private noncomputable def shear_m (n : ℕ) (m : Fin (n + 1)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  if hm : m.1 < n then shear_m_aux n ⟨m.1, hm⟩ else MeasurableEquiv.refl (Fin n → ℝ)

private lemma shear_m_measurePreserving (n : ℕ) (m : Fin (n + 1)) :
    MeasurePreserving (shear_m n m) volume volume := by
  cases n with
  | zero =>
    simp only [shear_m, Nat.not_lt_zero, ↓reduceDIte]
    exact MeasurePreserving.id volume
  | succ n' =>
    dsimp [shear_m]
    split_ifs with hm
    · let m₀ : Fin (n' + 1) := ⟨m.1, hm⟩
      let e_succ : (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin n' → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) m₀
      have he_succ : MeasurePreserving e_succ volume volume :=
        volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) m₀
      let flip : ℝ × (Fin n' → ℝ) ≃ᵐ ℝ × (Fin n' → ℝ) :=
        { toFun := fun p ↦ ⟨(1 - ∑ j : Fin n', p.2 j) - p.1, p.2⟩
          invFun := fun p ↦ ⟨(1 - ∑ j : Fin n', p.2 j) - p.1, p.2⟩
          left_inv := fun ⟨y, v⟩ ↦ by ext <;> [dsimp; rfl]; ring
          right_inv := fun ⟨y, v⟩ ↦ by ext <;> [dsimp; rfl]; ring
          measurable_toFun := Measurable.prodMk
            ((measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_pi_apply j).comp measurable_snd)).sub measurable_fst)
            measurable_snd
          measurable_invFun := Measurable.prodMk
            ((measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_pi_apply j).comp measurable_snd)).sub measurable_fst)
            measurable_snd }
      have hflip : MeasurePreserving flip volume volume := by
        rw [Measure.volume_eq_prod]
        refine ⟨flip.measurable, ?_⟩
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        rw [Measure.map_apply flip.measurable (hs.prod ht),
          Measure.prod_apply_symm (flip.measurable (hs.prod ht))]
        have hsec : ∀ v : Fin n' → ℝ,
            volume ((fun y : ℝ ↦ (y, v)) ⁻¹' (flip ⁻¹' (s ×ˢ t))) =
              t.indicator (fun _ ↦ volume s) v := fun v ↦ by
          by_cases hv : v ∈ t
          · simp only [Set.indicator_of_mem hv]
            have hpre : (fun y : ℝ ↦ (y, v)) ⁻¹' (flip ⁻¹' (s ×ˢ t)) =
                (fun y : ℝ ↦ (1 - ∑ j : Fin n', v j) - y) ⁻¹' s := by
              ext y; dsimp [flip]; simp [hv]
            rw [hpre, (volume.measurePreserving_sub_left (1 - ∑ j : Fin n', v j)).measure_preimage
              hs.nullMeasurableSet]
          · simp only [Set.indicator_of_notMem hv]
            have hpre : (fun y : ℝ ↦ (y, v)) ⁻¹' (flip ⁻¹' (s ×ˢ t)) = ∅ := by
              ext y; simp [flip, hv]
            rw [hpre, measure_empty]
        simp_rw [hsec, lintegral_indicator ht, setLIntegral_const]
      have h_eq : (shear_m_aux (n' + 1) m₀ : (Fin (n' + 1) → ℝ) → (Fin (n' + 1) → ℝ)) =
          (e_succ.trans (flip.trans e_succ.symm)) := by
        ext Δ i
        by_cases hi : i = m₀
        · subst hi
          have h1 : (e_succ.symm (flip (e_succ Δ))) m₀ = (flip (e_succ Δ)).1 := by simp [e_succ]
          have h2 : (flip (e_succ Δ)).1 = (1 - ∑ j : Fin n', (e_succ Δ).2 j) - (e_succ Δ).1 := rfl
          have h3 : shear_m_aux (n' + 1) m₀ Δ m₀ = 1 - ∑ j : Fin (n' + 1), Δ j := by
            simp [shear_m_aux]
          change shear_m_aux (n' + 1) m₀ Δ m₀ = e_succ.symm (flip (e_succ Δ)) m₀
          rw [h3, h1, h2]
          have hsum : ∑ j : Fin (n' + 1), Δ j = Δ m₀ + ∑ j : Fin n', Δ (m₀.succAbove j) := by
            rw [← Fin.sum_univ_succAbove _ m₀]
          have h4 : (e_succ Δ).1 = Δ m₀ := rfl
          have h5 : ∀ j : Fin n', (e_succ Δ).2 j = Δ (m₀.succAbove j) := fun j ↦ rfl
          simp_rw [h4, h5, hsum]; ring
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have h1 : shear_m_aux (n' + 1) m₀ Δ (m₀.succAbove j) = Δ (m₀.succAbove j) := by
            simp [shear_m_aux, hi]
          have h2 : (e_succ.symm (flip (e_succ Δ))) (m₀.succAbove j) = (flip (e_succ Δ)).2 j := by
            simp [e_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]
          change shear_m_aux (n' + 1) m₀ Δ (m₀.succAbove j) = e_succ.symm (flip (e_succ Δ)) (m₀.succAbove j)
          rw [h1, h2]; rfl
      rw [h_eq]
      exact he_succ.symm.comp (hflip.comp he_succ)
    · exact MeasurePreserving.id volume

private noncomputable def perm_π (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) : Fin n ≃ Fin n :=
  let m := π ⟨n, Nat.lt_succ_self n⟩
  { toFun := fun k ↦
      let j := π ⟨k.1, by omega⟩
      if h : j.1 < n then ⟨j.1, h⟩ else ⟨m.1, by
        have hk_lt : k.1 < n := k.2
        have hne : j ≠ m := π.injective.ne (by simp [Fin.ext_iff]; omega)
        have hj : j.1 = n := by have := j.2; omega
        have hm : m.1 ≠ n := fun hm' ↦ hne (Fin.ext (by omega))
        have := m.2; omega⟩
    invFun := fun i ↦
      let j : Fin (n + 1) := if m.1 = i.1 then ⟨n, Nat.lt_succ_self n⟩ else ⟨i.1, by omega⟩
      ⟨(π.symm j).1, by
        have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h
          have hj : j = m := by dsimp [m]; rw [← h, Equiv.apply_symm_apply]
          dsimp [j] at hj
          split_ifs at hj with hm
          · have hm_eq : m.1 = n := by rw [← hj]
            omega
          · exact hm (congrArg Fin.val hj).symm
        have := (π.symm j).2
        have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega⟩
    left_inv := fun k ↦ by
      ext
      dsimp
      have hlt_k : k.1 < n := k.2
      have hne : π ⟨k.1, by omega⟩ ≠ m := π.injective.ne (by simp [Fin.ext_iff]; omega)
      by_cases h1 : (π ⟨k.1, by omega⟩).1 < n
      · simp only [h1, ↓reduceDIte]
        have h2 : m.1 ≠ (π ⟨k.1, by omega⟩).1 := fun h ↦ hne (Fin.ext h.symm)
        simp only [h2, ↓reduceIte]
        have heq : (⟨(π ⟨k.1, by omega⟩).1, Nat.lt_succ_of_lt h1⟩ : Fin (n + 1)) = π ⟨k.1, by omega⟩ := Fin.ext rfl
        have hk' : (π.symm ⟨(π ⟨k.1, by omega⟩).1, Nat.lt_succ_of_lt h1⟩).1 = k.1 := by
          rw [heq, Equiv.symm_apply_apply]
        exact hk'
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
        have hk_n1 : k.1 < n + 1 := Nat.lt_succ_of_lt k.2
        have hj : π ⟨k.1, hk_n1⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
          ext; exact Nat.le_antisymm (Nat.lt_succ_iff.mp (π ⟨k.1, hk_n1⟩).2) (not_lt.mp h1)
        have hk' : (π.symm ⟨n, Nat.lt_succ_self n⟩).1 = k.1 := by
          rw [← hj, Equiv.symm_apply_apply]
        exact hk'
    right_inv := fun i ↦ by
      ext
      dsimp
      by_cases h1 : m.1 = i.1
      · simp only [h1, ↓reduceIte]
        have h2 : ¬ (π ⟨(π.symm ⟨n, Nat.lt_succ_self n⟩).1, by omega⟩).1 < n := by
          have heq : (⟨(π.symm ⟨n, Nat.lt_succ_self n⟩).1, by omega⟩ : Fin (n + 1)) =
              π.symm ⟨n, Nat.lt_succ_self n⟩ := Fin.ext rfl
          rw [heq, Equiv.apply_symm_apply]
          exact lt_irrefl n
        simp only [h2, ↓reduceDIte]
      · simp only [h1, ↓reduceIte]
        have h2 : (π ⟨(π.symm ⟨i.1, by omega⟩).1, by omega⟩).1 < n := by
          have heq : (⟨(π.symm ⟨i.1, by omega⟩).1, by omega⟩ : Fin (n + 1)) =
              π.symm ⟨i.1, by omega⟩ := Fin.ext rfl
          rw [heq, Equiv.apply_symm_apply]
          exact i.2
        simp only [h2, ↓reduceDIte]
        have heq : (⟨(π.symm ⟨i.1, by omega⟩).1, by omega⟩ : Fin (n + 1)) =
            π.symm ⟨i.1, by omega⟩ := Fin.ext rfl
        have h_app : (π (π.symm ⟨i.1, by omega⟩)).1 = i.1 := by
          rw [Equiv.apply_symm_apply]
        rw [← heq] at h_app
        exact h_app }

private noncomputable def Φ_π (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  (shear_m n (π ⟨n, Nat.lt_succ_self n⟩)).trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm)

private lemma Φ_π_measurePreserving (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (Φ_π n π) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm).comp
    (shear_m_measurePreserving n (π ⟨n, Nat.lt_succ_self n⟩))

private lemma Φ_π_apply (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (Δ : Fin n → ℝ) (k : Fin n) :
    Φ_π n π Δ k = Δ_full Δ (π ⟨k.1, by omega⟩) := by
  dsimp [Φ_π]
  have heq : MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm
      (shear_m n (π ⟨n, Nat.lt_succ_self n⟩) Δ) k =
      shear_m n (π ⟨n, Nat.lt_succ_self n⟩) Δ (perm_π n π k) := by
    have hk' : k = (perm_π n π).symm (perm_π n π k) := ((perm_π n π).symm_apply_apply k).symm
    conv_lhs => rw [hk']
    change Equiv.piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm _ ((perm_π n π).symm (perm_π n π k)) = _
    rw [Equiv.piCongrLeft_apply_apply]
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm
      (shear_m n (π ⟨n, Nat.lt_succ_self n⟩) Δ) k = Δ_full Δ (π ⟨k.1, by omega⟩)
  rw [heq]
  by_cases hm : (π ⟨n, Nat.lt_succ_self n⟩).1 < n <;>
    by_cases hlt : (π ⟨k.1, k.2.trans (Nat.lt_succ_self n)⟩).1 < n
  · have hne : (⟨(π ⟨k.1, by omega⟩).1, hlt⟩ : Fin n) ≠ ⟨(π ⟨n, Nat.lt_succ_self n⟩).1, hm⟩ := by
      intro h
      have hval : (π ⟨k.1, by omega⟩).1 = (π ⟨n, Nat.lt_succ_self n⟩).1 := by
        simpa [Fin.ext_iff] using h
      have hinj := π.injective (Fin.ext hval)
      have : k.1 = n := congrArg Fin.val hinj
      have := k.2; omega
    simp [shear_m, shear_m_aux, perm_π, Δ_full, hm, hlt, hne]
  · simp [shear_m, shear_m_aux, perm_π, Δ_full, hm, hlt]
  · simp [shear_m, shear_m_aux, perm_π, Δ_full, hm, hlt]
  · exfalso
    have hlt_k : k.1 < n := k.2
    have hj : (π ⟨k.1, by omega⟩).1 = n := by
      have := (π ⟨k.1, by omega⟩).2; omega
    have hm_n : (π ⟨n, Nat.lt_succ_self n⟩).1 = n := by
      have := (π ⟨n, Nat.lt_succ_self n⟩).2; omega
    have hne : π ⟨k.1, by omega⟩ ≠ π ⟨n, Nat.lt_succ_self n⟩ :=
      π.injective.ne (by simp [Fin.ext_iff]; omega)
    exact hne (Fin.ext (hj.trans hm_n.symm))

private lemma Φ_π_mem_simplex {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {Δ : Fin n → ℝ}
    (hΔ : Δ ∈ chamber n π) : Φ_π n π Δ ∈ simplex n := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, fun k₁ k₂ hk ↦ ?_⟩
  · rw [Φ_π_apply]; exact Δ_full_pos hΔ.1 _
  · rw [Φ_π_apply]
    calc Δ_full Δ (π ⟨k.1, by omega⟩)
        < Δ_full Δ (π ⟨n, Nat.lt_succ_self n⟩) := hΔ.2 _ _ (Fin.mk_lt_mk.mpr k.2)
      _ ≤ ∑ j : Fin (n + 1), Δ_full Δ j :=
          Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) (Finset.mem_univ _)
      _ = 1 := Δ_full_sum Δ
  · rw [Φ_π_apply, Φ_π_apply]
    exact hΔ.2 _ _ (Fin.mk_lt_mk.mpr hk)

private lemma chamber_largest_ge {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {Δ : Fin n → ℝ}
    (hΔ : Δ ∈ chamber n π) :
    1 / (n + 1 : ℝ) ≤ Δ_full Δ (π ⟨n, Nat.lt_succ_self n⟩) ∧
      Δ_full Δ (π ⟨n, Nat.lt_succ_self n⟩) ≤ 1 := by
  let m := π ⟨n, Nat.lt_succ_self n⟩
  have hle : ∀ j : Fin (n + 1), Δ_full Δ j ≤ Δ_full Δ m := fun j ↦ by
    by_cases hj : j = m
    · rw [hj]
    · have hj_lt : (π.symm j).1 < n := by
        have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦
          hj (by dsimp [m]; rw [← h, Equiv.apply_symm_apply])
        have := (π.symm j).2
        have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega
      have := (hΔ.2 (π.symm j) ⟨n, Nat.lt_succ_self n⟩ (Fin.mk_lt_mk.mpr hj_lt)).le
      simpa using this
  constructor
  · have hsum : (1 : ℝ) ≤ (n + 1 : ℝ) * Δ_full Δ m := by
      calc (1 : ℝ) = ∑ j : Fin (n + 1), Δ_full Δ j := (Δ_full_sum Δ).symm
        _ ≤ ∑ _j : Fin (n + 1), Δ_full Δ m := Finset.sum_le_sum fun j _ ↦ hle j
        _ = (n + 1 : ℝ) * Δ_full Δ m := by simp
    rw [div_le_iff₀ (by positivity)]
    linarith
  · calc Δ_full Δ m ≤ ∑ j : Fin (n + 1), Δ_full Δ j :=
        Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) (Finset.mem_univ _)
      _ = 1 := Δ_full_sum Δ

private noncomputable def maxIdx {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hm : π ⟨n, Nat.lt_succ_self n⟩ ∉ J) : Fin n :=
  let K : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ π ⟨k.1, by omega⟩ ∈ J
  have hK : K.Nonempty := by
    obtain ⟨j, hj⟩ := hJ
    have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦
      hm (by rw [← h, Equiv.apply_symm_apply]; exact hj)
    have hlt : (π.symm j).1 < n := by
      have := (π.symm j).2
      have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
      omega
    refine ⟨⟨(π.symm j).1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
    rw [heq, Equiv.apply_symm_apply]; exact hj
  K.max' hK

private lemma maxIdx_le_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hm : π ⟨n, Nat.lt_succ_self n⟩ ∉ J) (k₀ : Fin n) :
    maxIdx π J hJ hm ≤ k₀ ↔
      J ⊆ Finset.univ.filter fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1 := by
  dsimp [maxIdx]
  rw [Finset.max'_le_iff]
  constructor
  · intro h j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun heq ↦
      hm (by rw [← heq, Equiv.apply_symm_apply]; exact hj)
    have hlt : (π.symm j).1 < n := by
      have := (π.symm j).2
      have : (π.symm j).1 ≠ n := fun heq ↦ hne (Fin.ext heq)
      omega
    have hk : (⟨(π.symm j).1, hlt⟩ : Fin n) ∈
        Finset.univ.filter fun k : Fin n ↦ π ⟨k.1, by omega⟩ ∈ J := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
      rw [heq, Equiv.apply_symm_apply]; exact hj
    exact h _ hk
  · intro h k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hmem := h hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hmem
    exact hmem

private lemma sum_Δ_full_bounds {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {Δ : Fin n → ℝ}
    (hΔ : Δ ∈ chamber n π) (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hm : π ⟨n, Nat.lt_succ_self n⟩ ∉ J) :
    Φ_π n π Δ (maxIdx π J hJ hm) ≤ ∑ j ∈ J, Δ_full Δ j ∧
      ∑ j ∈ J, Δ_full Δ j ≤ (n + 1 : ℝ) * Φ_π n π Δ (maxIdx π J hJ hm) := by
  let k_max := maxIdx π J hJ hm
  have hk_mem : π ⟨k_max.1, by omega⟩ ∈ J := by
    have hmem := Finset.max'_mem (Finset.univ.filter fun k : Fin n ↦ π ⟨k.1, by omega⟩ ∈ J)
      (by
        obtain ⟨j, hj⟩ := hJ
        have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦
          hm (by rw [← h, Equiv.apply_symm_apply]; exact hj)
        have hlt : (π.symm j).1 < n := by
          have := (π.symm j).2
          have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
          omega
        refine ⟨⟨(π.symm j).1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
        rw [heq, Equiv.apply_symm_apply]; exact hj)
    exact (Finset.mem_filter.mp hmem).2
  rw [Φ_π_apply]
  constructor
  · exact Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) hk_mem
  · have hle : ∀ j ∈ J, Δ_full Δ j ≤ Δ_full Δ (π ⟨k_max.1, by omega⟩) := fun j hj ↦ by
      have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦
        hm (by rw [← h, Equiv.apply_symm_apply]; exact hj)
      have hlt : (π.symm j).1 < n := by
        have := (π.symm j).2
        have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega
      have hk_in : (⟨(π.symm j).1, hlt⟩ : Fin n) ∈
          Finset.univ.filter fun k : Fin n ↦ π ⟨k.1, by omega⟩ ∈ J := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
        rw [heq, Equiv.apply_symm_apply]; exact hj
      have hk_le : (⟨(π.symm j).1, hlt⟩ : Fin n) ≤ k_max := Finset.le_max' _ _ hk_in
      rcases eq_or_lt_of_le hk_le with h_eq | h_lt
      · have hval : (π.symm j).1 = k_max.1 := congrArg Fin.val h_eq
        have heq : π.symm j = ⟨k_max.1, by omega⟩ := Fin.ext hval
        rw [← heq, Equiv.apply_symm_apply]
      · have hlt' : π.symm j < ⟨k_max.1, by omega⟩ := Fin.mk_lt_mk.mpr h_lt
        have := (hΔ.2 _ _ hlt').le
        simpa using this
    have hcard : (J.card : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (Finset.card_le_univ J).trans (by simp)
    calc ∑ j ∈ J, Δ_full Δ j
        ≤ ∑ _j ∈ J, Δ_full Δ (π ⟨k_max.1, by omega⟩) := Finset.sum_le_sum hle
      _ = (J.card : ℝ) * Δ_full Δ (π ⟨k_max.1, by omega⟩) := by simp
      _ ≤ (n + 1 : ℝ) * Δ_full Δ (π ⟨k_max.1, by omega⟩) :=
          mul_le_mul_of_nonneg_right hcard (Δ_full_pos hΔ.1 _).le

private lemma rpow_le_const_mul_base {x b c e : ℝ} (hx : 0 < x) (hb : 0 < b)
    (h1 : b ≤ x) (h2 : x ≤ c * b) :
    x ^ e ≤ max (1 : ℝ) (c ^ e) * b ^ e := by
  by_cases he : 0 ≤ e
  · calc x ^ e ≤ (c * b) ^ e := Real.rpow_le_rpow hx.le h2 he
      _ = c ^ e * b ^ e := Real.mul_rpow (by linarith [show 0 < c by nlinarith]) hb.le
      _ ≤ max (1 : ℝ) (c ^ e) * b ^ e :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb.le _)
  · calc x ^ e ≤ b ^ e := Real.rpow_le_rpow_of_nonpos hb h1 (le_of_not_ge he)
      _ = 1 * b ^ e := (one_mul _).symm
      _ ≤ max (1 : ℝ) (c ^ e) * b ^ e :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb.le _)

private lemma sum_maxIdx_ite {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) (k₀ : Fin n) (val : ℝ) :
    (∑ k ∈ Finset.univ.filter (· ≤ k₀),
      if h : π ⟨n, Nat.lt_succ_self n⟩ ∉ J then
        if maxIdx π J hJ h = k then val else 0
      else 0) =
      if J ⊆ Finset.univ.filter (fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1) then val else 0 := by
  by_cases hm : π ⟨n, Nat.lt_succ_self n⟩ ∉ J
  · have hrew : ∀ k : Fin n,
        (if h : π ⟨n, Nat.lt_succ_self n⟩ ∉ J then
          if maxIdx π J hJ h = k then val else 0
        else 0) = if k = maxIdx π J hJ hm then val else 0 := fun k ↦ by
      simp [hm, eq_comm]
    simp_rw [hrew]
    by_cases hsub : J ⊆ Finset.univ.filter (fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1)
    · have hle : maxIdx π J hJ hm ≤ k₀ := (maxIdx_le_iff π J hJ hm k₀).mpr hsub
      rw [if_pos hsub, Finset.sum_ite_eq']
      simp [hle]
    · have hnle : ¬ maxIdx π J hJ hm ≤ k₀ := mt (maxIdx_le_iff π J hJ hm k₀).mp hsub
      rw [if_neg hsub, Finset.sum_ite_eq']
      simp [hnle]
  · have hnSub : ¬ J ⊆ Finset.univ.filter (fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1) := by
      intro hsub
      have hmem := hsub (not_not.mp hm)
      simp at hmem
      omega
    simp [hm, hnSub]

private lemma chamber_integrable {P : Type*} [Fintype P] [PartialOrder P]
    {p q : P} (hpq : p < q) {s : ℝ} (hs : 0 ≤ s) {a b : P → ℝ}
    (hint_I : s < ((Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q).card : ℝ) - 1)
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
      (if p ∈ U ∧ q ∈ U then s else 0) < ∑ u ∈ U, a u)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
      (if p ∈ D ∧ q ∈ D then s else 0) < ∑ d ∈ D, b d)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j)
    (π : Equiv.Perm (Fin (Fintype.card P + 1))) :
    IntegrableOn
      (fun Δ : Fin (Fintype.card P) → ℝ ↦
        (toU (Fintype.card P) Δ (e.symm p) - toU (Fintype.card P) Δ (e.symm q)) ^ (-s) *
          ∏ i : Fin (Fintype.card P),
            (toU (Fintype.card P) Δ i) ^ (a (e i) - 1) *
            (1 - toU (Fintype.card P) Δ i) ^ (b (e i) - 1))
      (chamber (Fintype.card P) π) := by
  classical
  let n := Fintype.card P
  let i_q : Fin n := e.symm q
  let i_p : Fin n := e.symm p
  have hqp : i_q < i_p := he i_q i_p (by simp [i_q, i_p, hpq])
  let m : Fin (n + 1) := π ⟨n, Nat.lt_succ_self n⟩
  let J_u : Fin n → Finset (Fin (n + 1)) := fun i ↦
    Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i.1)
  let J_d : Fin n → Finset (Fin (n + 1)) := fun i ↦
    Finset.univ.filter (fun k : Fin (n + 1) ↦ i.1 < k.1)
  let J_m : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun k : Fin (n + 1) ↦ i_q.1 < k.1 ∧ k.1 ≤ i_p.1)
  have hJu_ne : ∀ i, (J_u i).Nonempty := fun i ↦
    ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
  have hJd_ne : ∀ i, (J_d i).Nonempty := fun i ↦
    ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
  have hJm_ne : J_m.Nonempty :=
    ⟨⟨i_p.1, Nat.lt_succ_of_lt i_p.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp, le_rfl⟩⟩
  let w : Fin n → ℝ := fun k ↦
    (∑ i : Fin n, if h : m ∉ J_u i then if maxIdx π (J_u i) (hJu_ne i) h = k then a (e i) - 1 else 0 else 0) +
    (∑ i : Fin n, if h : m ∉ J_d i then if maxIdx π (J_d i) (hJd_ne i) h = k then b (e i) - 1 else 0 else 0) +
    (if h : m ∉ J_m then if maxIdx π J_m hJm_ne h = k then -s else 0 else 0)
  have hc_pos : ∀ k₀ : Fin n, 0 < ∑ k ∈ Finset.univ.filter (· ≤ k₀), (w k + 1) := fun k₀ ↦ by
    let S : Finset (Fin (n + 1)) :=
      Finset.univ.filter (fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1)
    have hm_notS : m ∉ S := by
      simp [S, m]
    have hS_card : S.card = k₀.1 + 1 := by
      have hbij : S = (Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ k₀.1)).image π := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; exact ⟨π.symm j, h, Equiv.apply_symm_apply _ _⟩
        · rintro ⟨k, hk, rfl⟩; simpa using hk
      rw [hbij, Finset.card_image_of_injective _ π.injective]
      have hcard' : (Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ k₀.1)).card = k₀.1 + 1 := by
        have : Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ k₀.1) =
            (Finset.range (k₀.1 + 1)).attach.image
              (fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
          constructor
          · intro hk; exact ⟨k.1, Nat.lt_succ_of_le hk, rfl⟩
          · rintro ⟨a, ha, rfl⟩; omega
        rw [this, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      exact hcard'
    let U_idx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ J_u i ⊆ S)
    let D_idx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ J_d i ⊆ S)
    have hsum_w : ∑ k ∈ Finset.univ.filter (· ≤ k₀), (w k + 1) =
        (k₀.1 + 1 : ℝ) + (∑ i ∈ U_idx, (a (e i) - 1)) + (∑ i ∈ D_idx, (b (e i) - 1)) +
          (if J_m ⊆ S then -s else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_k₀ : ((Finset.univ.filter (· ≤ k₀)).card : ℝ) = (k₀.1 + 1 : ℝ) := by
        have : (Finset.univ.filter (· ≤ k₀)).card = k₀.1 + 1 := by
          have : Finset.univ.filter (· ≤ k₀) =
              (Finset.range (k₀.1 + 1)).attach.image
                (fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff, Fin.le_def]
            constructor
            · intro hk; exact ⟨k.1, Nat.lt_succ_of_le hk, rfl⟩
            · rintro ⟨a, ha, rfl⟩; omega
          rw [this, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        exact_mod_cast this
      rw [hcard_k₀]
      dsimp [w]
      simp_rw [Finset.sum_add_distrib]
      have h1 : (∑ k ∈ Finset.univ.filter (· ≤ k₀),
          ∑ i : Fin n, if h : m ∉ J_u i then if maxIdx π (J_u i) (hJu_ne i) h = k then a (e i) - 1 else 0 else 0) =
          ∑ i ∈ U_idx, (a (e i) - 1) := by
        rw [Finset.sum_comm]
        dsimp [m]
        simp_rw [sum_maxIdx_ite]
        dsimp [U_idx, S]
        rw [Finset.sum_filter]
      have h2 : (∑ k ∈ Finset.univ.filter (· ≤ k₀),
          ∑ i : Fin n, if h : m ∉ J_d i then if maxIdx π (J_d i) (hJd_ne i) h = k then b (e i) - 1 else 0 else 0) =
          ∑ i ∈ D_idx, (b (e i) - 1) := by
        rw [Finset.sum_comm]
        dsimp [m]
        simp_rw [sum_maxIdx_ite]
        dsimp [D_idx, S]
        rw [Finset.sum_filter]
      have h3 : (∑ k ∈ Finset.univ.filter (· ≤ k₀),
          if h : m ∉ J_m then if maxIdx π J_m hJm_ne h = k then -s else 0 else 0) =
          if J_m ⊆ S then -s else 0 :=
        sum_maxIdx_ite π J_m hJm_ne k₀ (-s)
      rw [h1, h2, h3]
      ring
    rw [hsum_w]
    -- Now prove (k₀.1 + 1) + ∑_{U_idx} (a - 1) + ∑_{D_idx} (b - 1) + (if J_m ⊆ S then -s else 0) > 0
    let U_gaps : Finset (Fin (n + 1)) := U_idx.biUnion J_u
    let D_gaps : Finset (Fin (n + 1)) := D_idx.biUnion J_d
    have hUg_sub : U_gaps ⊆ S := Finset.biUnion_subset.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hDg_sub : D_gaps ⊆ S := Finset.biUnion_subset.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hUD_disj : Disjoint U_gaps D_gaps := by
      rw [Finset.disjoint_left]
      intro j hjU hjD
      rcases Finset.mem_biUnion.mp hjU with ⟨i₁, hi₁, hji₁⟩
      rcases Finset.mem_biUnion.mp hjD with ⟨i₂, hi₂, hji₂⟩
      have h1 : J_u i₁ ⊆ S := (Finset.mem_filter.mp hi₁).2
      have h2 : J_d i₂ ⊆ S := (Finset.mem_filter.mp hi₂).2
      simp only [J_u, J_d, Finset.mem_filter, Finset.mem_univ, true_and] at hji₁ hji₂
      have hm_in : m ∈ Finset.univ := Finset.mem_univ m
      rcases le_or_gt m.1 i₁.1 with hle | hgt
      · exact hm_notS (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      · have : i₂.1 < m.1 := by omega
        exact hm_notS (h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩))
    have hUg_card : U_gaps.card = U_idx.card := by
      have hEq : U_gaps = U_idx.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        ext j
        simp only [U_gaps, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, hi, hji⟩
          simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and] at hji
          have hj_lt : j.1 < n := lt_of_le_of_lt hji i.2
          refine ⟨⟨j.1, hj_lt⟩, ?_, Fin.ext rfl⟩
          simp only [U_idx, Finset.mem_filter, Finset.mem_univ, true_and]
          intro k hk
          simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans hji⟩)
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      rw [hEq, Finset.card_map]
    have hDg_card : D_gaps.card = D_idx.card := by
      have hEq : D_gaps = D_idx.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        ext j
        simp only [D_gaps, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, hi, hji⟩
          simp only [J_d, Finset.mem_filter, Finset.mem_univ, true_and] at hji
          have hj_lt : j.1 < n + 1 := j.2
          have hj_pos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le i.1) hji
          obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j'.succ = j :=
            ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp [Fin.val_succ]; omega)⟩
          refine ⟨j', ?_, rfl⟩
          simp only [D_idx, Finset.mem_filter, Finset.mem_univ, true_and]
          intro k hk
          simp only [J_d, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hk' : j'.1 < k.1 := hk
            have hij' : i.1 < j'.1 + 1 := hji
            omega⟩)
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩⟩
      rw [hEq, Finset.card_map]
    let S_int : Finset (Fin (n + 1)) := S \ (U_gaps ∪ D_gaps)
    have hS_int_card : (S_int.card : ℝ) = (k₀.1 + 1 : ℝ) - (U_idx.card : ℝ) - (D_idx.card : ℝ) := by
      have hsub : U_gaps ∪ D_gaps ⊆ S := Finset.union_subset hUg_sub hDg_sub
      have hcard_int : S_int.card + (U_gaps ∪ D_gaps).card = S.card :=
        Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_union_of_disjoint hUD_disj, hUg_card, hDg_card, hS_card] at hcard_int
      have hnat : S_int.card + U_idx.card + D_idx.card = k₀.1 + 1 := by
        dsimp [S_int]; linarith [hcard_int]
      have : (S_int.card : ℝ) + (U_idx.card : ℝ) + (D_idx.card : ℝ) = (k₀.1 + 1 : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hsplit_main :
        (k₀.1 + 1 : ℝ) + (∑ i ∈ U_idx, (a (e i) - 1)) + (∑ i ∈ D_idx, (b (e i) - 1)) =
          (S_int.card : ℝ) + (∑ i ∈ U_idx, a (e i)) + (∑ i ∈ D_idx, b (e i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, hS_int_card]
      ring
    rw [hsplit_main]
    let U : Finset P := U_idx.map e.toEmbedding
    let D : Finset P := D_idx.map e.toEmbedding
    have hU_upper : IsUpperSet (U : Set P) := by
      intro x y hxy hx
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding, U] at hx ⊢
      rcases hx with ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact ⟨i, hi, rfl⟩
      · have hlt_idx : e.symm y < i := by apply he; simpa using hlt
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simp only [U_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro k hk
        simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans (Fin.le_def.mp hlt_idx.le)⟩)
    have hD_lower : IsLowerSet (D : Set P) := by
      intro x y hxy hx
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding, D] at hx ⊢
      rcases hx with ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact ⟨i, hi, rfl⟩
      · have hlt_idx : i < e.symm y := by apply he; simpa using hlt
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simp only [D_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro k hk
        simp only [J_d, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.lt_def.mp hlt_idx).trans hk⟩)
    have hsumU : ∑ i ∈ U_idx, a (e i) = ∑ u ∈ U, a u := by
      dsimp [U]; rw [Finset.sum_map]; rfl
    have hsumD : ∑ i ∈ D_idx, b (e i) = ∑ d ∈ D, b d := by
      dsimp [D]; rw [Finset.sum_map]; rfl
    have hU_nonneg : 0 ≤ ∑ i ∈ U_idx, a (e i) := by
      by_cases hUne : U.Nonempty
      · rw [hsumU]
        have := ha U hUne hU_upper
        have h0 : 0 ≤ if p ∈ U ∧ q ∈ U then s else 0 := by split_ifs <;> linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hUne
        have : U_idx = ∅ := by
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro hi
          have : e i ∈ U := Finset.mem_map.mpr ⟨i, hi, rfl⟩
          rw [hUne] at this; exact Finset.notMem_empty _ this
        simp [this]
    have hD_nonneg : 0 ≤ ∑ i ∈ D_idx, b (e i) := by
      by_cases hDne : D.Nonempty
      · rw [hsumD]
        have := hb D hDne hD_lower
        have h0 : 0 ≤ if p ∈ D ∧ q ∈ D then s else 0 := by split_ifs <;> linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hDne
        have : D_idx = ∅ := by
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro hi
          have : e i ∈ D := Finset.mem_map.mpr ⟨i, hi, rfl⟩
          rw [hDne] at this; exact Finset.notMem_empty _ this
        simp [this]
    by_cases hJmS : J_m ⊆ S
    · simp only [hJmS, ↓reduceIte]
      by_cases hipU : i_p ∈ U_idx
      · have hiqU : i_q ∈ U_idx := by
          simp only [U_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hipU ⊢
          intro k hk
          simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact hipU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans hqp.le⟩)
        have hpU : p ∈ U := Finset.mem_map.mpr ⟨i_p, hipU, by simp [i_p]⟩
        have hqU : q ∈ U := Finset.mem_map.mpr ⟨i_q, hiqU, by simp [i_q]⟩
        have hU_gt := ha U ⟨p, hpU⟩ hU_upper
        simp only [hpU, hqU, and_self, ↓reduceIte] at hU_gt
        rw [← hsumU] at hU_gt
        linarith [show (0 : ℝ) ≤ (S_int.card : ℝ) by positivity]
      · by_cases hiqD : i_q ∈ D_idx
        · have hipD : i_p ∈ D_idx := by
            simp only [D_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hiqD ⊢
            intro k hk
            simp only [J_d, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact hiqD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.lt_def.mp hqp).trans hk⟩)
          have hpD : p ∈ D := Finset.mem_map.mpr ⟨i_p, hipD, by simp [i_p]⟩
          have hqD : q ∈ D := Finset.mem_map.mpr ⟨i_q, hiqD, by simp [i_q]⟩
          have hD_gt := hb D ⟨q, hqD⟩ hD_lower
          simp only [hpD, hqD, and_self, ↓reduceIte] at hD_gt
          rw [← hsumD] at hD_gt
          linarith [show (0 : ℝ) ≤ (S_int.card : ℝ) by positivity]
        · have hJm_sub_int : J_m ⊆ S_int := by
            intro j hj
            refine Finset.mem_sdiff.mpr ⟨hJmS hj, ?_⟩
            simp only [Finset.mem_union, not_or]
            simp only [J_m, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            constructor
            · intro hjU
              rcases Finset.mem_biUnion.mp hjU with ⟨i, hi, hji⟩
              simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and] at hji
              have hle_p : i_p.1 ≤ i.1 := by
                by_contra hlt
                push Not at hlt
                --Wait: if i < i_p, then i_q < j ≤ i < i_p, so j ∈ J_m? No, we need i_p ∈ U_idx!
                --Actually, J_u i ⊆ S and i < i_p doesn't imply i_p ∈ U_idx! Wait:
                --If j ∈ J_u i and i ∈ U_idx, then j ≤ i. And i_q < j ≤ i_p.
                --If i < i_p, then i_q < j ≤ i < i_p: wait, J_m ⊆ S AND J_u i ⊆ S!
                --Every k ≤ i_p satisfies either k ≤ i (so k ∈ J_u i ⊆ S) or i_q < i < k ≤ i_p (so k ∈ J_m ⊆ S)!
                --So J_u i_p ⊆ J_u i ∪ J_m ⊆ S, hence i_p ∈ U_idx!!
                exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ by
                  simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  by_cases hki : k.1 ≤ i.1
                  · exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩)
                  · exact hJmS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hk⟩)⟩) hipU
              exact hipU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ by
                simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans hle_p⟩)⟩)
            · intro hjD
              rcases Finset.mem_biUnion.mp hjD with ⟨i, hi, hji⟩
              simp only [J_d, Finset.mem_filter, Finset.mem_univ, true_and] at hji
              have hle_q : i.1 ≤ i_q.1 := by
                by_contra hlt
                push Not at hlt
                exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ by
                  simp only [J_d, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  by_cases hik : i.1 < k.1
                  · exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩)
                  · exact hJmS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, by omega⟩)⟩) hiqD
              exact hiqD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ by
                simp only [J_d, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_q.trans_lt hk⟩)⟩)
          have hJm_card : J_m.card = i_p.1 - i_q.1 := by
            have hEq : J_m = (Finset.Ioc i_q.1 i_p.1).attach.image
                (fun x ↦ ⟨x.1, by have := Finset.mem_Ioc.mp x.2; omega⟩) := by
              ext k; simp only [J_m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_Ioc, Fin.ext_iff]
              constructor
              · intro ⟨h1, h2⟩; exact ⟨k.1, ⟨h1, h2⟩, rfl⟩
              · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
            rw [hEq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Nat.card_Ioc]
          let I : Finset P := Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q
          have hI_card : I.card ≤ i_p.1 - i_q.1 + 1 := by
            let f : P → ℕ := fun x ↦ (e.symm x).1
            have hI_sub : I.image f ⊆ Finset.Icc i_q.1 i_p.1 := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
              have hx' := (Finset.mem_filter.mp hx).2
              simp only [Finset.mem_Icc]
              have h1 : i_q ≤ e.symm x := by
                rcases eq_or_lt_of_le hx'.2 with rfl | hlt
                · exact le_rfl
                · exact (he _ _ (by simpa [i_q] using hlt)).le
              have h2 : e.symm x ≤ i_p := by
                rcases eq_or_lt_of_le hx'.1 with rfl | hlt
                · exact le_rfl
                · exact (he _ _ (by simpa [i_p] using hlt)).le
              exact ⟨h1, h2⟩
            have hinj : Set.InjOn f I := fun x₁ _ x₂ _ h ↦ e.symm.injective (Fin.ext h)
            calc I.card = (I.image f).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.Icc i_q.1 i_p.1).card := Finset.card_le_card hI_sub
              _ = i_p.1 + 1 - i_q.1 := Nat.card_Icc _ _
              _ = i_p.1 - i_q.1 + 1 := by omega
          have hI_le_Jm : (I.card : ℝ) - 1 ≤ (J_m.card : ℝ) := by
            have : I.card - 1 ≤ J_m.card := by omega
            have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hpq.le⟩⟩
            have : ((I.card - 1 : ℕ) : ℝ) = (I.card : ℝ) - 1 := by rw [Nat.cast_sub hI_pos, Nat.cast_one]
            rw [← this]; exact_mod_cast (by omega : I.card - 1 ≤ J_m.card)
          have hJm_le_int : (J_m.card : ℝ) ≤ (S_int.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hJm_sub_int
          linarith
    · simp only [hJmS, ↓reduceIte, add_zero]
      have hS_ne : S.Nonempty := by
        refine ⟨π ⟨0, Nat.zero_lt_succ n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [Equiv.symm_apply_apply]; exact Nat.zero_le _
      by_cases hInt : S_int.Nonempty
      · have h1 : (1 : ℝ) ≤ (S_int.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hInt
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hInt
        have hS_eq : S = U_gaps ∪ D_gaps := by
          ext j; constructor
          · intro hj
            by_contra hnot
            have : j ∈ S_int := Finset.mem_sdiff.mpr ⟨hj, hnot⟩
            rw [hInt] at this; exact Finset.notMem_empty _ this
          · intro hj; exact (Finset.union_subset hUg_sub hDg_sub) hj
        rcases hS_ne with ⟨j₀, hj₀⟩
        rw [hS_eq, Finset.mem_union] at hj₀
        rcases hj₀ with hjU | hjD
        · rcases Finset.mem_biUnion.mp hjU with ⟨i, hi, _⟩
          have hU_gt := ha U ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩ hU_upper
          have h0 : 0 ≤ if p ∈ U ∧ q ∈ U then s else 0 := by split_ifs <;> linarith
          rw [← hsumU] at hU_gt
          linarith [Nat.cast_nonneg (α := ℝ) S_int.card]
        · rcases Finset.mem_biUnion.mp hjD with ⟨i, hi, _⟩
          have hD_gt := hb D ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩ hD_lower
          have h0 : 0 ≤ if p ∈ D ∧ q ∈ D then s else 0 := by split_ifs <;> linarith
          rw [← hsumD] at hD_gt
          linarith [Nat.cast_nonneg (α := ℝ) S_int.card]
  -- Now dominate the integrand on `chamber n π` by `C * ∏ k, (Φ_π n π Δ k) ^ (w k)`!
  let c_m : ℝ := (n + 1 : ℝ) ^ s
  let c_u : Fin n → ℝ := fun i ↦
    max (max (1 : ℝ) ((n + 1 : ℝ) ^ (a (e i) - 1)))
      (max ((1 / (n + 1 : ℝ)) ^ (a (e i) - 1)) ((1 : ℝ) ^ (a (e i) - 1)))
  let c_d : Fin n → ℝ := fun i ↦
    max (max (1 : ℝ) ((n + 1 : ℝ) ^ (b (e i) - 1)))
      (max ((1 / (n + 1 : ℝ)) ^ (b (e i) - 1)) ((1 : ℝ) ^ (b (e i) - 1)))
  let C : ℝ := c_m * (∏ i : Fin n, c_u i * c_d i)
  have hC_pos : 0 < C := by
    have h1 : 0 < c_m := by positivity
    have h2 : ∀ i, 0 < c_u i := fun i ↦ lt_max_of_lt_left (lt_max_of_lt_left one_pos)
    have h3 : ∀ i, 0 < c_d i := fun i ↦ lt_max_of_lt_left (lt_max_of_lt_left one_pos)
    exact mul_pos h1 (Finset.prod_pos fun i _ ↦ mul_pos (h2 i) (h3 i))
  have hdom_simplex : IntegrableOn
      (fun v : Fin n → ℝ ↦ C * ∏ k : Fin n, (v k) ^ (w k)) (simplex n) := by
    have h1 := integrableOn_simplex (c := fun k ↦ w k + 1) hc_pos
    have h2 : (fun v : Fin n → ℝ ↦ ∏ k : Fin n, (v k) ^ ((w k + 1) - 1)) =
        fun v : Fin n → ℝ ↦ ∏ k : Fin n, (v k) ^ (w k) := by
      ext v; refine Finset.prod_congr rfl fun k _ ↦ by ring_nf
    rw [h2] at h1
    exact h1.const_mul C
  have hdom_pre : IntegrableOn
      (fun Δ : Fin n → ℝ ↦ C * ∏ k : Fin n, (Φ_π n π Δ k) ^ (w k))
      (chamber n π) := by
    have hsub : chamber n π ⊆ (Φ_π n π) ⁻¹' (simplex n) := fun Δ hΔ ↦ Φ_π_mem_simplex π hΔ
    have hmp := (Φ_π_measurePreserving n π).integrableOn_comp_preimage (Φ_π n π).measurableEmbedding
      (f := fun v : Fin n → ℝ ↦ C * ∏ k : Fin n, (v k) ^ (w k)) (s := simplex n)
    exact (hmp.mpr hdom_simplex).mono_set hsub
  have hmeas_f : AEStronglyMeasurable
      (fun Δ : Fin n → ℝ ↦
        (toU n Δ i_p - toU n Δ i_q) ^ (-s) *
          ∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1))
      (volume.restrict (chamber n π)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_chamber n π)
    have htoU_cont : Continuous (toU n) := by
      refine continuous_pi fun i ↦ ?_
      change Continuous fun Δ : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.filter (· ≤ i), Δ j
      induction (Finset.univ.filter (· ≤ i)) using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | cons a s ha ih => simp_rw [Finset.sum_cons]; exact (continuous_apply a).add ih
    have hmem_simp : ∀ Δ ∈ chamber n π, toU n Δ ∈ simplex n := fun Δ hΔ ↦
      toU_mem_simplex_iff.mpr hΔ.1
    have h1 : ContinuousOn (fun Δ : Fin n → ℝ ↦ (toU n Δ i_p - toU n Δ i_q) ^ (-s))
        (chamber n π) := by
      refine (continuousOn_id.rpow_const fun r (hr : r ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl hr.ne').comp ?_ ?_
      · exact ((continuous_apply i_p).comp htoU_cont).sub ((continuous_apply i_q).comp htoU_cont)
          |>.continuousOn
      · intro Δ hΔ; exact sub_pos.mpr ((hmem_simp Δ hΔ).2 hqp)
    have h2 : ContinuousOn
        (fun Δ : Fin n → ℝ ↦ ∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1))
        (chamber n π) := by
      refine continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
      exact ((continuousOn_id.rpow_const fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne').comp
          ((continuous_apply i).comp htoU_cont).continuousOn
          (fun Δ hΔ ↦ (hmem_simp Δ hΔ).1 i)).mul
        ((continuousOn_id.rpow_const fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne').comp
          (continuous_const.sub ((continuous_apply i).comp htoU_cont)).continuousOn
          (fun Δ hΔ ↦ ⟨sub_pos.mpr ((hmem_simp Δ hΔ).1 i).2, sub_lt_self _ ((hmem_simp Δ hΔ).1 i).1⟩))
    exact h1.mul h2
  refine hdom_pre.mono' hmeas_f ?_
  filter_upwards [ae_restrict_mem (measurableSet_chamber n π)] with Δ hΔ
  have hu := toU_mem_simplex_iff.mpr hΔ.1
  have hdiff_pos : 0 < toU n Δ i_p - toU n Δ i_q := sub_pos.mpr (hu.2 hqp)
  have hprod_nonneg : 0 ≤ (toU n Δ i_p - toU n Δ i_q) ^ (-s) *
      ∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1) :=
    mul_nonneg (Real.rpow_nonneg hdiff_pos.le _)
      (Finset.prod_nonneg fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (hu.1 i).1.le _) (Real.rpow_nonneg (sub_pos.mpr (hu.1 i).2).le _))
  rw [Real.norm_of_nonneg hprod_nonneg]
  have hv_pos : ∀ k : Fin n, 0 < Φ_π n π Δ k := fun k ↦ (Φ_π_mem_simplex π hΔ).1 k |>.1
  have hlarge := chamber_largest_ge π hΔ
  have hbd_m : (toU n Δ i_p - toU n Δ i_q) ^ (-s) ≤
      c_m * (if h : m ∉ J_m then (Φ_π n π Δ (maxIdx π J_m hJm_ne h)) ^ (-s) else 1) := by
    rw [toU_sub_toU_eq_sum_Δ_full Δ hqp]
    by_cases hm : m ∉ J_m
    · simp only [hm, ↓reduceDIte]
      have hsum_bd := sum_Δ_full_bounds π hΔ J_m hJm_ne hm
      have hle : (∑ k ∈ J_m, Δ_full Δ k) ^ (-s) ≤ (Φ_π n π Δ (maxIdx π J_m hJm_ne hm)) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (hv_pos _) hsum_bd.1 (neg_nonpos.mpr hs)
      have hcm_ge : 1 ≤ c_m := Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ n by positivity]) hs
      calc (∑ k ∈ J_m, Δ_full Δ k) ^ (-s)
          ≤ 1 * (Φ_π n π Δ (maxIdx π J_m hJm_ne hm)) ^ (-s) := by rw [one_mul]; exact hle
        _ ≤ c_m * (Φ_π n π Δ (maxIdx π J_m hJm_ne hm)) ^ (-s) :=
            mul_le_mul_of_nonneg_right hcm_ge (Real.rpow_nonneg (hv_pos _).le _)
    · simp only [hm, ↓reduceDIte, mul_one]
      have hm_in : m ∈ J_m := not_not.mp hm
      have hge : 1 / (n + 1 : ℝ) ≤ ∑ k ∈ J_m, Δ_full Δ k :=
        hlarge.1.trans (Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) hm_in)
      calc (∑ k ∈ J_m, Δ_full Δ k) ^ (-s)
          ≤ (1 / (n + 1 : ℝ)) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr hs)
        _ = (n + 1 : ℝ) ^ s := by
            rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
  have hbd_u : ∀ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) ≤
      c_u i * (if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (hJu_ne i) h)) ^ (a (e i) - 1) else 1) := by
    intro i
    rw [toU_eq_sum_Δ_full]
    by_cases hm : m ∉ J_u i
    · simp only [hm, ↓reduceDIte]
      have hsum_bd := sum_Δ_full_bounds π hΔ (J_u i) (hJu_ne i) hm
      have hle := rpow_le_const_mul_base (x := ∑ k ∈ J_u i, Δ_full Δ k)
        (b := Φ_π n π Δ (maxIdx π (J_u i) (hJu_ne i) hm)) (c := (n + 1 : ℝ)) (e := a (e i) - 1)
        (Finset.sum_pos (fun k _ ↦ Δ_full_pos hΔ.1 k) (hJu_ne i)) (hv_pos _) hsum_bd.1 hsum_bd.2
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hv_pos _).le _))
    · simp only [hm, ↓reduceDIte, mul_one]
      have hm_in : m ∈ J_u i := not_not.mp hm
      have hge : 1 / (n + 1 : ℝ) ≤ ∑ k ∈ J_u i, Δ_full Δ k :=
        hlarge.1.trans (Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) hm_in)
      have hle : ∑ k ∈ J_u i, Δ_full Δ k ≤ 1 := by
        calc ∑ k ∈ J_u i, Δ_full Δ k ≤ ∑ k : Fin (n + 1), Δ_full Δ k :=
              Finset.sum_le_univ_sum_of_nonneg fun k ↦ (Δ_full_pos hΔ.1 k).le
          _ = 1 := Δ_full_sum Δ
      by_cases he' : 0 ≤ a (e i) - 1
      · exact (Real.rpow_le_rpow (Finset.sum_pos (fun k _ ↦ Δ_full_pos hΔ.1 k) (hJu_ne i)).le hle he').trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hge (le_of_not_ge he')).trans
          ((le_max_left _ _).trans (le_max_right _ _))
  have hbd_d : ∀ i : Fin n, (1 - toU n Δ i) ^ (b (e i) - 1) ≤
      c_d i * (if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (hJd_ne i) h)) ^ (b (e i) - 1) else 1) := by
    intro i
    rw [one_sub_toU_eq_sum_Δ_full]
    by_cases hm : m ∉ J_d i
    · simp only [hm, ↓reduceDIte]
      have hsum_bd := sum_Δ_full_bounds π hΔ (J_d i) (hJd_ne i) hm
      have hle := rpow_le_const_mul_base (x := ∑ k ∈ J_d i, Δ_full Δ k)
        (b := Φ_π n π Δ (maxIdx π (J_d i) (hJd_ne i) hm)) (c := (n + 1 : ℝ)) (e := b (e i) - 1)
        (Finset.sum_pos (fun k _ ↦ Δ_full_pos hΔ.1 k) (hJd_ne i)) (hv_pos _) hsum_bd.1 hsum_bd.2
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hv_pos _).le _))
    · simp only [hm, ↓reduceDIte, mul_one]
      have hm_in : m ∈ J_d i := not_not.mp hm
      have hge : 1 / (n + 1 : ℝ) ≤ ∑ k ∈ J_d i, Δ_full Δ k :=
        hlarge.1.trans (Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) hm_in)
      have hle : ∑ k ∈ J_d i, Δ_full Δ k ≤ 1 := by
        calc ∑ k ∈ J_d i, Δ_full Δ k ≤ ∑ k : Fin (n + 1), Δ_full Δ k :=
              Finset.sum_le_univ_sum_of_nonneg fun k ↦ (Δ_full_pos hΔ.1 k).le
          _ = 1 := Δ_full_sum Δ
      by_cases he' : 0 ≤ b (e i) - 1
      · exact (Real.rpow_le_rpow (Finset.sum_pos (fun k _ ↦ Δ_full_pos hΔ.1 k) (hJd_ne i)).le hle he').trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hge (le_of_not_ge he')).trans
          ((le_max_left _ _).trans (le_max_right _ _))
  have hprod_bd : ∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1) ≤
      (∏ i : Fin n, c_u i * c_d i) *
        (∏ i : Fin n,
          (if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (hJu_ne i) h)) ^ (a (e i) - 1) else 1) *
          (if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (hJd_ne i) h)) ^ (b (e i) - 1) else 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (hu.1 i).1.le _) (Real.rpow_nonneg (sub_pos.mpr (hu.1 i).2).le _))
      fun i _ ↦ ?_
    have hmul := mul_le_mul (hbd_u i) (hbd_d i)
      (Real.rpow_nonneg (sub_pos.mpr (hu.1 i).2).le _)
      (mul_nonneg (lt_max_of_lt_left (lt_max_of_lt_left one_pos)).le
        (by
          by_cases hm : m ∉ J_u i
          · simp only [hm, ↓reduceDIte]; exact Real.rpow_nonneg (hv_pos _).le _
          · simp only [hm, ↓reduceDIte]; exact zero_le_one))
    calc (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1)
        ≤ _ := hmul
      _ = (c_u i * c_d i) * ((if h : m ∉ J_u i then _ else 1) * (if h : m ∉ J_d i then _ else 1)) := by ring
  have hcomb :
      (if h : m ∉ J_m then (Φ_π n π Δ (maxIdx π J_m hJm_ne h)) ^ (-s) else 1) *
      ∏ i : Fin n,
        (if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (hJu_ne i) h)) ^ (a (e i) - 1) else 1) *
        (if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (hJd_ne i) h)) ^ (b (e i) - 1) else 1) =
      ∏ k : Fin n, (Φ_π n π Δ k) ^ (w k) := by
    have hsplit_u : ∀ i : Fin n,
        (if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (hJu_ne i) h)) ^ (a (e i) - 1) else 1) =
        ∏ k : Fin n, (Φ_π n π Δ k) ^
          (if h : m ∉ J_u i then if maxIdx π (J_u i) (hJu_ne i) h = k then a (e i) - 1 else 0 else 0) := by
      intro i
      by_cases hm : m ∉ J_u i
      · simp only [hm, not_false_eq_true, ↓reduceDIte]
        calc (Φ_π n π Δ (maxIdx π (J_u i) (hJu_ne i) hm)) ^ (a (e i) - 1)
            = ∏ k : Fin n, (if maxIdx π (J_u i) (hJu_ne i) hm = k
                then (Φ_π n π Δ k) ^ (a (e i) - 1) else 1) := by
              rw [Finset.prod_ite_eq]; simp
          _ = _ := by
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              split_ifs <;> simp
      · simp only [hm, not_false_eq_true, ↓reduceDIte, Real.rpow_zero]
        exact Finset.prod_const_one.symm
    have hsplit_d : ∀ i : Fin n,
        (if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (hJd_ne i) h)) ^ (b (e i) - 1) else 1) =
        ∏ k : Fin n, (Φ_π n π Δ k) ^
          (if h : m ∉ J_d i then if maxIdx π (J_d i) (hJd_ne i) h = k then b (e i) - 1 else 0 else 0) := by
      intro i
      by_cases hm : m ∉ J_d i
      · simp only [hm, not_false_eq_true, ↓reduceDIte]
        calc (Φ_π n π Δ (maxIdx π (J_d i) (hJd_ne i) hm)) ^ (b (e i) - 1)
            = ∏ k : Fin n, (if maxIdx π (J_d i) (hJd_ne i) hm = k
                then (Φ_π n π Δ k) ^ (b (e i) - 1) else 1) := by
              rw [Finset.prod_ite_eq]; simp
          _ = _ := by
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              split_ifs <;> simp
      · simp only [hm, not_false_eq_true, ↓reduceDIte, Real.rpow_zero]
        exact Finset.prod_const_one.symm
    have hsplit_m :
        (if h : m ∉ J_m then (Φ_π n π Δ (maxIdx π J_m hJm_ne h)) ^ (-s) else 1) =
        ∏ k : Fin n, (Φ_π n π Δ k) ^
          (if h : m ∉ J_m then if maxIdx π J_m hJm_ne h = k then -s else 0 else 0) := by
      by_cases hm : m ∉ J_m
      · simp only [hm, not_false_eq_true, ↓reduceDIte]
        calc (Φ_π n π Δ (maxIdx π J_m hJm_ne hm)) ^ (-s)
            = ∏ k : Fin n, (if maxIdx π J_m hJm_ne hm = k
                then (Φ_π n π Δ k) ^ (-s) else 1) := by
              rw [Finset.prod_ite_eq]; simp
          _ = _ := by
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              split_ifs <;> simp
      · simp only [hm, not_false_eq_true, ↓reduceDIte, Real.rpow_zero]
        exact Finset.prod_const_one.symm
    simp_rw [hsplit_u, hsplit_d, hsplit_m, Finset.prod_mul_distrib]
    rw [Finset.prod_comm (f := fun i k ↦ (Φ_π n π Δ k) ^ _),
      Finset.prod_comm (f := fun i k ↦ (Φ_π n π Δ k) ^ _)]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_sum_of_pos (hv_pos k), ← Real.rpow_sum_of_pos (hv_pos k),
      ← Real.rpow_add (hv_pos k), ← Real.rpow_add (hv_pos k)]
    congr 1; dsimp [w]; ring
  calc (toU n Δ i_p - toU n Δ i_q) ^ (-s) *
        ∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1)
      ≤ (c_m * if h : m ∉ J_m then (Φ_π n π Δ (maxIdx π J_m hJm_ne h)) ^ (-s) else 1) *
          ((∏ i : Fin n, c_u i * c_d i) *
            ∏ i : Fin n,
              (if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (hJu_ne i) h)) ^ (a (e i) - 1) else 1) *
              (if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (hJd_ne i) h)) ^ (b (e i) - 1) else 1)) :=
        mul_le_mul hbd_m hprod_bd
          (Finset.prod_nonneg fun i _ ↦
            mul_nonneg (Real.rpow_nonneg (hu.1 i).1.le _) (Real.rpow_nonneg (sub_pos.mpr (hu.1 i).2).le _))
          (mul_nonneg (by positivity)
            (by by_cases hm : m ∉ J_m <;> simp [hm, Real.rpow_nonneg (hv_pos _).le _]))
    _ = C * ((if h : m ∉ J_m then (Φ_π n π Δ (maxIdx π J_m hJm_ne h)) ^ (-s) else 1) *
          ∏ i : Fin n,
            (if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (hJu_ne i) h)) ^ (a (e i) - 1) else 1) *
            (if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (hJd_ne i) h)) ^ (b (e i) - 1) else 1)) := by
        dsimp [C]; ring
    _ = C * ∏ k : Fin n, (Φ_π n π Δ k) ^ (w k) := by rw [hcomb]

private lemma measure_Δ_full_eq_zero {n : ℕ} {k₁ k₂ : Fin (n + 1)} (hne : k₁ ≠ k₂) :
    volume {Δ : Fin n → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂} = 0 := by
  cases n with
  | zero =>
    exfalso; exact hne (Fin.ext (by have := k₁.2; have := k₂.2; omega))
  | succ n' =>
    have h_diag_aux : ∀ (m₀ : Fin (n' + 1)) (c : (Fin n' → ℝ) → ℝ),
        Measurable c →
        volume {Δ : Fin (n' + 1) → ℝ | Δ m₀ = c (fun j ↦ Δ (m₀.succAbove j))} = 0 := by
      intro m₀ c hc
      let e_succ : (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin n' → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) m₀
      have he_succ : MeasurePreserving e_succ.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) m₀).symm
      let A : Set (ℝ × (Fin n' → ℝ)) := {p | p.1 = c p.2}
      have hA_meas : MeasurableSet A :=
        measurableSet_eq_fun measurable_fst (hc.comp measurable_snd)
      have hpre : e_succ.symm ⁻¹' {Δ : Fin (n' + 1) → ℝ | Δ m₀ = c (fun j ↦ Δ (m₀.succAbove j))} = A := by
        ext ⟨y, v⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, A, e_succ,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [← he_succ.measure_preimage, hpre, Measure.volume_eq_prod, Measure.prod_apply_symm hA_meas]
      · refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun v ↦ ?_)
        dsimp only
        have hsec : (fun x : ℝ ↦ (x, v)) ⁻¹' A = {c v} := by ext x; simp [A]
        rw [hsec, Real.volume_singleton, Pi.zero_apply]
      · exact (measurableSet_eq_fun (measurable_pi_apply m₀)
          (hc.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _))).nullMeasurableSet
    by_cases h1 : k₁.1 < n' + 1 <;> by_cases h2 : k₂.1 < n' + 1
    · let m₁ : Fin (n' + 1) := ⟨k₁.1, h1⟩
      let m₂ : Fin (n' + 1) := ⟨k₂.1, h2⟩
      have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin (n' + 1) → ℕ) h))
      obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hm_ne.symm
      have heq : {Δ : Fin (n' + 1) → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂} =
          {Δ : Fin (n' + 1) → ℝ | Δ m₁ = (fun v : Fin n' → ℝ ↦ v j₂) (fun j ↦ Δ (m₁.succAbove j))} := by
        ext Δ; dsimp [Δ_full]; simp only [h1, h2, ↓reduceDIte]; rw [hj₂]
      rw [heq]
      exact h_diag_aux m₁ (fun v ↦ v j₂) (measurable_pi_apply j₂)
    · let m₁ : Fin (n' + 1) := ⟨k₁.1, h1⟩
      have heq : {Δ : Fin (n' + 1) → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂} =
          {Δ : Fin (n' + 1) → ℝ |
            Δ m₁ = (fun v : Fin n' → ℝ ↦ (1 - ∑ j : Fin n', v j) / 2) (fun j ↦ Δ (m₁.succAbove j))} := by
        ext Δ; dsimp only [Δ_full]; simp only [Set.mem_ofPred_eq, h1, h2, ↓reduceDIte]
        have hsum : ∑ j : Fin (n' + 1), Δ j = Δ m₁ + ∑ j : Fin n', Δ (m₁.succAbove j) := by
          rw [← Fin.sum_univ_succAbove _ m₁]
        rw [hsum]; constructor <;> intro h <;> linarith
      rw [heq]
      exact h_diag_aux m₁ (fun v : Fin n' → ℝ ↦ (1 - ∑ j : Fin n', v j) / 2) (by measurability)
    · let m₂ : Fin (n' + 1) := ⟨k₂.1, h2⟩
      have heq : {Δ : Fin (n' + 1) → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂} =
          {Δ : Fin (n' + 1) → ℝ |
            Δ m₂ = (fun v : Fin n' → ℝ ↦ (1 - ∑ j : Fin n', v j) / 2) (fun j ↦ Δ (m₂.succAbove j))} := by
        ext Δ; dsimp only [Δ_full]; simp only [Set.mem_ofPred_eq, h1, h2, ↓reduceDIte]
        have hsum : ∑ j : Fin (n' + 1), Δ j = Δ m₂ + ∑ j : Fin n', Δ (m₂.succAbove j) := by
          rw [← Fin.sum_univ_succAbove _ m₂]
        rw [hsum]; constructor <;> intro h <;> linarith
      rw [heq]
      exact h_diag_aux m₂ (fun v : Fin n' → ℝ ↦ (1 - ∑ j : Fin n', v j) / 2) (by measurability)
    · exfalso
      have : k₁.1 = n' + 1 := by have := k₁.2; omega
      have : k₂.1 = n' + 1 := by have := k₂.2; omega
      exact hne (Fin.ext (by omega))

private lemma gapSimplex_integrable {P : Type*} [Fintype P] [PartialOrder P]
    {p q : P} (hpq : p < q) {s : ℝ} (hs : 0 ≤ s) {a b : P → ℝ}
    (hint_I : s < ((Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q).card : ℝ) - 1)
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
      (if p ∈ U ∧ q ∈ U then s else 0) < ∑ u ∈ U, a u)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
      (if p ∈ D ∧ q ∈ D then s else 0) < ∑ d ∈ D, b d)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j) :
    IntegrableOn
      (fun Δ : Fin (Fintype.card P) → ℝ ↦
        (toU (Fintype.card P) Δ (e.symm p) - toU (Fintype.card P) Δ (e.symm q)) ^ (-s) *
          ∏ i : Fin (Fintype.card P),
            (toU (Fintype.card P) Δ i) ^ (a (e i) - 1) *
            (1 - toU (Fintype.card P) Δ i) ^ (b (e i) - 1))
      (gapSimplex (Fintype.card P)) := by
  classical
  let n := Fintype.card P
  let Diag : Set (Fin n → ℝ) :=
    ⋃ (k₁ : Fin (n + 1)), ⋃ (k₂ : Fin (n + 1)), ⋃ (_ : k₁ ≠ k₂),
      {Δ : Fin n → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂}
  have hDiag_zero : volume Diag = 0 :=
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hne ↦
      measure_Δ_full_eq_zero hne
  have hsub : gapSimplex n ⊆ (⋃ π : Equiv.Perm (Fin (n + 1)), chamber n π) ∪ Diag := by
    intro Δ hΔ
    by_cases hdiag : ∃ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ ∧ Δ_full Δ k₁ = Δ_full Δ k₂
    · rcases hdiag with ⟨k₁, k₂, hne, heq⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr ⟨k₂, Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩)
    · push Not at hdiag
      left
      let π₀ := Tuple.sort (Δ_full Δ)
      refine Set.mem_iUnion.mpr ⟨π₀, hΔ, fun k₁ k₂ hk ↦ ?_⟩
      exact lt_of_le_of_ne (Tuple.monotone_sort (Δ_full Δ) hk.le)
        (hdiag (π₀ k₁) (π₀ k₂) (π₀.injective.ne hk.ne))
  refine (IntegrableOn.union ?_
    (by rw [IntegrableOn, Measure.restrict_eq_zero.mpr hDiag_zero]; exact integrable_zero_measure)).mono_set hsub
  rw [show (⋃ π : Equiv.Perm (Fin (n + 1)), chamber n π) =
      ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))), chamber n π by simp]
  exact integrableOn_finset_iUnion.mpr fun π _ ↦ chamber_integrable hpq hs hint_I ha hb e he π

private lemma sufficiency {P : Type*} [Fintype P] [PartialOrder P]
    {p q : P} (hpq : p < q) {s : ℝ} (hs : 0 ≤ s) {a b : P → ℝ}
    (hint_I : s < ((Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q).card : ℝ) - 1)
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
      (if p ∈ U ∧ q ∈ U then s else 0) < ∑ u ∈ U, a u)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
      (if p ∈ D ∧ q ∈ D then s else 0) < ∑ d ∈ D, b d) :
    IntegrableOn
      (fun t : P → ℝ ↦ (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (MultipleZeta.orderPolytope P) := by
  classical
  let n := Fintype.card P
  let GoodPerm := {e : Fin n ≃ P // ∀ i j : Fin n, e j < e i → i < j}
  let DiagP : Set (P → ℝ) :=
    ⋃ x : P, ⋃ y : P, ⋃ (_ : x ≠ y), {t : P → ℝ | t x = t y}
  have hDiagP_zero : volume DiagP = 0 :=
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hxy ↦
      MultipleZeta.measure_diag_eq_zero hxy
  let chamberP : GoodPerm → Set (P → ℝ) := fun ⟨e, _⟩ ↦
    {t : P → ℝ | (∀ x, t x ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ i j : Fin n, i < j → t (e i) < t (e j)}
  have hsub : MultipleZeta.orderPolytope P ⊆ (⋃ e : GoodPerm, chamberP e) ∪ DiagP := by
    intro t ht
    by_cases hdiag : ∃ x y : P, x ≠ y ∧ t x = t y
    · rcases hdiag with ⟨x, y, hxy, heq⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hxy, heq⟩⟩⟩)
    · push Not at hdiag
      left
      let e₀ := Fintype.equivFin P
      let π := Tuple.sort (t ∘ e₀.symm)
      let e' : Fin n ≃ P := π.trans e₀.symm
      have he' : ∀ i j : Fin n, e' j < e' i → i < j := fun i j hij ↦ by
        have ht_lt : t (e' i) < t (e' j) := ht.2 (e' i) (e' j) hij
        have ht_mono : Monotone (t ∘ e₀.symm ∘ π) := Tuple.monotone_sort (t ∘ e₀.symm)
        by_contra hji
        push Not at hji
        exact absurd (ht_mono hji) (not_le.mpr ht_lt)
      refine Set.mem_iUnion.mpr ⟨⟨e', he'⟩, ht.1, fun i j hij ↦ ?_⟩
      have ht_mono : Monotone (t ∘ e₀.symm ∘ π) := Tuple.monotone_sort (t ∘ e₀.symm)
      exact lt_of_le_of_ne (ht_mono hij.le) (hdiag (e' i) (e' j) (e'.injective.ne hij.ne))
  have hchamberP : ∀ e : GoodPerm,
      IntegrableOn
        (fun t : P → ℝ ↦ (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
        (chamberP e) := by
    rintro ⟨e, he⟩
    let Φ : (Fin n → ℝ) ≃ᵐ (P → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
    have hΦ_mp : MeasurePreserving Φ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
    rw [← hΦ_mp.integrableOn_comp_preimage Φ.measurableEmbedding]
    have hpre : Φ ⁻¹' chamberP ⟨e, he⟩ = simplex n := by
      ext u
      simp only [Set.mem_preimage, chamberP, simplex, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · have := h1 (e i)
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) ∈ _ at this
          rwa [Equiv.piCongrLeft_apply_apply] at this
        · have := h2 i j hij
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) <
            Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e j) at this
          rwa [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at this
      · rintro ⟨h1, h2⟩
        refine ⟨fun x ↦ ?_, fun i j hij ↦ ?_⟩
        · rw [← e.apply_symm_apply x]
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e (e.symm x)) ∈ _
          rw [Equiv.piCongrLeft_apply_apply]
          exact h1 (e.symm x)
        · change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) <
            Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e j)
          rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
          exact h2 hij
    rw [hpre]
    have hrew : (fun u : Fin n → ℝ ↦
        (Φ u p - Φ u q) ^ (-s) * ∏ x : P, (Φ u x) ^ (a x - 1) * (1 - Φ u x) ^ (b x - 1)) =
        fun u : Fin n → ℝ ↦
          (u (e.symm p) - u (e.symm q)) ^ (-s) *
            ∏ i : Fin n, (u i) ^ (a (e i) - 1) * (1 - u i) ^ (b (e i) - 1) := by
      ext u
      have hp' : Φ u p = u (e.symm p) := by
        conv_lhs => rw [← e.apply_symm_apply p]
        change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e (e.symm p)) = _
        rw [Equiv.piCongrLeft_apply_apply]
      have hq' : Φ u q = u (e.symm q) := by
        conv_lhs => rw [← e.apply_symm_apply q]
        change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e (e.symm q)) = _
        rw [Equiv.piCongrLeft_apply_apply]
      rw [hp', hq', ← e.prod_comp]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi' : Φ u (e i) = u i := by
        change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) = u i
        rw [Equiv.piCongrLeft_apply_apply]
      rw [hi']
    simp_rw [Function.comp_def]
    rw [hrew]
    have hgap := gapSimplex_integrable hpq hs hint_I ha hb e he
    have htoU := (toU_measurePreserving n).integrableOn_comp_preimage (toU n).measurableEmbedding
      (f := fun u : Fin n → ℝ ↦
        (u (e.symm p) - u (e.symm q)) ^ (-s) *
          ∏ i : Fin n, (u i) ^ (a (e i) - 1) * (1 - u i) ^ (b (e i) - 1))
      (s := simplex n)
    have hpre2 : toU n ⁻¹' simplex n = gapSimplex n := by
      ext Δ; exact toU_mem_simplex_iff
    rw [hpre2] at htoU
    exact htoU.mp hgap
  refine (IntegrableOn.union ?_
    (by rw [IntegrableOn, Measure.restrict_eq_zero.mpr hDiagP_zero]; exact integrable_zero_measure)).mono_set hsub
  rw [show (⋃ e : GoodPerm, chamberP e) =
      ⋃ e ∈ (Finset.univ : Finset GoodPerm), chamberP e by simp]
  exact integrableOn_finset_iUnion.mpr fun e _ ↦ hchamberP e

end Sufficiency

section MainTheorem

/-- **Exact Integrability Criterion for Poset Beta Integrals with a Coordinate-Difference Singularity.**
For a finite poset `P`, elements `p < q`, real exponent `s ≥ 0`, and weight functions `a, b : P → ℝ`,
the density `(t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)` is Lebesgue
integrable on `MultipleZeta.orderPolytope P` if and only if:
1. `s < |[p, q]| - 1`, where `[p, q] = {x ∈ P | p ≤ x ∧ x ≤ q}`;
2. for every nonempty upper set `U`, `∑ u ∈ U, a u > s * 1[{p, q} ⊆ U]`;
3. for every nonempty lower set `D`, `∑ d ∈ D, b d > s * 1[{p, q} ⊆ D]`. -/
theorem integrableOn_orderPolytope_with_difference_iff
    {P : Type*} [Fintype P] [PartialOrder P]
    {p q : P} (hpq : p < q) {s : ℝ} (hs : 0 ≤ s) (a b : P → ℝ) :
    IntegrableOn
      (fun t : P → ℝ ↦ (t p - t q) ^ (-s) * ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (MultipleZeta.orderPolytope P) ↔
      s < ((Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q).card : ℝ) - 1 ∧
      (∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
        (if p ∈ U ∧ q ∈ U then s else 0) < ∑ u ∈ U, a u) ∧
      (∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
        (if p ∈ D ∧ q ∈ D then s else 0) < ∑ d ∈ D, b d) := by
  constructor
  · intro hint
    exact ⟨necessity_interval hpq hs hint,
      fun U hUne hU ↦ necessity_upper hpq hs hint U hUne hU,
      fun D hDne hD ↦ necessity_lower hpq hs hint D hDne hD⟩
  · rintro ⟨hint_I, ha, hb⟩
    exact sufficiency hpq hs hint_I ha hb

end MainTheorem

section Examples

/-- Sharp example 1a: On the 3-element chain `0 < 1 < 2` with `a = b ≡ 1`, `s = 3/2` is integrable
(refuting a universal `s < 1` threshold). -/
example :
    IntegrableOn
      (fun t : Fin 3 → ℝ ↦
        (t 0 - t 2) ^ (-(3 / 2 : ℝ)) * ∏ x : Fin 3, (t x) ^ ((1 : ℝ) - 1) * (1 - t x) ^ ((1 : ℝ) - 1))
      (MultipleZeta.orderPolytope (Fin 3)) := by
  rw [integrableOn_orderPolytope_with_difference_iff (p := (0 : Fin 3)) (q := 2) (by decide) (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · have h_eq : ∀ {inst : DecidablePred (fun x : Fin 3 ↦ (0 : Fin 3) ≤ x ∧ x ≤ 2)},
        @Finset.filter (Fin 3) _ inst Finset.univ = Finset.univ := fun {inst} ↦ by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> simp [Fin.le_def]
    rw [h_eq]; simp; norm_num
  · intro U hUne hU
    have hcard : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hUne
    by_cases hpq : (0 : Fin 3) ∈ U ∧ (2 : Fin 3) ∈ U
    · simp only [hpq, and_self, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : (1 : Fin 3) ∈ U := hU (by decide : (0 : Fin 3) ≤ 1) hpq.1
      have hU_eq : U = Finset.univ := by
        ext x; fin_cases x <;> simp [hpq.1, h1, hpq.2]
      rw [hU_eq]; norm_num
    · simp only [hpq, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
  · intro D hDne hD
    have hcard : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hDne
    by_cases hpq : (0 : Fin 3) ∈ D ∧ (2 : Fin 3) ∈ D
    · simp only [hpq, and_self, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : (1 : Fin 3) ∈ D := hD (by decide : (1 : Fin 3) ≤ 2) hpq.2
      have hD_eq : D = Finset.univ := by
        ext x; fin_cases x <;> simp [hpq.1, h1, hpq.2]
      rw [hD_eq]; norm_num
    · simp only [hpq, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith

/-- Sharp example 1b: On the 3-element chain `0 < 1 < 2` with `a = b ≡ 1`, `s = 2` diverges. -/
example :
    ¬ IntegrableOn
      (fun t : Fin 3 → ℝ ↦
        (t 0 - t 2) ^ (-(2 : ℝ)) * ∏ x : Fin 3, (t x) ^ ((1 : ℝ) - 1) * (1 - t x) ^ ((1 : ℝ) - 1))
      (MultipleZeta.orderPolytope (Fin 3)) := by
  rw [integrableOn_orderPolytope_with_difference_iff (p := (0 : Fin 3)) (q := 2) (by decide) (by norm_num)]
  intro ⟨hI, _, _⟩
  have h_eq : ∀ {inst : DecidablePred (fun x : Fin 3 ↦ (0 : Fin 3) ≤ x ∧ x ≤ 2)},
      @Finset.filter (Fin 3) _ inst Finset.univ = Finset.univ := fun {inst} ↦ by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> simp [Fin.le_def]
  rw [h_eq] at hI
  simp at hI
  norm_num at hI

/-- Sharp example 2: On the 3-element chain `0 < 1 < 2` with `a ≡ 1/3, b ≡ 1`, the interior threshold
is still `2`, yet `s = 1` already diverges due to the upper-set condition on `U = Finset.univ`. -/
example :
    ¬ IntegrableOn
      (fun t : Fin 3 → ℝ ↦
        (t 0 - t 2) ^ (-(1 : ℝ)) * ∏ x : Fin 3, (t x) ^ ((1 / 3 : ℝ) - 1) * (1 - t x) ^ ((1 : ℝ) - 1))
      (MultipleZeta.orderPolytope (Fin 3)) := by
  rw [integrableOn_orderPolytope_with_difference_iff (p := (0 : Fin 3)) (q := 2) (by decide) (by norm_num)]
  intro ⟨_, hU, _⟩
  have h := hU Finset.univ Finset.univ_nonempty (fun _ _ _ _ ↦ Finset.mem_univ _)
  simp at h

end Examples

end PosetDifferenceIntegral

