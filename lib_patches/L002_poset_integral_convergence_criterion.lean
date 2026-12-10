import PaperLib.NumberTheory.MultipleZeta.PosetIntegral

/-!
# Exact Integrability Criterion for Real-Weighted Labeled Poset Integrals

We characterize the Lebesgue integrability of real-weighted Euler/Beta densities
`∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)` on `MultipleZeta.orderPolytope P`
for an arbitrary finite partially ordered set `P` and arbitrary real weight functions
`a b : P → ℝ`: integrability holds if and only if every nonempty upper set `U` satisfies
`0 < ∑ u ∈ U, a u` and every nonempty lower set `D` satisfies `0 < ∑ d ∈ D, b d`.
-/

open MeasureTheory Set BigOperators

namespace PosetIntegralCriterion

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
    {a b : P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (MultipleZeta.orderPolytope P))
    (U : Finset P) (hUne : U.Nonempty) (hU : IsUpperSet (U : Set P)) :
    0 < ∑ u ∈ U, a u := by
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
        have h1 : 0 < (1 / 2 : ℝ) ^ (n + 2) * α x :=
          mul_pos hpow_pos (by linarith [hα_gt x])
        have h2 : (1 / 2 : ℝ) ^ (n + 2) * β x < 1 := by
          nlinarith [hβ_lt x]
        exact ⟨h1.trans htx.1, htx.2.trans h2⟩
      · simp only [l, r, hx, ↓reduceIte] at htx
        exact ⟨(by linarith [hα_gt x] : (0 : ℝ) < α x).trans htx.1, htx.2.trans (hβ_lt x)⟩
    · have htx := ht x (Set.mem_univ x)
      have hty := ht y (Set.mem_univ y)
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        have hlt : (1 / 2 : ℝ) ^ (n + 2) * β x < (1 / 2 : ℝ) ^ (n + 2) * α y :=
          mul_lt_mul_of_pos_left (hβ_lt_α_of_lt hyx) hpow_pos
        exact htx.2.trans (hlt.trans hty.1)
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        have h1 : (1 / 2 : ℝ) ^ (n + 2) * β x < 1 / 4 := by
          calc (1 / 2 : ℝ) ^ (n + 2) * β x
              < (1 / 2 : ℝ) ^ (n + 2) * 1 := mul_lt_mul_of_pos_left (hβ_lt x) hpow_pos
            _ ≤ 1 / 4 := by linarith
        have h2 : 3 / 4 < α y := hα_gt y
        exact htx.2.trans (h1.trans (by linarith : (1 / 4 : ℝ) < 3 / 4) |>.trans h2 |>.trans hty.1)
      · exfalso
        exact hx (hU hyx.le hy)
      · simp only [l, r, hx, hy, ↓reduceIte] at htx hty
        exact htx.2.trans ((hβ_lt_α_of_lt hyx).trans hty.1)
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
  let F : (P → ℝ) → ℝ := fun t ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)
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
  have hF_ge : ∀ n, ∀ t ∈ S n,
      C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, (a u - 1)) ≤ ‖F t‖ := fun n t ht ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (n + 2)
          = (1 / 2 : ℝ) ^ n * (1 / 4) := by ring
        _ ≤ 1 * (1 / 4) := by gcongr; exact pow_le_one₀ (by positivity) (by norm_num)
        _ = 1 / 4 := one_mul _
    have hterm : ∀ x : P,
        c_x x * (if x ∈ U then ((1 / 2 : ℝ) ^ (n + 2)) ^ (a x - 1) else 1) ≤
          (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1) := fun x ↦ by
      have htx := ht x (Set.mem_univ x)
      by_cases hx : x ∈ U
      · simp only [l, r, hx, ↓reduceIte] at htx
        simp only [c_x, hx, ↓reduceIte]
        set p := (1 / 2 : ℝ) ^ (n + 2)
        have hdiv_mem : t x / p ∈ Set.Ioo (3 / 4 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rw [lt_div_iff₀ hpow_pos]
            calc (3 / 4 : ℝ) * p = p * (3 / 4) := mul_comm _ _
              _ < p * α x := mul_lt_mul_of_pos_left (hα_gt x) hpow_pos
              _ < t x := htx.1
          · rw [div_lt_one hpow_pos]
            exact htx.2.trans (mul_lt_of_lt_one_right hpow_pos (hβ_lt x))
        have h1 : min ((3 / 4 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) ≤ (t x / p) ^ (a x - 1) :=
          rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hdiv_mem
        have htx_pos : 0 < t x := (mul_pos hpow_pos (by linarith [hα_gt x])).trans htx.1
        have hsub_mem : 1 - t x ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
          have htx_lt : t x < 1 / 4 := htx.2.trans (by nlinarith [hβ_lt x])
          exact ⟨by linarith, by linarith⟩
        have h2 : min ((1 / 2 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) ≤ (1 - t x) ^ (b x - 1) :=
          rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hsub_mem
        have htx_eq : (t x) ^ (a x - 1) = (t x / p) ^ (a x - 1) * p ^ (a x - 1) := by
          rw [← Real.mul_rpow (div_nonneg htx_pos.le hpow_pos.le) hpow_pos.le,
            div_mul_cancel₀ _ hpow_pos.ne']
        rw [htx_eq]
        have h1' : min ((3 / 4 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
            min ((1 / 2 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) ≤
            (t x / p) ^ (a x - 1) * (1 - t x) ^ (b x - 1) :=
          mul_le_mul h1 h2 (rpow_pos_min_on_Ioo (by norm_num) (by norm_num)).le
            (Real.rpow_nonneg (by linarith [hdiv_mem.1]) _)
        calc min ((3 / 4 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
              min ((1 / 2 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) * p ^ (a x - 1)
            ≤ ((t x / p) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) * p ^ (a x - 1) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hpow_pos.le _)
          _ = (t x / p) ^ (a x - 1) * p ^ (a x - 1) * (1 - t x) ^ (b x - 1) := by ring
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
      Finset.prod_nonneg fun x _ ↦ by
        have htx := ht x (Set.mem_univ x)
        have hmem := hS_sub n ht
        exact mul_nonneg (Real.rpow_nonneg (hmem.1 x).1.le _)
          (Real.rpow_nonneg (sub_pos.mpr (hmem.1 x).2).le _)
    rw [Real.norm_of_nonneg hrhs_nonneg]
    refine le_trans ?_ hprod_ge
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hC_val_pos.le
    rw [← Finset.prod_filter (p := (· ∈ U)) (f := fun x ↦ ((1 / 2 : ℝ) ^ (n + 2)) ^ (a x - 1))]
    have hfilt : Finset.univ.filter (· ∈ U) = U := by ext x; simp
    rw [hfilt, Real.rpow_sum_of_pos hpow_pos]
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
    let M_n : ℝ := C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, (a u - 1))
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
    have hrpow_ge1 : 1 ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, a u) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpow_pos hpow_le1 hle
    have hprod_eq : M_n * (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ U.card) =
        C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, a u) := by
      dsimp [M_n]
      have hcard : ((1 / 2 : ℝ) ^ (n + 2)) ^ U.card =
          ((1 / 2 : ℝ) ^ (n + 2)) ^ (U.card : ℝ) := (Real.rpow_natCast _ _).symm
      rw [hcard]
      have hsum : (∑ u ∈ U, (a u - 1)) + (U.card : ℝ) = ∑ u ∈ U, a u := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_add_cancel]
      calc C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, (a u - 1)) *
            (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ (U.card : ℝ))
          = C_val * C_vol * (((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, (a u - 1)) *
              ((1 / 2 : ℝ) ^ (n + 2)) ^ (U.card : ℝ)) := by ring
        _ = C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ u ∈ U, a u) := by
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
    {a b : P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (MultipleZeta.orderPolytope P))
    (D : Finset P) (hDne : D.Nonempty) (hD : IsLowerSet (D : Set P)) :
    0 < ∑ d ∈ D, b d := by
  classical
  by_contra hle
  push Not at hle
  let N : ℝ := (Fintype.card P : ℝ) + 1
  have hN : 0 < N := by positivity
  -- Use α, β in (3/4, 1) for 1 - t x, ordered so that y < x implies 1 - t x < 1 - t y, i.e.
  -- 1 - t y < 1 - t x, wait: y < x means t x < t y, so 1 - t y < 1 - t x!
  -- Thus we use (posetRank x) in the opposite direction:
  -- α x = 1 - (N - posetRank x) / (4 * N) ∈ (3/4, 1), increasing with posetRank x!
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
  let F : (P → ℝ) → ℝ := fun t ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)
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
  have hF_ge : ∀ n, ∀ t ∈ S n,
      C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, (b d - 1)) ≤ ‖F t‖ := fun n t ht ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (n + 2)
          = (1 / 2 : ℝ) ^ n * (1 / 4) := by ring
        _ ≤ 1 * (1 / 4) := by gcongr; exact pow_le_one₀ (by positivity) (by norm_num)
        _ = 1 / 4 := one_mul _
    have hterm : ∀ x : P,
        c_x x * (if x ∈ D then ((1 / 2 : ℝ) ^ (n + 2)) ^ (b x - 1) else 1) ≤
          (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1) := fun x ↦ by
      have htx := ht x (Set.mem_univ x)
      by_cases hx : x ∈ D
      · simp only [l, r, hx, ↓reduceIte] at htx
        simp only [c_x, hx, ↓reduceIte]
        set p := (1 / 2 : ℝ) ^ (n + 2)
        have hsub_pos : 0 < 1 - t x := by linarith [htx.2, mul_pos hpow_pos (by linarith [hα_gt x] : 0 < α x)]
        have hdiv_mem : (1 - t x) / p ∈ Set.Ioo (3 / 4 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rw [lt_div_iff₀ hpow_pos]
            calc (3 / 4 : ℝ) * p = p * (3 / 4) := mul_comm _ _
              _ < p * α x := mul_lt_mul_of_pos_left (hα_gt x) hpow_pos
              _ < 1 - t x := by linarith [htx.2]
          · rw [div_lt_one hpow_pos]
            have h1 : 1 - t x < p * β x := by linarith [htx.1]
            exact h1.trans (mul_lt_of_lt_one_right hpow_pos (hβ_lt x))
        have h2 : min ((3 / 4 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) ≤ ((1 - t x) / p) ^ (b x - 1) :=
          rpow_ge_min_on_Ioo (by norm_num) (by norm_num) hdiv_mem
        have htx_mem : t x ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
          have h1 : 1 / 2 < t x := by nlinarith [htx.1, hβ_lt x]
          have h2 : t x < 1 := by linarith [htx.2, mul_pos hpow_pos (by linarith [hα_gt x] : 0 < α x)]
          exact ⟨h1, h2⟩
        have h1 : min ((1 / 2 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) ≤ (t x) ^ (a x - 1) :=
          rpow_ge_min_on_Ioo (by norm_num) (by norm_num) htx_mem
        have hsub_eq : (1 - t x) ^ (b x - 1) = ((1 - t x) / p) ^ (b x - 1) * p ^ (b x - 1) := by
          rw [← Real.mul_rpow (div_nonneg hsub_pos.le hpow_pos.le) hpow_pos.le,
            div_mul_cancel₀ _ hpow_pos.ne']
        rw [hsub_eq]
        have h1' : min ((1 / 2 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
            min ((3 / 4 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) ≤
            (t x) ^ (a x - 1) * ((1 - t x) / p) ^ (b x - 1) :=
          mul_le_mul h1 h2 (rpow_pos_min_on_Ioo (by norm_num) (by norm_num)).le
            (Real.rpow_nonneg (by linarith [htx_mem.1]) _)
        calc min ((1 / 2 : ℝ) ^ (a x - 1)) ((1 : ℝ) ^ (a x - 1)) *
              min ((3 / 4 : ℝ) ^ (b x - 1)) ((1 : ℝ) ^ (b x - 1)) * p ^ (b x - 1)
            ≤ ((t x) ^ (a x - 1) * ((1 - t x) / p) ^ (b x - 1)) * p ^ (b x - 1) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hpow_pos.le _)
          _ = (t x) ^ (a x - 1) * (((1 - t x) / p) ^ (b x - 1) * p ^ (b x - 1)) := by ring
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
      Finset.prod_nonneg fun x _ ↦ by
        have hmem := hS_sub n ht
        exact mul_nonneg (Real.rpow_nonneg (hmem.1 x).1.le _)
          (Real.rpow_nonneg (sub_pos.mpr (hmem.1 x).2).le _)
    rw [Real.norm_of_nonneg hrhs_nonneg]
    refine le_trans ?_ hprod_ge
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hC_val_pos.le
    rw [← Finset.prod_filter (p := (· ∈ D)) (f := fun x ↦ ((1 / 2 : ℝ) ^ (n + 2)) ^ (b x - 1))]
    have hfilt : Finset.univ.filter (· ∈ D) = D := by ext x; simp
    rw [hfilt, Real.rpow_sum_of_pos hpow_pos]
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
    let M_n : ℝ := C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, (b d - 1))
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
    have hrpow_ge1 : 1 ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, b d) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpow_pos hpow_le1 hle
    have hprod_eq : M_n * (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ D.card) =
        C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, b d) := by
      dsimp [M_n]
      have hcard : ((1 / 2 : ℝ) ^ (n + 2)) ^ D.card =
          ((1 / 2 : ℝ) ^ (n + 2)) ^ (D.card : ℝ) := (Real.rpow_natCast _ _).symm
      rw [hcard]
      have hsum : (∑ d ∈ D, (b d - 1)) + (D.card : ℝ) = ∑ d ∈ D, b d := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_add_cancel]
      calc C_val * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, (b d - 1)) *
            (C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ (D.card : ℝ))
          = C_val * C_vol * (((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, (b d - 1)) *
              ((1 / 2 : ℝ) ^ (n + 2)) ^ (D.card : ℝ)) := by ring
        _ = C_val * C_vol * ((1 / 2 : ℝ) ^ (n + 2)) ^ (∑ d ∈ D, b d) := by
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

private lemma integrableOn_univ_pi_Ioo_one_sub {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun v : ι → ℝ ↦ ∏ i : ι, (1 - v i) ^ (d - 1))
      (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1) := by
  let g : ι → ℝ → ℝ := fun _ r ↦ (1 - r) ^ (d - 1)
  have hg : ∀ i : ι, Integrable (g i) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun _ ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp <| by
      simpa only [sub_zero, sub_self] using
        (intervalIntegral.intervalIntegrable_rpow' (by linarith) (a := 0) (b := 1)).symm.comp_sub_left 1
  change IntegrableOn (fun v : ι → ℝ ↦ ∏ i : ι, g i (v i))
    (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1)
  unfold IntegrableOn
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod hg

private lemma integrableOn_simplex_one_sub {m : ℕ} {c : Fin m → ℝ}
    (hc : ∀ j : Fin m, 0 < ∑ i ∈ Finset.univ.filter (j ≤ ·), c i) :
    IntegrableOn (fun v : Fin m → ℝ ↦ ∏ i : Fin m, (1 - v i) ^ (c i - 1)) (simplex m) := by
  cases m with
  | zero =>
    have : IsFiniteMeasure (volume.restrict (simplex 0)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          (by rw [volume_pi, Measure.pi_univ]; norm_num)⟩
    exact Integrable.of_finite
  | succ m =>
    let S : Fin (m + 1) → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (j ≤ ·), c i
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty S
    have hδ : 0 < δ := by
      dsimp [δ]
      rw [Finset.lt_inf'_iff]
      exact fun j _ ↦ hc j
    let d : ℝ := δ / ((m + 1 : ℕ) : ℝ)
    have hd_pos : 0 < d := by positivity
    have hw : ∀ j : Fin (m + 1),
        0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), (c (Fin.rev i) - d) := fun j ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (· ≤ j)).card : ℝ) ≤ (m + 1 : ℕ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hmul : ((Finset.univ.filter (· ≤ j)).card : ℝ) * d ≤ ((m + 1 : ℕ) : ℝ) * d :=
        mul_le_mul_of_nonneg_right hcard hd_pos.le
      have hmd : ((m + 1 : ℕ) : ℝ) * d = δ := by
        dsimp [d]; field_simp
      have hsum_rev : ∑ i ∈ Finset.univ.filter (· ≤ j), c (Fin.rev i) = S (Fin.rev j) := by
        dsimp [S]
        refine Finset.sum_bij (fun i _ ↦ Fin.rev i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact Fin.rev_le_rev.mpr hi
        · intro i₁ _ i₂ _ h
          exact Fin.rev_injective h
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          refine ⟨Fin.rev l, ?_, Fin.rev_rev l⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.rev_le_rev.mp (by simpa using hl)
      have hδS : δ ≤ S (Fin.rev j) := Finset.inf'_le _ (Finset.mem_univ _)
      linarith
    have hcube : IntegrableOn (fun v : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (1 - v i) ^ (d - 1))
        (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioo (0 : ℝ) 1) :=
      integrableOn_univ_pi_Ioo_one_sub hd_pos
    have hdom : IntegrableOn (fun v : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (1 - v i) ^ (d - 1))
        (simplex (m + 1)) :=
      hcube.mono_set fun v hv i _ ↦ hv.1 i
    have hmeas : AEStronglyMeasurable
        (fun v : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (1 - v i) ^ (c i - 1))
        (volume.restrict (simplex (m + 1))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_simplex (m + 1))
      exact continuousOn_finsetProd Finset.univ fun i _ ↦
        (continuousOn_id.rpow_const fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne').comp
          (continuous_const.sub (continuous_apply i)).continuousOn
          fun v hv ↦ ⟨sub_pos.mpr (hv.1 i).2, sub_lt_self _ (hv.1 i).1⟩
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplex (m + 1))] with v hv
    have hv_sub : ∀ i, 0 < 1 - v i := fun i ↦ sub_pos.mpr (hv.1 i).2
    have hprod_nonneg : 0 ≤ ∏ i : Fin (m + 1), (1 - v i) ^ (c i - 1) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hv_sub i).le _
    rw [Real.norm_of_nonneg hprod_nonneg]
    let u : Fin (m + 1) → ℝ := fun i ↦ 1 - v (Fin.rev i)
    have hu_Ioo : ∀ i, 0 < u i ∧ u i < 1 := fun i ↦
      ⟨sub_pos.mpr (hv.1 _).2, sub_lt_self _ (hv.1 _).1⟩
    have hu_mono : StrictMono u := fun i₁ i₂ h ↦
      sub_lt_sub_left (hv.2 (Fin.rev_lt_rev.mpr h)) 1
    have hsplit : ∏ i : Fin (m + 1), (1 - v i) ^ (c i - 1) =
        (∏ i : Fin (m + 1), (1 - v i) ^ (d - 1)) * ∏ i : Fin (m + 1), (u i) ^ (c (Fin.rev i) - d) := by
      have hrev : ∏ i : Fin (m + 1), (u i) ^ (c (Fin.rev i) - d) =
          ∏ i : Fin (m + 1), (1 - v i) ^ (c i - d) := by
        refine Finset.prod_bij (fun i _ ↦ Fin.rev i) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.rev_injective h)
          (fun j _ ↦ ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩)
          (fun _ _ ↦ rfl)
      rw [hrev, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_add (hv_sub i)]
      congr 1; ring
    rw [hsplit]
    exact mul_le_of_le_one_right
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hv_sub i).le _)
      (abel_prod_le_one hu_Ioo hu_mono hw)

private def slice {P : Type*} [Fintype P] (e : Fin (Fintype.card P) ≃ P)
    (k : Fin (Fintype.card P + 1)) : Set (P → ℝ) :=
  {t | (∀ x, t x ∈ Set.Ioo (0 : ℝ) 1) ∧
       (∀ i j : Fin (Fintype.card P), i < j → t (e i) < t (e j)) ∧
       (∀ i : Fin (Fintype.card P), i.1 < k.1 → t (e i) < 1 / 2) ∧
       (∀ i : Fin (Fintype.card P), k.1 ≤ i.1 → 1 / 2 < t (e i))}

private lemma measurableSet_slice {P : Type*} [Fintype P] (e : Fin (Fintype.card P) ≃ P)
    (k : Fin (Fintype.card P + 1)) : MeasurableSet (slice e k) := by
  have heq : slice e k =
      (⋂ x : P, {t : P → ℝ | t x ∈ Set.Ioo (0 : ℝ) 1}) ∩
      (⋂ i : Fin (Fintype.card P), ⋂ j : Fin (Fintype.card P),
        {t : P → ℝ | i < j → t (e i) < t (e j)}) ∩
      (⋂ i : Fin (Fintype.card P), {t : P → ℝ | i.1 < k.1 → t (e i) < 1 / 2}) ∩
      (⋂ i : Fin (Fintype.card P), {t : P → ℝ | k.1 ≤ i.1 → 1 / 2 < t (e i)}) := by
    ext t
    simp only [slice, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_) ?_
  · exact MeasurableSet.iInter fun x ↦ measurableSet_Ioo.preimage (measurable_pi_apply x)
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i < j
    · simp only [hij, forall_const]
      exact (isOpen_lt (continuous_apply (e i)) (continuous_apply (e j))).measurableSet
    · simp only [hij, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]
  · refine MeasurableSet.iInter fun i ↦ ?_
    by_cases hi : i.1 < k.1
    · simp only [hi, forall_const]
      exact (isOpen_lt (continuous_apply (e i)) continuous_const).measurableSet
    · simp only [hi, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]
  · refine MeasurableSet.iInter fun i ↦ ?_
    by_cases hi : k.1 ≤ i.1
    · simp only [hi, forall_const]
      exact (isOpen_lt continuous_const (continuous_apply (e i))).measurableSet
    · simp only [hi, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

private lemma integrableOn_slice {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ}
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) → 0 < ∑ u ∈ U, a u)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) → 0 < ∑ d ∈ D, b d)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j)
    (k : Fin (Fintype.card P + 1)) :
    IntegrableOn (fun t : P → ℝ ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (slice e k) := by
  classical
  let n := Fintype.card P
  let k₀ := k.1
  let k₁ := n - k.1
  have hk_sum : k₀ + k₁ = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)
  let σ : Fin k₀ ⊕ Fin k₁ ≃ P :=
    { toFun := Sum.elim (fun i ↦ e ⟨i.1, by omega⟩) (fun j ↦ e ⟨k₀ + j.1, by omega⟩)
      invFun := fun x ↦
        let i := e.symm x
        if h : i.1 < k₀ then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k₀, by omega⟩
      left_inv := fun s ↦ by
        rcases s with i | j
        · simp only [Sum.elim_inl, Equiv.symm_apply_apply]
          simp [i.2]
        · simp only [Sum.elim_inr, Equiv.symm_apply_apply]
          have hnot : ¬ (k₀ + j.1 < k₀) := by omega
          simp [hnot]
      right_inv := fun x ↦ by
        dsimp
        split_ifs with h
        · simp
        · have : k₀ + ((e.symm x).1 - k₀) = (e.symm x).1 := by omega
          simp [this] }
  let e_sum : (Fin k₀ ⊕ Fin k₁ → ℝ) ≃ᵐ (P → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ
  let e_split : (Fin k₀ ⊕ Fin k₁ → ℝ) ≃ᵐ (Fin k₀ → ℝ) × (Fin k₁ → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k₀ ⊕ Fin k₁ ↦ ℝ)
  let Φ : (Fin k₀ → ℝ) × (Fin k₁ → ℝ) ≃ᵐ (P → ℝ) := e_split.symm.trans e_sum
  have he_sum : MeasurePreserving e_sum volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ
  have he_split : MeasurePreserving e_split.symm volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k₀ ⊕ Fin k₁ ↦ ℝ)).symm
  have hΦ : MeasurePreserving Φ volume volume := he_sum.comp he_split
  rw [← hΦ.integrableOn_comp_preimage Φ.measurableEmbedding]
  have hΦ_inl : ∀ (p : (Fin k₀ → ℝ) × (Fin k₁ → ℝ)) (i : Fin k₀),
      Φ p (e ⟨i.1, by omega⟩) = p.1 i := fun p i ↦ by
    have : e ⟨i.1, by omega⟩ = σ (Sum.inl i) := rfl
    rw [this]
    change Equiv.piCongrLeft (fun _ ↦ ℝ) σ (e_split.symm p) (σ (Sum.inl i)) = p.1 i
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hΦ_inr : ∀ (p : (Fin k₀ → ℝ) × (Fin k₁ → ℝ)) (j : Fin k₁),
      Φ p (e ⟨k₀ + j.1, by omega⟩) = p.2 j := fun p j ↦ by
    have : e ⟨k₀ + j.1, by omega⟩ = σ (Sum.inr j) := rfl
    rw [this]
    change Equiv.piCongrLeft (fun _ ↦ ℝ) σ (e_split.symm p) (σ (Sum.inr j)) = p.2 j
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hsub : Φ ⁻¹' (slice e k) ⊆ simplex k₀ ×ˢ simplex k₁ := fun p hp ↦ by
    rcases hp with ⟨hIoo, hmono, _, _⟩
    refine ⟨⟨fun i ↦ ?_, fun i₁ i₂ h ↦ ?_⟩, ⟨fun j ↦ ?_, fun j₁ j₂ h ↦ ?_⟩⟩
    · rw [← hΦ_inl p i]; exact hIoo _
    · rw [← hΦ_inl p i₁, ← hΦ_inl p i₂]; exact hmono _ _ h
    · rw [← hΦ_inr p j]; exact hIoo _
    · rw [← hΦ_inr p j₁, ← hΦ_inr p j₂]
      exact hmono _ _ (Fin.mk_lt_mk.mpr (by omega))
  let a₀ : Fin k₀ → ℝ := fun i ↦ a (e ⟨i.1, by omega⟩)
  let b₁ : Fin k₁ → ℝ := fun j ↦ b (e ⟨k₀ + j.1, by omega⟩)
  have ha₀ : ∀ j : Fin k₀, 0 < ∑ i ∈ Finset.univ.filter (· ≤ j), a₀ i := fun j ↦ by
    let U : Finset P := (Finset.univ.filter (· ≤ j)).map
      ⟨fun i : Fin k₀ ↦ e ⟨i.1, by omega⟩, fun i₁ i₂ h ↦ by
        have := e.injective h
        exact Fin.ext (by simpa [Fin.ext_iff] using this)⟩
    have hUne : U.Nonempty := ⟨e ⟨j.1, by omega⟩, Finset.mem_map.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
    have hU : IsUpperSet (U : Set P) := by
      intro x y hxy hx
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, U] at hx ⊢
      rcases hx with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · let iy := e.symm y
        have hlt' : e ⟨i.1, by omega⟩ < y := hlt
        have hlt_idx : iy < ⟨i.1, by omega⟩ := by
          apply he
          simpa [iy] using hlt'
        have hiy_lt : iy.1 < k₀ := lt_of_lt_of_le hlt_idx (Nat.le_of_lt i.2)
        refine ⟨⟨iy.1, hiy_lt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi ⊢
          exact le_trans (Nat.le_of_lt hlt_idx) hi
        · change e ⟨iy.1, by omega⟩ = y
          rw [show (⟨iy.1, by omega⟩ : Fin n) = iy from Fin.ext rfl]
          exact e.apply_symm_apply y
    have hsum_eq : ∑ i ∈ Finset.univ.filter (· ≤ j), a₀ i = ∑ u ∈ U, a u := by
      dsimp [U]
      rw [Finset.sum_map]
      rfl
    rw [hsum_eq]
    exact ha U hUne hU
  have hb₁ : ∀ j : Fin k₁, 0 < ∑ i ∈ Finset.univ.filter (j ≤ ·), b₁ i := fun j ↦ by
    let D : Finset P := (Finset.univ.filter (j ≤ ·)).map
      ⟨fun i : Fin k₁ ↦ e ⟨k₀ + i.1, by omega⟩, fun i₁ i₂ h ↦ by
        have := e.injective h
        have : k₀ + i₁.1 = k₀ + i₂.1 := by simpa [Fin.ext_iff] using this
        exact Fin.ext (by omega)⟩
    have hDne : D.Nonempty := ⟨e ⟨k₀ + j.1, by omega⟩, Finset.mem_map.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
    have hD : IsLowerSet (D : Set P) := by
      intro x y hxy hx
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, D] at hx ⊢
      rcases hx with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · let iy := e.symm y
        have hlt' : y < e ⟨k₀ + i.1, by omega⟩ := hlt
        have hlt_idx : (⟨k₀ + i.1, by omega⟩ : Fin n) < iy := by
          apply he
          simpa [iy] using hlt'
        have hiy_ge : k₀ ≤ iy.1 := by
          have : k₀ + i.1 < iy.1 := hlt_idx
          omega
        refine ⟨⟨iy.1 - k₀, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi ⊢
          have : k₀ + i.1 < iy.1 := hlt_idx
          omega
        · change e ⟨k₀ + (iy.1 - k₀), by omega⟩ = y
          rw [show (⟨k₀ + (iy.1 - k₀), by omega⟩ : Fin n) = iy from Fin.ext (by dsimp; omega)]
          exact e.apply_symm_apply y
    have hsum_eq : ∑ i ∈ Finset.univ.filter (j ≤ ·), b₁ i = ∑ d ∈ D, b d := by
      dsimp [D]
      rw [Finset.sum_map]
      rfl
    rw [hsum_eq]
    exact hb D hDne hD
  let M₀ : ℝ := ∏ i : Fin k₀, max ((1 / 2 : ℝ) ^ (b (e ⟨i.1, by omega⟩) - 1)) 1
  let M₁ : ℝ := ∏ j : Fin k₁, max ((1 / 2 : ℝ) ^ (a (e ⟨k₀ + j.1, by omega⟩) - 1)) 1
  have hM₀_pos : 0 < M₀ := Finset.prod_pos fun _ _ ↦ lt_max_of_lt_right one_pos
  have hM₁_pos : 0 < M₁ := Finset.prod_pos fun _ _ ↦ lt_max_of_lt_right one_pos
  have hprod_int : IntegrableOn
      (fun p : (Fin k₀ → ℝ) × (Fin k₁ → ℝ) ↦
        (M₀ * M₁) * ((∏ i : Fin k₀, (p.1 i) ^ (a₀ i - 1)) *
          (∏ j : Fin k₁, (1 - p.2 j) ^ (b₁ j - 1))))
      (simplex k₀ ×ˢ simplex k₁) := by
    have h1 := integrableOn_simplex ha₀
    have h2 := integrableOn_simplex_one_sub hb₁
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h1.mul_prod h2 |>.const_mul (M₀ * M₁)
  have hdom : IntegrableOn _ (Φ ⁻¹' (slice e k)) := hprod_int.mono_set hsub
  have hmeas_pre : MeasurableSet (Φ ⁻¹' (slice e k)) :=
    Φ.measurable (measurableSet_slice e k)
  have hmeas_f : AEStronglyMeasurable
      (fun p : (Fin k₀ → ℝ) × (Fin k₁ → ℝ) ↦
        ∏ x : P, (Φ p x) ^ (a x - 1) * (1 - Φ p x) ^ (b x - 1))
      (volume.restrict (Φ ⁻¹' (slice e k))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hmeas_pre
    refine continuousOn_finsetProd Finset.univ fun x _ ↦ ?_
    have hΦ_cont : Continuous (fun p : (Fin k₀ → ℝ) × (Fin k₁ → ℝ) ↦ Φ p x) := by
      rcases hs : σ.symm x with i | j
      · have : (fun p : (Fin k₀ → ℝ) × (Fin k₁ → ℝ) ↦ Φ p x) = fun p ↦ p.1 i := by
          ext p
          have hx : x = σ (Sum.inl i) := (Equiv.symm_apply_eq σ).mp hs
          rw [hx]
          change Equiv.piCongrLeft (fun _ ↦ ℝ) σ (e_split.symm p) (σ (Sum.inl i)) = p.1 i
          rw [Equiv.piCongrLeft_apply_apply]
          rfl
        rw [this]
        exact (continuous_apply i).comp continuous_fst
      · have : (fun p : (Fin k₀ → ℝ) × (Fin k₁ → ℝ) ↦ Φ p x) = fun p ↦ p.2 j := by
          ext p
          have hx : x = σ (Sum.inr j) := (Equiv.symm_apply_eq σ).mp hs
          rw [hx]
          change Equiv.piCongrLeft (fun _ ↦ ℝ) σ (e_split.symm p) (σ (Sum.inr j)) = p.2 j
          rw [Equiv.piCongrLeft_apply_apply]
          rfl
        rw [this]
        exact (continuous_apply j).comp continuous_snd
    exact (continuousOn_id.rpow_const fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne').comp
        hΦ_cont.continuousOn (fun p (hp : p ∈ Φ ⁻¹' slice e k) ↦ hp.1 x) |>.mul
      ((continuousOn_id.rpow_const fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne').comp
        (continuous_const.sub hΦ_cont).continuousOn
        (fun p (hp : p ∈ Φ ⁻¹' slice e k) ↦ ⟨sub_pos.mpr (hp.1 x).2, sub_lt_self _ (hp.1 x).1⟩))
  refine hdom.mono' hmeas_f ?_
  filter_upwards [ae_restrict_mem hmeas_pre] with p hp
  have hp_mem : Φ p ∈ slice e k := hp
  have hprod_nonneg : 0 ≤ ∏ x : P, (Φ p x) ^ (a x - 1) * (1 - Φ p x) ^ (b x - 1) :=
    Finset.prod_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (hp_mem.1 x).1.le _)
        (Real.rpow_nonneg (sub_pos.mpr (hp_mem.1 x).2).le _)
  change ‖∏ x : P, (Φ p x) ^ (a x - 1) * (1 - Φ p x) ^ (b x - 1)‖ ≤ _
  rw [Real.norm_of_nonneg hprod_nonneg]
  rw [← σ.prod_comp, Fintype.prod_sum_type]
  have hleft : ∏ i : Fin k₀, (Φ p (σ (Sum.inl i))) ^ (a (σ (Sum.inl i)) - 1) *
        (1 - Φ p (σ (Sum.inl i))) ^ (b (σ (Sum.inl i)) - 1) ≤
      M₀ * ∏ i : Fin k₀, (p.1 i) ^ (a₀ i - 1) := by
    have hrew : ∀ i : Fin k₀, Φ p (σ (Sum.inl i)) = p.1 i := fun i ↦ hΦ_inl p i
    simp_rw [hrew]
    rw [Finset.prod_mul_distrib, mul_comm M₀]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
      Real.rpow_nonneg ((hsub hp).1.1 i).1.le _)
    refine Finset.prod_le_prod₀ (fun i _ ↦
      Real.rpow_nonneg (sub_pos.mpr ((hsub hp).1.1 i).2).le _) fun i _ ↦ ?_
    have hlt_half : Φ p (e ⟨i.1, by omega⟩) < 1 / 2 := hp_mem.2.2.1 ⟨i.1, by omega⟩ i.2
    rw [hΦ_inl p i] at hlt_half
    have hsub_gt : 1 / 2 < 1 - p.1 i := by linarith
    have hsub_lt : 1 - p.1 i < 1 := by linarith [((hsub hp).1.1 i).1]
    by_cases hexp : 0 ≤ b (e ⟨i.1, by omega⟩) - 1
    · exact (Real.rpow_le_rpow (by linarith) hsub_lt.le hexp).trans
        (by rw [Real.one_rpow]; exact le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hsub_gt.le (le_of_not_ge hexp)).trans
        (le_max_left _ _)
  have hright : ∏ j : Fin k₁, (Φ p (σ (Sum.inr j))) ^ (a (σ (Sum.inr j)) - 1) *
        (1 - Φ p (σ (Sum.inr j))) ^ (b (σ (Sum.inr j)) - 1) ≤
      M₁ * ∏ j : Fin k₁, (1 - p.2 j) ^ (b₁ j - 1) := by
    have hrew : ∀ j : Fin k₁, Φ p (σ (Sum.inr j)) = p.2 j := fun j ↦ hΦ_inr p j
    simp_rw [hrew]
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ ↦
      Real.rpow_nonneg (sub_pos.mpr ((hsub hp).2.1 j).2).le _)
    refine Finset.prod_le_prod₀ (fun j _ ↦
      Real.rpow_nonneg ((hsub hp).2.1 j).1.le _) fun j _ ↦ ?_
    have hgt_half : 1 / 2 < Φ p (e ⟨k₀ + j.1, by omega⟩) :=
      hp_mem.2.2.2 ⟨k₀ + j.1, by omega⟩ (Nat.le_add_right k₀ j.1)
    rw [hΦ_inr p j] at hgt_half
    have hlt_one : p.2 j < 1 := ((hsub hp).2.1 j).2
    by_cases hexp : 0 ≤ a (e ⟨k₀ + j.1, by omega⟩) - 1
    · exact (Real.rpow_le_rpow (by linarith) hlt_one.le hexp).trans
        (by rw [Real.one_rpow]; exact le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hgt_half.le (le_of_not_ge hexp)).trans
        (le_max_left _ _)
  calc (∏ i : Fin k₀, _) * (∏ j : Fin k₁, _)
      ≤ (M₀ * ∏ i : Fin k₀, (p.1 i) ^ (a₀ i - 1)) * (M₁ * ∏ j : Fin k₁, (1 - p.2 j) ^ (b₁ j - 1)) :=
        mul_le_mul hleft hright
          (Finset.prod_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hp_mem.1 _).1.le _)
            (Real.rpow_nonneg (sub_pos.mpr (hp_mem.1 _).2).le _))
          (mul_nonneg hM₀_pos.le (Finset.prod_nonneg fun i _ ↦
            Real.rpow_nonneg ((hsub hp).1.1 i).1.le _))
    _ = (M₀ * M₁) * ((∏ i : Fin k₀, (p.1 i) ^ (a₀ i - 1)) *
          (∏ j : Fin k₁, (1 - p.2 j) ^ (b₁ j - 1))) := by ring

private lemma measure_half_hyperplane_eq_zero {P : Type*} [Fintype P] (x : P) :
    volume {t : P → ℝ | (∀ y, t y ∈ Set.Ioo (0 : ℝ) 1) ∧ t x = 1 / 2} = 0 := by
  classical
  let s : P → Set ℝ := fun y ↦ if y = x then {1 / 2} else Set.Ioo (0 : ℝ) 1
  have hsub : {t : P → ℝ | (∀ y, t y ∈ Set.Ioo (0 : ℝ) 1) ∧ t x = 1 / 2} ⊆ Set.univ.pi s := by
    intro t ht y _
    dsimp [s]
    split_ifs with hy
    · subst hy; exact ht.2
    · exact ht.1 y
  refine measure_mono_null hsub ?_
  rw [volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
  simp [s]

private lemma sufficiency {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ}
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) → 0 < ∑ u ∈ U, a u)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) → 0 < ∑ d ∈ D, b d) :
    IntegrableOn (fun t : P → ℝ ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
      (MultipleZeta.orderPolytope P) := by
  classical
  let n := Fintype.card P
  let GoodPerm := {e : Fin n ≃ P // ∀ i j : Fin n, e j < e i → i < j}
  let T : Set (P → ℝ) :=
    ⋃ (e : GoodPerm) (k : Fin (n + 1)), slice e.1 k
  let Z : Set (P → ℝ) :=
    (⋃ p : {p : P × P // p.1 ≠ p.2}, {t : P → ℝ | t p.1.1 = t p.1.2}) ∪
    (⋃ x : P, {t : P → ℝ | (∀ y, t y ∈ Set.Ioo (0 : ℝ) 1) ∧ t x = 1 / 2})
  have hZ : volume Z = 0 := by
    refine measure_union_null (measure_iUnion_null fun p ↦ ?_) (measure_iUnion_null fun x ↦ ?_)
    · exact MultipleZeta.measure_diag_eq_zero p.2
    · exact measure_half_hyperplane_eq_zero x
  have hcover : MultipleZeta.orderPolytope P ⊆ T ∪ Z := fun t ht ↦ by
    by_cases hdiag : ∃ x y : P, x ≠ y ∧ t x = t y
    · rcases hdiag with ⟨x, y, hxy, heq⟩
      exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨(x, y), hxy⟩, heq⟩))
    · by_cases hhalf : ∃ x : P, t x = 1 / 2
      · rcases hhalf with ⟨x, hx⟩
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨x, ht.1, hx⟩))
      · push Not at hdiag hhalf
        left
        have ht_inj : Function.Injective t := fun x y heq ↦ by
          by_contra hne
          exact hdiag x y hne heq
        let imgs : Finset ℝ := Finset.univ.image t
        have hcard : imgs.card = n := Finset.card_image_of_injective Finset.univ ht_inj
        let g : Fin n ≃o imgs := imgs.orderIsoOfFin hcard
        let e_inv : P → Fin n := fun x ↦
          g.symm ⟨t x, Finset.mem_image_of_mem t (Finset.mem_univ x)⟩
        have he_inj : Function.Injective e_inv := fun x y hxy ↦ by
          have h1 := congrArg (fun i ↦ (g i).1) hxy
          dsimp [e_inv] at h1
          simp only [OrderIso.apply_symm_apply] at h1
          exact ht_inj h1
        have he_bij : Function.Bijective e_inv :=
          (Fintype.bijective_iff_injective_and_card e_inv).mpr ⟨he_inj, by simp [n]⟩
        let e : Fin n ≃ P := (Equiv.ofBijective e_inv he_bij).symm
        have he_eval : ∀ i : Fin n, t (e i) = (g i).1 := fun i ↦ by
          have h1 : e_inv (e i) = i := (Equiv.ofBijective e_inv he_bij).right_inv i
          have h2 := congrArg (fun j ↦ (g j).1) h1
          simpa [e_inv] using h2
        have he_ord : ∀ i j : Fin n, e j < e i → i < j := fun i j hij ↦ by
          have hlt : t (e i) < t (e j) := ht.2 (e i) (e j) hij
          rw [he_eval i, he_eval j] at hlt
          exact g.strictMono.lt_iff_lt.mp hlt
        let below : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ t (e i) < 1 / 2
        let k : Fin (n + 1) := ⟨below.card, Nat.lt_succ_of_le (by
          simpa [n] using Finset.card_le_univ below)⟩
        refine Set.mem_iUnion.mpr ⟨⟨e, he_ord⟩, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
        refine ⟨ht.1, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rw [he_eval i, he_eval j]
          exact g.strictMono hij
        · by_contra hge
          push Not at hge
          have hgt : 1 / 2 < t (e i) := lt_of_le_of_ne hge (hhalf (e i)).symm
          have hbelow_sub : below ⊆ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) := by
            intro j hj
            simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hj_lt : t (e j) < t (e i) := hj.trans hgt
            rw [he_eval j, he_eval i] at hj_lt
            exact g.strictMono.lt_iff_lt.mp hj_lt
          have hcard_le := Finset.card_le_card hbelow_sub
          have hcard_eq : (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1)).card = i.1 := by
            have : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) = Finset.Iio i := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
              rfl
            rw [this, Fin.card_Iio]
          have hk_val : k.1 = below.card := rfl
          have hi' : i.1 < below.card := hk_val ▸ hi
          omega
        · by_contra hle
          push Not at hle
          have hlt_half : t (e i) < 1 / 2 := lt_of_le_of_ne hle (hhalf (e i))
          have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) ⊆ below := by
            intro j hj
            simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases eq_or_lt_of_le hj with hji | hji
            · have : j = i := Fin.ext hji
              subst this; exact hlt_half
            · have hlt : t (e j) < t (e i) := by
                rw [he_eval j, he_eval i]
                exact g.strictMono (Fin.mk_lt_mk.mpr hji)
              exact hlt.trans hlt_half
          have hcard_le := Finset.card_le_card hsub
          have hcard_eq : (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1)).card = i.1 + 1 := by
            have : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) = Finset.Iic i := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
              rfl
            rw [this, Fin.card_Iic]
          have hk_val : k.1 = below.card := rfl
          have hi' : below.card ≤ i.1 := hk_val ▸ hi
          omega
  have hT_int : IntegrableOn
      (fun t : P → ℝ ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) T := by
    rw [show T = ⋃ e ∈ (Finset.univ : Finset GoodPerm),
        ⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), slice e.1 k from by
      ext t; simp [T]]
    exact integrableOn_finset_iUnion.mpr fun e _ ↦
      integrableOn_finset_iUnion.mpr fun k _ ↦ integrableOn_slice ha hb e.1 e.2 k
  have hZ_int : IntegrableOn
      (fun t : P → ℝ ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) Z := by
    simp [IntegrableOn, Measure.restrict_eq_zero.mpr hZ]
  exact (hT_int.union hZ_int).mono_set hcover

end Sufficiency

/-- **Exact Integrability Criterion for Real-Weighted Labeled Poset Integrals**:
on any finite partially ordered set `P` with arbitrary real weights `a b : P → ℝ`, the density
`∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)` is Lebesgue integrable on
`MultipleZeta.orderPolytope P` if and only if every nonempty upper set `U` has strictly
positive `a`-weight sum `0 < ∑ u ∈ U, a u` and every nonempty lower set `D` has strictly
positive `b`-weight sum `0 < ∑ d ∈ D, b d`. -/
theorem integrableOn_rpow_orderPolytope_iff {P : Type*} [Fintype P] [PartialOrder P]
    (a b : P → ℝ) :
    IntegrableOn (fun t : P → ℝ ↦ ∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1))
        (MultipleZeta.orderPolytope P) ↔
      (∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) → 0 < ∑ u ∈ U, a u) ∧
      (∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) → 0 < ∑ d ∈ D, b d) :=
  ⟨fun h ↦ ⟨fun U hUne hU ↦ necessity_upper h U hUne hU,
            fun D hDne hD ↦ necessity_lower h D hDne hD⟩,
   fun ⟨ha, hb⟩ ↦ sufficiency ha hb⟩

end PosetIntegralCriterion

section Examples

open MeasureTheory

/-- Three-element V-poset (`p, q` incomparable, `p < m`, `q < m`). -/
private inductive VPoset
  | p | q | m
  deriving DecidableEq

private instance : Fintype VPoset where
  elems := {.p, .q, .m}
  complete x := by cases x <;> simp

private instance : PartialOrder VPoset where
  le x y := x = y ∨ ((x = .p ∨ x = .q) ∧ y = .m)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, rfl⟩
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inr ⟨hx, rfl⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨hx, rfl⟩
    · rfl
    · rcases hyx with h | ⟨hy, h⟩
      · exact h.symm
      · rcases hx with rfl | rfl <;> simp at h

private def vWeight (c : ℝ) : VPoset → ℝ
  | .p => -1
  | .q => -1
  | .m => c

/-- **Sharp Divergence Witness**: on the V-poset (`p, q < m` with `p, q` incomparable) and
`b ≡ 1`, `a m = 2`, `a p = -1`, `a q = -1`, every principal upper set (`{m}`, `{p, m}`, `{q, m}`)
has strictly positive weight sum, yet the full upper set `{p, q, m}` has weight sum `0`, so the
integral diverges. -/
example :
    ¬ IntegrableOn
      (fun t : VPoset → ℝ ↦
        ∏ x : VPoset, (t x) ^ (vWeight 2 x - 1) * (1 - t x) ^ ((1 : ℝ) - 1))
      (MultipleZeta.orderPolytope VPoset) := by
  rw [show (fun t : VPoset → ℝ ↦
        ∏ x : VPoset, (t x) ^ (vWeight 2 x - 1) * (1 - t x) ^ ((1 : ℝ) - 1)) =
      (fun t : VPoset → ℝ ↦ ∏ x : VPoset, (t x) ^ (vWeight 2 x - 1) *
        (1 - t x) ^ ((fun _ : VPoset ↦ (1 : ℝ)) x - 1)) from rfl]
  rw [PosetIntegralCriterion.integrableOn_rpow_orderPolytope_iff]
  rintro ⟨ha, _⟩
  have hU : IsUpperSet ((Finset.univ : Finset VPoset) : Set VPoset) := by
    intro x y _ _; simp
  have hpos := ha Finset.univ ⟨.m, Finset.mem_univ _⟩ hU
  have hsum : ∑ u : VPoset, vWeight 2 u = 0 := by
    have h1 : (Finset.univ : Finset VPoset) = {.p, .q, .m} := rfl
    rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [vWeight]
  linarith

/-- **Sharp Convergence Witness**: increasing `a m` from `2` to `2 + ε` (`0 < ε`) on the same
V-poset makes every nonempty upper set strictly positive, restoring Lebesgue integrability. -/
example {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun t : VPoset → ℝ ↦
        ∏ x : VPoset, (t x) ^ (vWeight (2 + ε) x - 1) * (1 - t x) ^ ((1 : ℝ) - 1))
      (MultipleZeta.orderPolytope VPoset) := by
  rw [show (fun t : VPoset → ℝ ↦
        ∏ x : VPoset, (t x) ^ (vWeight (2 + ε) x - 1) * (1 - t x) ^ ((1 : ℝ) - 1)) =
      (fun t : VPoset → ℝ ↦ ∏ x : VPoset, (t x) ^ (vWeight (2 + ε) x - 1) *
        (1 - t x) ^ ((fun _ : VPoset ↦ (1 : ℝ)) x - 1)) from rfl]
  rw [PosetIntegralCriterion.integrableOn_rpow_orderPolytope_iff]
  refine ⟨fun U hUne hU ↦ ?_, fun D hDne _ ↦ ?_⟩
  · have hm : VPoset.m ∈ U := by
      obtain ⟨u, hu⟩ := hUne
      exact hU (show u ≤ VPoset.m by cases u <;> simp [LE.le]) hu
    have hsum : ∑ u ∈ U, vWeight (2 + ε) u =
        vWeight (2 + ε) .m + (if VPoset.p ∈ U then vWeight (2 + ε) .p else 0) +
          (if VPoset.q ∈ U then vWeight (2 + ε) .q else 0) := by
      have h1 : ∑ u ∈ U, vWeight (2 + ε) u =
          ∑ u : VPoset, if u ∈ U then vWeight (2 + ε) u else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp
      rw [h1]
      have h2 : (Finset.univ : Finset VPoset) = {.p, .q, .m} := rfl
      rw [h2]
      simp only [Finset.sum_insert (by decide : VPoset.p ∉ ({.q, .m} : Finset VPoset)),
        Finset.sum_insert (by decide : VPoset.q ∉ ({.m} : Finset VPoset)),
        Finset.sum_singleton, hm, ↓reduceIte]
      ring
    rw [hsum]
    dsimp [vWeight]
    split_ifs <;> linarith
  · have : ∑ d ∈ D, (1 : ℝ) = (D.card : ℝ) := by simp
    rw [this]
    exact Nat.cast_pos.mpr hDne.card_pos

end Examples
