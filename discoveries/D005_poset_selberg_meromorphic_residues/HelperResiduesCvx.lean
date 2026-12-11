import HelperResiduesBase

/-!
# Order-Convex Collision Wall Residue Factorization (Theorem 3c)

Proves the exact operadic residue factorization on every order-convex collision wall
`L_K^cvx = 0` (`K ∈ cvxWalls P`, i.e. `Set.OrdConnected K` and `2 ≤ K.card`):

`lim_{z → 0, z ≠ 0} L_K^cvx(p₀ + z v) * I_P^ext(p₀ + z v) =`
`  I_{P / K}^ℂ(a_{P/K}, b_{P/K}, c_{P/K}) * ∑_{(m, M) ∈ min(K) × max(K), m ≠ M} I_{K \ {m, M}}^ℂ(a_0^{(K, M)}, b_0^{(K, m)}, c_0)`.
-/

open MeasureTheory Complex Real Filter Topology Set PosetSelbergCartesian PosetSelbergHelper
open scoped BigOperators Classical Pointwise

namespace PosetSelbergMeromorphic

section CvxWallResidue

private lemma cpow_sum_cvx {ι : Type*} [DecidableEq ι] (s : Finset ι) {z : ℂ} (hz : z ≠ 0)
    (f : ι → ℂ) : z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Complex.cpow_add _ _ hz, ih]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod_real s f (fun _ ↦ 1) hf h1

private lemma tendsto_finset_prod_cvx {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {c : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_cvx {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {c : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod_cvx {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 : ContinuousAt (f a) x := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [heq]
    exact h1.mul h2

/-- Pairs `(m, M)` with `m ∈ min(K)`, `M ∈ max(K)`, and `m ≠ M`. -/
def cvxMinMaxFinset {P : Type*} [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (K : Finset P) : Finset (P × P) :=
  (K ×ˢ K).filter fun p ↦
    p.1 ≠ p.2 ∧ (∀ x ∈ K, x ≤ p.1 → x = p.1) ∧ (∀ x ∈ K, p.2 ≤ x → x = p.2)

/-- Outer induced parameter on the quotient poset `QuotientPoset P K hK` at the wall `L_K^cvx = 0`. -/
def cvxOuterParam {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) (p₀ : ParamSpace P) :
    ParamSpace (QuotientPoset P K hK) :=
  (fun q ↦ match q.val with
    | none => (∑ k ∈ K, p₀.1 k) - ((K.card : ℂ) - 1)
    | some v => p₀.1 v.1,
   fun q ↦ match q.val with
    | none => (∑ k ∈ K, p₀.2.1 k) - ((K.card : ℂ) - 1)
    | some v => p₀.2.1 v.1,
   fun q₁ q₂ ↦ match q₁.val, q₂.val with
    | none, none => 0
    | none, some v => ∑ k ∈ K, p₀.2.2 k v.1
    | some v, none => ∑ k ∈ K, p₀.2.2 v.1 k
    | some v, some w => p₀.2.2 v.1 w.1)

/-- Inner induced parameter on `K \ {m, M}` at the order-convex wall `L_K^cvx = 0`. -/
def cvxInnerParam {P : Type*} (K : Finset P) (m M : P) (p₀ : ParamSpace P) :
    ParamSpace {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} :=
  (fun x ↦ 1 + p₀.2.2 x.1 M + p₀.2.2 M x.1,
   fun x ↦ 1 + p₀.2.2 x.1 m + p₀.2.2 m x.1,
   fun x y ↦ p₀.2.2 x.1 y.1)

/-- Real-positive transverse direction for an order-convex wall `K`:
adds `1 / |K.offDiag|` to `c(p, q)` for `(p, q) ∈ K.offDiag`. -/
noncomputable def cvxTransverseDir {P : Type*} [DecidableEq P] (K : Finset P) : ParamSpace P :=
  (fun _ ↦ 0,
   fun _ ↦ 0,
   fun x y ↦ if x ∈ K ∧ y ∈ K ∧ x ≠ y then ((K.offDiag.card : ℂ)⁻¹) else 0)

lemma cvxTransverseDir_re_nonneg {P : Type*} [DecidableEq P] (K : Finset P) :
    (∀ x, 0 ≤ ((cvxTransverseDir K).1 x).re) ∧
    (∀ x, 0 ≤ ((cvxTransverseDir K).2.1 x).re) ∧
    (∀ x y, 0 ≤ ((cvxTransverseDir K).2.2 x y).re) := by
  refine ⟨fun _ ↦ by simp [cvxTransverseDir], fun _ ↦ by simp [cvxTransverseDir], fun x y ↦ ?_⟩
  dsimp only [cvxTransverseDir]
  split_ifs
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp

lemma wallFunctional_cvx_transverseDir {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : K ∈ cvxWalls P) (p₀ : ParamSpace P)
    (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0) :
    wallFunctional (Wall.cvx K hK) (p₀ + cvxTransverseDir K) = 1 := by
  have hKcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
  have hoff_pos : 0 < K.offDiag.card := by
    rw [Finset.offDiag_card]
    have hmul : 2 * K.card ≤ K.card * K.card := Nat.mul_le_mul_right K.card hKcard
    omega
  have hoff_ne : (K.offDiag.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hoff_pos.ne'
  have hlin : wallFunctional (Wall.cvx K hK) (p₀ + cvxTransverseDir K) =
      wallFunctional (Wall.cvx K hK) p₀ +
        ∑ pq ∈ K.offDiag, (cvxTransverseDir K).2.2 pq.1 pq.2 := by
    simp only [wallFunctional, cvxFunctional, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    ring
  rw [hlin, h0, zero_add]
  have hsum : ∑ pq ∈ K.offDiag, (cvxTransverseDir K).2.2 pq.1 pq.2 =
      ∑ _pq ∈ K.offDiag, ((K.offDiag.card : ℂ)⁻¹) := by
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    simp [cvxTransverseDir, h1, h2, hne]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hoff_ne]

lemma wallFunctional_cvx_shift_re_pos {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : K ∈ cvxWalls P) (p₀ : ParamSpace P)
    (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re)
    {ε : ℝ} (hε : 0 < ε) :
    p₀ + (ε : ℂ) • cvxTransverseDir K ∈ posetSelbergTube P := by
  have hnn := cvxTransverseDir_re_nonneg K
  have hdir_nonneg : ∀ w : Wall P,
      0 ≤ (wallFunctional w (p₀ + (ε : ℂ) • cvxTransverseDir K) - wallFunctional w p₀).re := by
    intro w
    cases w with
    | upper U hU =>
      have hdiff : wallFunctional (Wall.upper U hU) (p₀ + (ε : ℂ) • cvxTransverseDir K) -
          wallFunctional (Wall.upper U hU) p₀ =
          (ε : ℂ) * ∑ pq ∈ U.offDiag, (cvxTransverseDir K).2.2 pq.1 pq.2 := by
        simp only [wallFunctional, upperFunctional, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, cvxTransverseDir,
          mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hdiff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      exact mul_nonneg hε.le (Finset.sum_nonneg fun pq _ ↦ hnn.2.2 pq.1 pq.2)
    | lower D hD =>
      have hdiff : wallFunctional (Wall.lower D hD) (p₀ + (ε : ℂ) • cvxTransverseDir K) -
          wallFunctional (Wall.lower D hD) p₀ =
          (ε : ℂ) * ∑ pq ∈ D.offDiag, (cvxTransverseDir K).2.2 pq.1 pq.2 := by
        simp only [wallFunctional, lowerFunctional, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, cvxTransverseDir,
          mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hdiff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      exact mul_nonneg hε.le (Finset.sum_nonneg fun pq _ ↦ hnn.2.2 pq.1 pq.2)
    | cvx S hS =>
      have hdiff : wallFunctional (Wall.cvx S hS) (p₀ + (ε : ℂ) • cvxTransverseDir K) -
          wallFunctional (Wall.cvx S hS) p₀ =
          (ε : ℂ) * ∑ pq ∈ S.offDiag, (cvxTransverseDir K).2.2 pq.1 pq.2 := by
        simp only [wallFunctional, cvxFunctional, Prod.snd_add, Pi.add_apply,
          Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hdiff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      exact mul_nonneg hε.le (Finset.sum_nonneg fun pq _ ↦ hnn.2.2 pq.1 pq.2)
  refine mem_posetSelbergTube_iff_wall.mpr fun w ↦ ?_
  by_cases hw : w = Wall.cvx K hK
  · subst hw
    have hval := wallFunctional_add_smul (Wall.cvx K hK) p₀ (cvxTransverseDir K) (ε : ℂ)
    rw [h0, wallFunctional_cvx_transverseDir K hK p₀ h0] at hval
    rw [hval]
    simp [hε]
  · have h1 := hpos w hw
    have h2 := hdir_nonneg w
    rw [Complex.sub_re] at h2
    linarith

private lemma sum_offDiag_map_cvx {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (e : α ↪ β) (f : β → β → ℂ) :
    ∑ pq ∈ (s.map e).offDiag, f pq.1 pq.2 = ∑ pq ∈ s.offDiag, f (e pq.1) (e pq.2) := by
  refine Finset.sum_bij (fun pq _ ↦ (e pq.1, e pq.2)) ?_ ?_ ?_ ?_ |>.symm
  · intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_map_of_mem e h1, Finset.mem_map_of_mem e h2,
      fun h ↦ hne (e.injective h)⟩
  · intro pq₁ _ pq₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    rcases Finset.mem_map.mp h1 with ⟨a, ha, ha_eq⟩
    rcases Finset.mem_map.mp h2 with ⟨b, hb, hb_eq⟩
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb,
      fun h ↦ hne (ha_eq.symm.trans ((congrArg e h).trans hb_eq))⟩, Prod.ext ha_eq hb_eq⟩
  · intro _ _; rfl

private lemma prod_offDiag_map_cvx {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (e : α ↪ β) (f : β → β → ℂ) :
    ∏ pq ∈ (s.map e).offDiag, f pq.1 pq.2 = ∏ pq ∈ s.offDiag, f (e pq.1) (e pq.2) := by
  refine Finset.prod_bij (fun pq _ ↦ (e pq.1, e pq.2)) ?_ ?_ ?_ ?_ |>.symm
  · intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_map_of_mem e h1, Finset.mem_map_of_mem e h2,
      fun h ↦ hne (e.injective h)⟩
  · intro pq₁ _ pq₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    rcases Finset.mem_map.mp h1 with ⟨a, ha, ha_eq⟩
    rcases Finset.mem_map.mp h2 with ⟨b, hb, hb_eq⟩
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb,
      fun h ↦ hne (ha_eq.symm.trans ((congrArg e h).trans hb_eq))⟩, Prod.ext ha_eq hb_eq⟩
  · intro _ _; rfl

private lemma sum_offDiag_union_disjoint_cvx {α : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : Disjoint A B) (f : α → α → ℂ) :
    ∑ pq ∈ (A ∪ B).offDiag, f pq.1 pq.2 =
      (∑ pq ∈ A.offDiag, f pq.1 pq.2) +
      (∑ pq ∈ B.offDiag, f pq.1 pq.2) +
      (∑ a ∈ A, ∑ b ∈ B, (f a b + f b a)) := by
  have h1 : (A ∪ B).offDiag =
      A.offDiag ∪ B.offDiag ∪ (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
    constructor
    · rintro ⟨hx | hx, hy | hy, hne⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hx, hy, hne⟩))
      · exact Or.inl (Or.inr ⟨hx, hy⟩)
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hx, hy, hne⟩))
    · rintro (((⟨hx, hy, hne⟩ | ⟨hx, hy, hne⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩)
      · exact ⟨Or.inl hx, Or.inl hy, hne⟩
      · exact ⟨Or.inr hx, Or.inr hy, hne⟩
      · exact ⟨Or.inl hx, Or.inr hy, fun h ↦ Finset.disjoint_left.mp hAB hx (h ▸ hy)⟩
      · exact ⟨Or.inr hx, Or.inl hy, fun h ↦ Finset.disjoint_left.mp hAB hy (h ▸ hx)⟩
  have hd1 : Disjoint A.offDiag B.offDiag := Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦
    Finset.disjoint_left.mp hAB (Finset.mem_offDiag.mp hpq1).1 (Finset.mem_offDiag.mp hpq2).1
  have hd2 : Disjoint (A.offDiag ∪ B.offDiag) (A ×ˢ B) :=
    Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦ by
      rcases Finset.mem_product.mp hpq2 with ⟨ha, hb⟩
      rcases Finset.mem_union.mp hpq1 with h1 | h2
      · exact Finset.disjoint_left.mp hAB (Finset.mem_offDiag.mp h1).2.1 hb
      · exact Finset.disjoint_left.mp hAB ha (Finset.mem_offDiag.mp h2).1
  have hd3 : Disjoint (A.offDiag ∪ B.offDiag ∪ (A ×ˢ B)) (B ×ˢ A) :=
    Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦ by
      rcases Finset.mem_product.mp hpq2 with ⟨hb, ha⟩
      rcases Finset.mem_union.mp hpq1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Finset.disjoint_left.mp hAB (Finset.mem_offDiag.mp h1).1 hb
        · exact Finset.disjoint_left.mp hAB ha (Finset.mem_offDiag.mp h2).2.1
      · exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h3).1 hb
  rw [h1, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
    Finset.sum_product, Finset.sum_product, Finset.sum_comm (s := B)]
  simp only [Finset.sum_add_distrib]
  ring

private lemma prod_offDiag_union_disjoint_cvx {α : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : Disjoint A B) (f : α → α → ℂ) :
    ∏ pq ∈ (A ∪ B).offDiag, f pq.1 pq.2 =
      (∏ pq ∈ A.offDiag, f pq.1 pq.2) *
      (∏ pq ∈ B.offDiag, f pq.1 pq.2) *
      (∏ a ∈ A, ∏ b ∈ B, (f a b * f b a)) := by
  have h1 : (A ∪ B).offDiag =
      A.offDiag ∪ B.offDiag ∪ (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
    constructor
    · rintro ⟨hx | hx, hy | hy, hne⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hx, hy, hne⟩))
      · exact Or.inl (Or.inr ⟨hx, hy⟩)
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hx, hy, hne⟩))
    · rintro (((⟨hx, hy, hne⟩ | ⟨hx, hy, hne⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩)
      · exact ⟨Or.inl hx, Or.inl hy, hne⟩
      · exact ⟨Or.inr hx, Or.inr hy, hne⟩
      · exact ⟨Or.inl hx, Or.inr hy, fun h ↦ Finset.disjoint_left.mp hAB hx (h ▸ hy)⟩
      · exact ⟨Or.inr hx, Or.inl hy, fun h ↦ Finset.disjoint_left.mp hAB hy (h ▸ hx)⟩
  have hd1 : Disjoint A.offDiag B.offDiag := Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦
    Finset.disjoint_left.mp hAB (Finset.mem_offDiag.mp hpq1).1 (Finset.mem_offDiag.mp hpq2).1
  have hd2 : Disjoint (A.offDiag ∪ B.offDiag) (A ×ˢ B) :=
    Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦ by
      rcases Finset.mem_product.mp hpq2 with ⟨ha, hb⟩
      rcases Finset.mem_union.mp hpq1 with h1 | h2
      · exact Finset.disjoint_left.mp hAB (Finset.mem_offDiag.mp h1).2.1 hb
      · exact Finset.disjoint_left.mp hAB ha (Finset.mem_offDiag.mp h2).1
  have hd3 : Disjoint (A.offDiag ∪ B.offDiag ∪ (A ×ˢ B)) (B ×ˢ A) :=
    Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦ by
      rcases Finset.mem_product.mp hpq2 with ⟨hb, ha⟩
      rcases Finset.mem_union.mp hpq1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Finset.disjoint_left.mp hAB (Finset.mem_offDiag.mp h1).1 hb
        · exact Finset.disjoint_left.mp hAB ha (Finset.mem_offDiag.mp h2).2.1
      · exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h3).1 hb
  rw [h1, Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1,
    Finset.prod_product, Finset.prod_product, Finset.prod_comm (s := B)]
  simp only [Finset.prod_mul_distrib]
  ring

private lemma sum_offDiag_insert_cvx {α : Type*} [DecidableEq α]
    (a : α) (s : Finset α) (ha : a ∉ s) (f : α → α → ℂ) :
    ∑ pq ∈ (insert a s).offDiag, f pq.1 pq.2 =
      (∑ pq ∈ s.offDiag, f pq.1 pq.2) + ∑ b ∈ s, (f a b + f b a) := by
  rw [← Finset.singleton_union, sum_offDiag_union_disjoint_cvx {a} s (by simp [ha])]
  simp

private lemma prod_offDiag_insert_cvx {α : Type*} [DecidableEq α]
    (a : α) (s : Finset α) (ha : a ∉ s) (f : α → α → ℂ) :
    ∏ pq ∈ (insert a s).offDiag, f pq.1 pq.2 =
      (∏ pq ∈ s.offDiag, f pq.1 pq.2) * ∏ b ∈ s, (f a b * f b a) := by
  rw [← Finset.singleton_union, prod_offDiag_union_disjoint_cvx {a} s (by simp [ha])]
  simp

/-- Helper: preimage of a finset `S` in `QuotientPoset P K hK` under `quotientProj hK`. -/
noncomputable def cvxPullback {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P))
    (S : Finset (QuotientPoset P K hK)) : Finset P :=
  Finset.univ.filter fun x : P ↦ quotientProj hK x ∈ S

lemma cvxPullback_coe {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P))
    (S : Finset (QuotientPoset P K hK)) :
    (cvxPullback hK S : Set P) = quotientProj hK ⁻¹' (S : Set (QuotientPoset P K hK)) := by
  ext x
  simp [cvxPullback]

/-- The outer induced parameter on `QuotientPoset P K hK` lies in its complex tube domain. -/
lemma cvxOuterParam_mem_tube {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : K ∈ cvxWalls P) {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re) :
    cvxOuterParam K (Finset.mem_filter.mp hK).2.2 p₀ ∈
      posetSelbergTube (QuotientPoset P K (Finset.mem_filter.mp hK).2.2) := by
  have hKord : Set.OrdConnected (K : Set P) := (Finset.mem_filter.mp hK).2.2
  have hKcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hKsum : ∑ pq ∈ K.offDiag, p₀.2.2 pq.1 pq.2 = -((K.card : ℂ) - 1) := by
    have h := h0
    simp only [wallFunctional, cvxFunctional] at h
    linear_combination h
  -- For any `S : Finset (QuotientPoset P K hK)`, relate sums on `S` to sums on `S' = cvxPullback hKord S`.
  have hsums : ∀ S : Finset (QuotientPoset P K hKord),
      let S' := cvxPullback hKord S
      upperFunctional S (cvxOuterParam K hKord p₀) = upperFunctional S' p₀ ∧
      lowerFunctional S (cvxOuterParam K hKord p₀) = lowerFunctional S' p₀ ∧
      cvxFunctional S (cvxOuterParam K hKord p₀) = cvxFunctional S' p₀ := by
    intro S
    set S' := cvxPullback hKord S
    let V : Finset {x : P // x ∉ K} := Finset.univ.filter fun v ↦ (⟨some v⟩ : QuotientPoset P K hKord) ∈ S
    let embQ : {x : P // x ∉ K} ↪ QuotientPoset P K hKord :=
      ⟨fun v ↦ ⟨some v⟩, fun _ _ h ↦ Option.some.inj (congrArg QuotientPoset.val h)⟩
    let embP : {x : P // x ∉ K} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj_KV : Disjoint K (V.map embP) := Finset.disjoint_left.mpr fun x hxK hxV ↦ by
      rcases Finset.mem_map.mp hxV with ⟨v, _, rfl⟩
      exact v.2 hxK
    by_cases hnone : (⟨none⟩ : QuotientPoset P K hKord) ∈ S
    · have hS_eq : S = insert ⟨none⟩ (V.map embQ) := by
        ext ⟨_ | v⟩
        · simp [hnone]
        · simp only [Finset.mem_insert, QuotientPoset.mk.injEq, reduceCtorEq, false_or,
            Finset.mem_map, V, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h ↦ ⟨v, h, rfl⟩, ?_⟩
          rintro ⟨v', hv', h⟩
          have : v' = v := Option.some.inj (congrArg QuotientPoset.val h)
          exact this ▸ hv'
      have hnone_not : (⟨none⟩ : QuotientPoset P K hKord) ∉ V.map embQ := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro v _ h
        exact absurd (congrArg QuotientPoset.val h) (by simp [embQ])
      have hS'_eq : S' = K ∪ V.map embP := by
        ext x
        simp only [S', cvxPullback, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map, V, embP, Function.Embedding.coeFn_mk]
        by_cases hxK : x ∈ K
        · simp [quotientProj, hxK, hnone]
        · simp only [quotientProj, hxK, ↓reduceDIte, false_or]
          constructor
          · intro h; exact ⟨⟨x, hxK⟩, h, rfl⟩
          · rintro ⟨v, hv, rfl⟩; exact hv
      have hcard_eq : (S.card : ℂ) + ((K.card : ℂ) - 1) = (S'.card : ℂ) := by
        have hnat : S.card + K.card = S'.card + 1 := by
          rw [hS_eq, Finset.card_insert_of_notMem hnone_not, Finset.card_map,
            hS'_eq, Finset.card_union_of_disjoint hdisj_KV, Finset.card_map]
          omega
        have hcast : (S.card : ℂ) + (K.card : ℂ) = (S'.card : ℂ) + 1 := by exact_mod_cast hnat
        linear_combination hcast
      have ha_eq : ∑ q ∈ S, (cvxOuterParam K hKord p₀).1 q =
          (∑ x ∈ S', p₀.1 x) - ((K.card : ℂ) - 1) := by
        rw [hS_eq, Finset.sum_insert hnone_not, Finset.sum_map,
          hS'_eq, Finset.sum_union hdisj_KV, Finset.sum_map]
        have h1 : ∑ x ∈ V, (cvxOuterParam K hKord p₀).1 (embQ x) = ∑ x ∈ V, p₀.1 (embP x) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [h1]
        change ((∑ k ∈ K, p₀.1 k) - ((K.card : ℂ) - 1)) + _ = _
        ring
      have hb_eq : ∑ q ∈ S, (cvxOuterParam K hKord p₀).2.1 q =
          (∑ x ∈ S', p₀.2.1 x) - ((K.card : ℂ) - 1) := by
        rw [hS_eq, Finset.sum_insert hnone_not, Finset.sum_map,
          hS'_eq, Finset.sum_union hdisj_KV, Finset.sum_map]
        have h1 : ∑ x ∈ V, (cvxOuterParam K hKord p₀).2.1 (embQ x) = ∑ x ∈ V, p₀.2.1 (embP x) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [h1]
        change ((∑ k ∈ K, p₀.2.1 k) - ((K.card : ℂ) - 1)) + _ = _
        ring
      have hc_eq : ∑ pq ∈ S.offDiag, (cvxOuterParam K hKord p₀).2.2 pq.1 pq.2 =
          (∑ pq ∈ S'.offDiag, p₀.2.2 pq.1 pq.2) + ((K.card : ℂ) - 1) := by
        rw [hS_eq, sum_offDiag_insert_cvx _ _ hnone_not,
          sum_offDiag_map_cvx, Finset.sum_map,
          hS'_eq, sum_offDiag_union_disjoint_cvx _ _ hdisj_KV,
          sum_offDiag_map_cvx, hKsum]
        have hVV : ∑ pq ∈ V.offDiag, (cvxOuterParam K hKord p₀).2.2 (embQ pq.1) (embQ pq.2) =
            ∑ pq ∈ V.offDiag, p₀.2.2 (embP pq.1) (embP pq.2) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        have hcross : ∑ k ∈ K, ∑ b ∈ V.map embP, (p₀.2.2 k b + p₀.2.2 b k) =
            ∑ v ∈ V, ((cvxOuterParam K hKord p₀).2.2 ⟨none⟩ (embQ v) +
              (cvxOuterParam K hKord p₀).2.2 (embQ v) ⟨none⟩) := by
          simp only [Finset.sum_map]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_add_distrib]; rfl
        rw [hVV, hcross]
        ring
      refine ⟨?_, ?_, ?_⟩
      · unfold upperFunctional; rw [ha_eq, hc_eq]; ring
      · unfold lowerFunctional; rw [hb_eq, hc_eq]; ring
      · unfold cvxFunctional; rw [hc_eq]; linear_combination hcard_eq
    · have hS_eq : S = V.map embQ := by
        ext ⟨_ | v⟩
        · simp only [hnone, false_iff, Finset.mem_map, not_exists, not_and]
          intro v _ h; exact absurd (congrArg QuotientPoset.val h) (by simp [embQ])
        · simp only [Finset.mem_map, V, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h ↦ ⟨v, h, rfl⟩, ?_⟩
          rintro ⟨v', hv', h⟩
          have : v' = v := Option.some.inj (congrArg QuotientPoset.val h)
          exact this ▸ hv'
      have hS'_eq : S' = V.map embP := by
        ext x
        simp only [S', cvxPullback, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, V, embP, Function.Embedding.coeFn_mk]
        by_cases hxK : x ∈ K
        · simp only [quotientProj, hxK, ↓reduceDIte, hnone, false_iff, not_exists, not_and]
          rintro v _ rfl; exact v.2 hxK
        · simp only [quotientProj, hxK, ↓reduceDIte]
          constructor
          · intro h; exact ⟨⟨x, hxK⟩, h, rfl⟩
          · rintro ⟨v, hv, rfl⟩; exact hv
      have hcard_eq : S.card = S'.card := by rw [hS_eq, hS'_eq, Finset.card_map, Finset.card_map]
      have ha_eq : ∑ q ∈ S, (cvxOuterParam K hKord p₀).1 q = ∑ x ∈ S', p₀.1 x := by
        rw [hS_eq, hS'_eq, Finset.sum_map, Finset.sum_map]; rfl
      have hb_eq : ∑ q ∈ S, (cvxOuterParam K hKord p₀).2.1 q = ∑ x ∈ S', p₀.2.1 x := by
        rw [hS_eq, hS'_eq, Finset.sum_map, Finset.sum_map]; rfl
      have hc_eq : ∑ pq ∈ S.offDiag, (cvxOuterParam K hKord p₀).2.2 pq.1 pq.2 =
          ∑ pq ∈ S'.offDiag, p₀.2.2 pq.1 pq.2 := by
        rw [hS_eq, hS'_eq, sum_offDiag_map_cvx, sum_offDiag_map_cvx]; rfl
      exact ⟨by unfold upperFunctional; rw [ha_eq, hc_eq],
             by unfold lowerFunctional; rw [hb_eq, hc_eq],
             by unfold cvxFunctional; rw [hcard_eq, hc_eq]⟩
  refine mem_posetSelbergTube_iff_wall.mpr fun w ↦ ?_
  cases w with
  | upper U hU =>
    rcases (Finset.mem_filter.mp hU).2 with ⟨hUne, hUup⟩
    let U' := cvxPullback hKord U
    have hU'ne : U'.Nonempty := by
      obtain ⟨q, hq⟩ := hUne
      obtain ⟨x, rfl⟩ := quotientProj_surjective hKord hKne q
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
    have hU'up : IsUpperSet (U' : Set P) := by
      rw [cvxPullback_coe]; exact preimage_quotientProj_isUpperSet hKord hUup
    have hU'wall : U' ∈ upperWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'ne, hU'up⟩
    have heq := (hsums U).1
    change 0 < (upperFunctional U (cvxOuterParam K hKord p₀)).re
    rw [heq]
    exact hpos (Wall.upper U' hU'wall) (by simp)
  | lower D hD =>
    rcases (Finset.mem_filter.mp hD).2 with ⟨hDne, hDlo⟩
    let D' := cvxPullback hKord D
    have hD'ne : D'.Nonempty := by
      obtain ⟨q, hq⟩ := hDne
      obtain ⟨x, rfl⟩ := quotientProj_surjective hKord hKne q
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
    have hD'lo : IsLowerSet (D' : Set P) := by
      rw [cvxPullback_coe]; exact preimage_quotientProj_isLowerSet hKord hDlo
    have hD'wall : D' ∈ lowerWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'ne, hD'lo⟩
    have heq := (hsums D).2.1
    change 0 < (lowerFunctional D (cvxOuterParam K hKord p₀)).re
    rw [heq]
    exact hpos (Wall.lower D' hD'wall) (by simp)
  | cvx S hS =>
    rcases (Finset.mem_filter.mp hS).2 with ⟨hScard, hSord⟩
    let S' := cvxPullback hKord S
    have hS'ord : Set.OrdConnected (S' : Set P) := by
      rw [cvxPullback_coe]; exact preimage_quotientProj_ordConnected hKord hSord
    have hS'card : 2 ≤ S'.card := by
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨x₁, rfl⟩ := quotientProj_surjective hKord hKne q₁
      obtain ⟨x₂, rfl⟩ := quotientProj_surjective hKord hKne q₂
      have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg _ h)
      exact Finset.one_lt_card.mpr ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁⟩,
        x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂⟩, hxne⟩
    have hS'neK : S' ≠ K := by
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hex : ∃ v : {x : P // x ∉ K}, (⟨some v⟩ : QuotientPoset P K hKord) ∈ S := by
        rcases q₁ with ⟨_ | v₁⟩
        · rcases q₂ with ⟨_ | v₂⟩
          · exact absurd rfl hne
          · exact ⟨v₂, hq₂⟩
        · exact ⟨v₁, hq₁⟩
      obtain ⟨v, hv⟩ := hex
      intro hEq
      have hvS' : v.1 ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [quotientProj, v.2, hv]⟩
      rw [hEq] at hvS'
      exact v.2 hvS'
    have hS'wall : S' ∈ cvxWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'card, hS'ord⟩
    have heq := (hsums S).2.2
    change 0 < (cvxFunctional S (cvxOuterParam K hKord p₀)).re
    rw [heq]
    exact hpos (Wall.cvx S' hS'wall) (by intro h; injection h with h1; exact hS'neK h1)

/-- The inner induced parameter on `K \ {m, M}` lies in its complex tube domain. -/
lemma cvxInnerParam_mem_tube {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hK : K ∈ cvxWalls P) {m M : P} (hmM : (m, M) ∈ cvxMinMaxFinset K)
    {p₀ : ParamSpace P}
    (hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re) :
    cvxInnerParam K m M p₀ ∈ posetSelbergTube {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} := by
  have hKord : Set.OrdConnected (K : Set P) := (Finset.mem_filter.mp hK).2.2
  simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product] at hmM
  rcases hmM with ⟨⟨hmK, hMK⟩, hmM_ne, hmin, hmax⟩
  let emb : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  refine mem_posetSelbergTube_iff_wall.mpr fun w ↦ ?_
  cases w with
  | upper U' hU' =>
    rcases (Finset.mem_filter.mp hU').2 with ⟨hU'ne, hU'up⟩
    let S : Finset P := insert M (U'.map emb)
    have hM_not : M ∉ U'.map emb := by
      intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩; exact x.2.2.2 hx
    have hS_sub : (S : Set P) ⊆ (K : Set P) := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
      · exact hMK
      · rcases Finset.mem_map.mp hx' with ⟨u, _, rfl⟩; exact u.2.1
    have hS_ord : Set.OrdConnected (S : Set P) := by
      refine ⟨fun a ha b hb z hz ↦ ?_⟩
      have hzK : z ∈ K := hKord.out (hS_sub ha) (hS_sub hb) hz
      by_cases hzM : z = M
      · rw [hzM]; exact Finset.mem_insert_self M _
      · by_cases hzm : z = m
        · rw [hzm] at hz
          have ham : a = m := hmin a (hS_sub ha) hz.1
          rw [ham] at ha
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with hEq | ha'
          · exact absurd hEq hmM_ne
          · rcases Finset.mem_map.mp ha' with ⟨u, _, hu⟩; exact absurd hu u.2.2.1
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
          · exact absurd (hmax z hzK hz.1) hzM
          · rcases Finset.mem_map.mp ha' with ⟨u, hu, rfl⟩
            have hz_mem : (⟨z, hzK, hzm, hzM⟩ : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}) ∈ U' :=
              hU'up hz.1 hu
            exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hz_mem))
    have hS_card : 2 ≤ S.card := by
      rw [Finset.card_insert_of_notMem hM_not, Finset.card_map]
      have := Finset.card_pos.mpr hU'ne; omega
    have hS_neK : S ≠ K := by
      intro hEq
      have hmS : m ∈ S := hEq.symm ▸ hmK
      rcases Finset.mem_insert.mp hmS with h1 | h2
      · exact hmM_ne h1
      · rcases Finset.mem_map.mp h2 with ⟨u, _, hu⟩; exact u.2.2.1 hu
    have hS_wall : S ∈ cvxWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card, hS_ord⟩
    have hval : upperFunctional U' (cvxInnerParam K m M p₀) = cvxFunctional S p₀ := by
      unfold upperFunctional cvxFunctional cvxInnerParam
      rw [Finset.card_insert_of_notMem hM_not, Finset.card_map,
        sum_offDiag_insert_cvx M (U'.map emb) hM_not,
        sum_offDiag_map_cvx, Finset.sum_map]
      simp only [emb, Function.Embedding.coeFn_mk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hsplit : ∑ u ∈ U', ((1 : ℂ) + p₀.2.2 u.1 M + p₀.2.2 M u.1) =
          (U'.card : ℂ) + ∑ u ∈ U', (p₀.2.2 M u.1 + p₀.2.2 u.1 M) := by
        rw [show (U'.card : ℂ) = ∑ _u ∈ U', (1 : ℂ) by simp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hsplit]
      ring
    change 0 < (upperFunctional U' (cvxInnerParam K m M p₀)).re
    rw [hval]
    exact hpos (Wall.cvx S hS_wall) (by intro h; injection h with h1; exact hS_neK h1)
  | lower D' hD' =>
    rcases (Finset.mem_filter.mp hD').2 with ⟨hD'ne, hD'lo⟩
    let S : Finset P := insert m (D'.map emb)
    have hm_not : m ∉ D'.map emb := by
      intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩; exact x.2.2.1 hx
    have hS_sub : (S : Set P) ⊆ (K : Set P) := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
      · exact hmK
      · rcases Finset.mem_map.mp hx' with ⟨u, _, rfl⟩; exact u.2.1
    have hS_ord : Set.OrdConnected (S : Set P) := by
      refine ⟨fun a ha b hb z hz ↦ ?_⟩
      have hzK : z ∈ K := hKord.out (hS_sub ha) (hS_sub hb) hz
      by_cases hzm : z = m
      · rw [hzm]; exact Finset.mem_insert_self m _
      · by_cases hzM : z = M
        · rw [hzM] at hz
          have hbM : b = M := hmax b (hS_sub hb) hz.2
          rw [hbM] at hb
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hEq | hb'
          · exact absurd hEq.symm hmM_ne
          · rcases Finset.mem_map.mp hb' with ⟨u, _, hu⟩; exact absurd hu u.2.2.2
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
          · exact absurd (hmin z hzK hz.2) hzm
          · rcases Finset.mem_map.mp hb' with ⟨u, hu, rfl⟩
            have hz_mem : (⟨z, hzK, hzm, hzM⟩ : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}) ∈ D' :=
              hD'lo hz.2 hu
            exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hz_mem))
    have hS_card : 2 ≤ S.card := by
      rw [Finset.card_insert_of_notMem hm_not, Finset.card_map]
      have := Finset.card_pos.mpr hD'ne; omega
    have hS_neK : S ≠ K := by
      intro hEq
      have hMS : M ∈ S := hEq.symm ▸ hMK
      rcases Finset.mem_insert.mp hMS with h1 | h2
      · exact hmM_ne h1.symm
      · rcases Finset.mem_map.mp h2 with ⟨u, _, hu⟩; exact u.2.2.2 hu
    have hS_wall : S ∈ cvxWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card, hS_ord⟩
    have hval : lowerFunctional D' (cvxInnerParam K m M p₀) = cvxFunctional S p₀ := by
      unfold lowerFunctional cvxFunctional cvxInnerParam
      rw [Finset.card_insert_of_notMem hm_not, Finset.card_map,
        sum_offDiag_insert_cvx m (D'.map emb) hm_not,
        sum_offDiag_map_cvx, Finset.sum_map]
      simp only [emb, Function.Embedding.coeFn_mk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hsplit : ∑ u ∈ D', ((1 : ℂ) + p₀.2.2 u.1 m + p₀.2.2 m u.1) =
          (D'.card : ℂ) + ∑ u ∈ D', (p₀.2.2 m u.1 + p₀.2.2 u.1 m) := by
        rw [show (D'.card : ℂ) = ∑ _u ∈ D', (1 : ℂ) by simp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hsplit]
      ring
    change 0 < (lowerFunctional D' (cvxInnerParam K m M p₀)).re
    rw [hval]
    exact hpos (Wall.cvx S hS_wall) (by intro h; injection h with h1; exact hS_neK h1)
  | cvx S' hS' =>
    rcases (Finset.mem_filter.mp hS').2 with ⟨hS'card, hS'ord⟩
    let S : Finset P := S'.map emb
    have hS_sub : (S : Set P) ⊆ (K : Set P) := by
      intro x hx; rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, _, rfl⟩; exact u.2.1
    have hS_ord : Set.OrdConnected (S : Set P) := by
      refine ⟨fun a ha b hb z hz ↦ ?_⟩
      have hzK : z ∈ K := hKord.out (hS_sub ha) (hS_sub hb) hz
      rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨v, hv, rfl⟩
      have hzm : z ≠ m := fun h ↦ u.2.2.1 (hmin u.1 u.2.1 (h ▸ hz.1))
      have hzM : z ≠ M := fun h ↦ v.2.2.2 (hmax v.1 v.2.1 (h ▸ hz.2))
      have hz_mem : (⟨z, hzK, hzm, hzM⟩ : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}) ∈ S' :=
        hS'ord.out hu hv hz
      exact Finset.mem_coe.mpr (Finset.mem_map_of_mem emb hz_mem)
    have hS_card : 2 ≤ S.card := by rwa [Finset.card_map]
    have hS_neK : S ≠ K := by
      intro hEq
      have hmS : m ∈ S := hEq.symm ▸ hmK
      rcases Finset.mem_map.mp hmS with ⟨u, _, hu⟩; exact u.2.2.1 hu
    have hS_wall : S ∈ cvxWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card, hS_ord⟩
    have hval : cvxFunctional S' (cvxInnerParam K m M p₀) = cvxFunctional S p₀ := by
      unfold cvxFunctional cvxInnerParam
      rw [Finset.card_map, sum_offDiag_map_cvx]
      rfl
    change 0 < (cvxFunctional S' (cvxInnerParam K m M p₀)).re
    rw [hval]
    exact hpos (Wall.cvx S hS_wall) (by intro h; injection h with h1; exact hS_neK h1)

/-- Outer cutoff `δ_out(t_out) = (1/2) * min({y, 1 - y} ∪ {|t_v - y| : v ∉ K})`,
where `y = t_out ⟨none⟩`. -/
noncomputable def cvxDeltaOut {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P))
    (t_out : QuotientPoset P K hK → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (Finset.univ : Finset {x : P // x ∉ K}).fold min
      (min (t_out ⟨none⟩) (1 - t_out ⟨none⟩))
      (fun v ↦ |t_out ⟨some v⟩ - t_out ⟨none⟩|)

/-- Intrinsic cutoff `δ_K(t) = (1/2) * min({y, 1 - y} ∪ {|t_v - y| : v ∉ K})`
where `y = min_{k ∈ K} t k`. -/
noncomputable def cvxDelta {P : Type*} [Fintype P] [PartialOrder P]
    (K : Finset P) (hKne : K.Nonempty) (t : P → ℝ) : ℝ :=
  let y := K.inf' hKne t
  (1 / 2 : ℝ) *
    (Finset.univ : Finset {x : P // x ∉ K}).fold min
      (min y (1 - y))
      (fun v ↦ |t v.1 - y|)

lemma fold_min_le_init {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    s.fold min b f ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact min_le_of_right_le ih

lemma fold_min_le_elem {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) {a : α} (ha : a ∈ s) :
    s.fold min b f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact min_le_left _ _
    · exact min_le_of_right_le (ih ha')

lemma le_fold_min {α : Type*} (s : Finset α) (b c : ℝ) (f : α → ℝ)
    (hb : c ≤ b) (hf : ∀ a ∈ s, c ≤ f a) :
    c ≤ s.fold min b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    exact le_min (hf x (Finset.mem_insert_self x s))
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

lemma lt_fold_min {α : Type*} (s : Finset α) (b c : ℝ) (f : α → ℝ)
    (hb : c < b) (hf : ∀ a ∈ s, c < f a) :
    c < s.fold min b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    exact lt_min (hf x (Finset.mem_insert_self x s))
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

lemma measurable_fold_min {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (b : β → ℝ) (f : α → β → ℝ) (hb : Measurable b) (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable fun x ↦ s.fold min (b x) (fun a ↦ f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih =>
    simp_rw [Finset.fold_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).min
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

lemma cvxDeltaOut_le_half_y {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) (t_out : QuotientPoset P K hK → ℝ) :
    cvxDeltaOut hK t_out ≤ (1 / 2 : ℝ) * t_out ⟨none⟩ := by
  unfold cvxDeltaOut
  exact mul_le_mul_of_nonneg_left
    ((fold_min_le_init _ _ _).trans (min_le_left _ _)) (by norm_num)

lemma cvxDeltaOut_le_half_one_sub_y {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) (t_out : QuotientPoset P K hK → ℝ) :
    cvxDeltaOut hK t_out ≤ (1 / 2 : ℝ) * (1 - t_out ⟨none⟩) := by
  unfold cvxDeltaOut
  exact mul_le_mul_of_nonneg_left
    ((fold_min_le_init _ _ _).trans (min_le_right _ _)) (by norm_num)

lemma cvxDeltaOut_le_half_abs {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) (t_out : QuotientPoset P K hK → ℝ)
    (v : {x : P // x ∉ K}) :
    cvxDeltaOut hK t_out ≤ (1 / 2 : ℝ) * |t_out ⟨some v⟩ - t_out ⟨none⟩| := by
  unfold cvxDeltaOut
  exact mul_le_mul_of_nonneg_left (fold_min_le_elem _ _ _ (Finset.mem_univ v)) (by norm_num)

lemma cvxDeltaOut_pos_of_mem {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) {t_out : QuotientPoset P K hK → ℝ}
    (ht : t_out ∈ MultipleZeta.orderPolytope (QuotientPoset P K hK))
    (hinj : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩) :
    0 < cvxDeltaOut hK t_out := by
  unfold cvxDeltaOut
  refine mul_pos (by norm_num) (lt_fold_min _ _ _ _ ?_ ?_)
  · have hmem := ht.1 ⟨none⟩
    exact lt_min hmem.1 (by linarith [hmem.2])
  · intro v _
    exact abs_pos.mpr (sub_ne_zero.mpr (hinj v))

private lemma measurable_finset_inf' {P : Type*} (K : Finset P) (hKne : K.Nonempty) :
    Measurable (fun t : P → ℝ ↦ K.inf' hKne t) := by
  induction K using Finset.induction_on with
  | empty => exact absurd hKne Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · simp_rw [Finset.inf'_insert hs]
      exact (measurable_pi_apply a).min (ih hs)
    · rcases Finset.not_nonempty_iff_eq_empty.mp hs with rfl
      have heq : (fun t : P → ℝ ↦ (insert a ∅ : Finset P).inf' hKne t) = fun t ↦ t a := by
        ext t; exact Finset.inf'_singleton (f := t)
      rw [heq]
      exact measurable_pi_apply a

private lemma measurable_finset_sup' {P : Type*} (K : Finset P) (hKne : K.Nonempty) :
    Measurable (fun t : P → ℝ ↦ K.sup' hKne t) := by
  induction K using Finset.induction_on with
  | empty => exact absurd hKne Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · simp_rw [Finset.sup'_insert hs]
      exact (measurable_pi_apply a).max (ih hs)
    · rcases Finset.not_nonempty_iff_eq_empty.mp hs with rfl
      have heq : (fun t : P → ℝ ↦ (insert a ∅ : Finset P).sup' hKne t) = fun t ↦ t a := by
        ext t; exact Finset.sup'_singleton (f := t)
      rw [heq]
      exact measurable_pi_apply a

lemma measurable_cvxDeltaOut {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) :
    Measurable (cvxDeltaOut hK) := by
  unfold cvxDeltaOut
  refine measurable_const.mul (measurable_fold_min _ _ _ ?_ ?_)
  · exact (measurable_pi_apply (⟨none⟩ : QuotientPoset P K hK)).min
      (measurable_const.sub (measurable_pi_apply (⟨none⟩ : QuotientPoset P K hK)))
  · intro v _
    exact continuous_abs.measurable.comp
      ((measurable_pi_apply (⟨some v⟩ : QuotientPoset P K hK)).sub
        (measurable_pi_apply (⟨none⟩ : QuotientPoset P K hK)))

lemma measurable_cvxDelta {P : Type*} [Fintype P] [PartialOrder P]
    (K : Finset P) (hKne : K.Nonempty) :
    Measurable (cvxDelta K hKne) := by
  unfold cvxDelta
  have hinf := measurable_finset_inf' K hKne
  refine measurable_const.mul (measurable_fold_min _ _ _ ?_ ?_)
  · exact hinf.min (measurable_const.sub hinf)
  · intro v _
    exact continuous_abs.measurable.comp ((measurable_pi_apply v.1).sub hinf)

/-- Sector for a pair `(m, M) ∈ cvxMinMaxFinset K` inside the near-wall region
`max_K t - min_K t < cvxDelta K t`: `t_M` is the unique minimum on `K` and `t_m` is the unique
maximum on `K`. -/
def cvxSectorSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hKne : K.Nonempty) (m M : P) : Set (P → ℝ) :=
  {t ∈ MultipleZeta.orderPolytope P |
    (∀ x ∈ K, x ≠ M → t M < t x) ∧
    (∀ x ∈ K, x ≠ m → t x < t m) ∧
    (∀ v : {x : P // x ∉ K}, t v.1 ≠ t M) ∧
    t m - t M < cvxDelta K hKne t}

/-- Full near-wall set: `max_K t - min_K t < cvxDelta K t`. -/
def cvxNearSet {P : Type*} [Fintype P] [PartialOrder P]
    (K : Finset P) (hKne : K.Nonempty) : Set (P → ℝ) :=
  {t ∈ MultipleZeta.orderPolytope P | K.sup' hKne t - K.inf' hKne t < cvxDelta K hKne t}

/-- Tail set: `cvxDelta K t ≤ max_K t - min_K t`. -/
def cvxTailSet {P : Type*} [Fintype P] [PartialOrder P]
    (K : Finset P) (hKne : K.Nonempty) : Set (P → ℝ) :=
  {t ∈ MultipleZeta.orderPolytope P | cvxDelta K hKne t ≤ K.sup' hKne t - K.inf' hKne t}

lemma measurableSet_cvxNearSet {P : Type*} [Fintype P] [PartialOrder P]
    (K : Finset P) (hKne : K.Nonempty) :
    MeasurableSet (cvxNearSet K hKne) :=
  (measurableSet_orderPolytope P).inter
    (measurableSet_lt ((measurable_finset_sup' K hKne).sub (measurable_finset_inf' K hKne))
      (measurable_cvxDelta K hKne))

lemma measurableSet_cvxTailSet {P : Type*} [Fintype P] [PartialOrder P]
    (K : Finset P) (hKne : K.Nonempty) :
    MeasurableSet (cvxTailSet K hKne) :=
  (measurableSet_orderPolytope P).inter
    (measurableSet_le (measurable_cvxDelta K hKne)
      ((measurable_finset_sup' K hKne).sub (measurable_finset_inf' K hKne)))

lemma measurableSet_cvxSectorSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hKne : K.Nonempty) (m M : P) :
    MeasurableSet (cvxSectorSet K hKne m M) := by
  unfold cvxSectorSet
  have h1 : MeasurableSet {t : P → ℝ | ∀ x ∈ K, x ≠ M → t M < t x} := by
    have : {t : P → ℝ | ∀ x ∈ K, x ≠ M → t M < t x} =
        ⋂ x ∈ K.erase M, {t : P → ℝ | t M < t x} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_erase]
      exact ⟨fun h x hx ↦ h x hx.2 hx.1, fun h x hx hne ↦ h x ⟨hne, hx⟩⟩
    rw [this]
    exact Finset.measurableSet_biInter _ fun x _ ↦
      measurableSet_lt (measurable_pi_apply M) (measurable_pi_apply x)
  have h2 : MeasurableSet {t : P → ℝ | ∀ x ∈ K, x ≠ m → t x < t m} := by
    have : {t : P → ℝ | ∀ x ∈ K, x ≠ m → t x < t m} =
        ⋂ x ∈ K.erase m, {t : P → ℝ | t x < t m} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_erase]
      exact ⟨fun h x hx ↦ h x hx.2 hx.1, fun h x hx hne ↦ h x ⟨hne, hx⟩⟩
    rw [this]
    exact Finset.measurableSet_biInter _ fun x _ ↦
      measurableSet_lt (measurable_pi_apply x) (measurable_pi_apply m)
  have h3 : MeasurableSet {t : P → ℝ | ∀ v : {x : P // x ∉ K}, t v.1 ≠ t M} := by
    have : {t : P → ℝ | ∀ v : {x : P // x ∉ K}, t v.1 ≠ t M} =
        ⋂ v : {x : P // x ∉ K}, {t : P → ℝ | t v.1 ≠ t M} := by
      ext t; simp
    rw [this]
    exact MeasurableSet.iInter fun v ↦
      (measurableSet_eq_fun (measurable_pi_apply v.1) (measurable_pi_apply M)).compl
  have h4 : MeasurableSet {t : P → ℝ | t m - t M < cvxDelta K hKne t} :=
    measurableSet_lt ((measurable_pi_apply m).sub (measurable_pi_apply M))
      (measurable_cvxDelta K hKne)
  exact (((measurableSet_orderPolytope P).inter h1).inter h2).inter (h3.inter h4) |>.congr (by
    ext t; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; tauto)

/-- The sectors `cvxSectorSet K m M` are pairwise disjoint across `(m, M) ∈ cvxMinMaxFinset K`
and cover `cvxNearSet K` up to a null set (the coordinate-equality hyperplanes). -/
lemma cvxNearSet_ae_eq_biUnion_sectors {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hKcard : 2 ≤ K.card) (hKne : K.Nonempty) :
    (cvxNearSet K hKne : Set (P → ℝ)) =ᵐ[volume]
      ⋃ p ∈ cvxMinMaxFinset K, cvxSectorSet K hKne p.1 p.2 := by
  let H : Set (P → ℝ) := ⋃ p ∈ (Finset.univ : Finset P).offDiag, {t : P → ℝ | t p.1 = t p.2}
  have hH_null : volume H = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun p hp ↦ ?_
    exact MultipleZeta.measure_diag_eq_zero (Finset.mem_offDiag.mp hp).2.2
  filter_upwards [compl_mem_ae_iff.mpr hH_null] with t htH
  have hne_all : ∀ x y : P, x ≠ y → t x ≠ t y := by
    intro x y hxy heq
    apply htH
    exact Set.mem_biUnion (x := (x, y))
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩) heq
  constructor
  · intro ht
    rcases ht with ⟨ht_ord, ht_near⟩
    obtain ⟨M, hMK, hM_inf⟩ := Finset.exists_mem_eq_inf' hKne t
    obtain ⟨m, hmK, hm_sup⟩ := Finset.exists_mem_eq_sup' hKne t
    have hmM_ne : m ≠ M := by
      intro hEq; subst hEq
      obtain ⟨x, hxK, hxne⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) m
      have h1 : t m ≤ t x := hM_inf ▸ Finset.inf'_le t hxK
      have h2 : t x ≤ t m := hm_sup ▸ Finset.le_sup' t hxK
      exact hne_all x m hxne (le_antisymm h2 h1)
    have hmin_m : ∀ x ∈ K, x ≤ m → x = m := by
      intro x hxK hxm
      by_contra hxne
      have hlt : x < m := lt_of_le_of_ne hxm hxne
      have htm_lt : t m < t x := ht_ord.2 m x hlt
      have htx_le : t x ≤ t m := hm_sup ▸ Finset.le_sup' t hxK
      linarith
    have hmax_M : ∀ x ∈ K, M ≤ x → x = M := by
      intro x hxK hMx
      by_contra hxne
      have hlt : M < x := lt_of_le_of_ne hMx (Ne.symm hxne)
      have htx_lt : t x < t M := ht_ord.2 x M hlt
      have htM_le : t M ≤ t x := hM_inf ▸ Finset.inf'_le t hxK
      linarith
    have hmM_mem : (m, M) ∈ cvxMinMaxFinset K := by
      simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hmK, hMK⟩, hmM_ne, hmin_m, hmax_M⟩
    refine Set.mem_biUnion hmM_mem ⟨ht_ord, ?_, ?_, ?_, ?_⟩
    · intro x hxK hxne
      exact lt_of_le_of_ne (hM_inf ▸ Finset.inf'_le t hxK) (hne_all M x (Ne.symm hxne))
    · intro x hxK hxne
      exact lt_of_le_of_ne (hm_sup ▸ Finset.le_sup' t hxK) (hne_all x m hxne)
    · intro v
      exact hne_all v.1 M (fun h ↦ v.2 (h ▸ hMK))
    · rwa [hm_sup, hM_inf] at ht_near
  · intro ht
    rcases Set.mem_iUnion₂.mp ht with ⟨⟨m, M⟩, hmM, ht_ord, hM_min, hm_max, _, hlt⟩
    simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product] at hmM
    rcases hmM with ⟨⟨hmK, hMK⟩, _, _, _⟩
    have hinf_eq : K.inf' hKne t = t M := by
      apply le_antisymm (Finset.inf'_le t hMK)
      exact Finset.le_inf' hKne t fun x hxK ↦ by
        by_cases hxM : x = M
        · rw [hxM]
        · exact (hM_min x hxK hxM).le
    have hsup_eq : K.sup' hKne t = t m := by
      apply le_antisymm
      · exact Finset.sup'_le hKne t fun x hxK ↦ by
          by_cases hxm : x = m
          · rw [hxm]
          · exact (hm_max x hxK hxm).le
      · exact Finset.le_sup' t hmK
    exact ⟨ht_ord, by rwa [hsup_eq, hinf_eq]⟩

lemma cvxSectorSet_pairwiseDisjoint {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hKne : K.Nonempty) :
    (cvxMinMaxFinset K : Set (P × P)).PairwiseDisjoint
      fun p ↦ cvxSectorSet K hKne p.1 p.2 := by
  intro p₁ hp₁ p₂ hp₂ hne
  refine Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
  have hp₁' := Finset.mem_coe.mp hp₁
  have hp₂' := Finset.mem_coe.mp hp₂
  simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product] at hp₁' hp₂'
  rcases hp₁' with ⟨⟨hm₁, hM₁⟩, _⟩
  rcases hp₂' with ⟨⟨hm₂, hM₂⟩, _⟩
  have h1 : p₁.1 = p₂.1 := by
    by_contra h
    exact absurd (lt_trans (ht₁.2.2.1 p₂.1 hm₂ (Ne.symm h)) (ht₂.2.2.1 p₁.1 hm₁ h)) (lt_irrefl _)
  have h2 : p₁.2 = p₂.2 := by
    by_contra h
    exact absurd (lt_trans (ht₁.2.1 p₂.2 hM₂ (Ne.symm h)) (ht₂.2.1 p₁.2 hM₁ h)) (lt_irrefl _)
  exact hne (Prod.ext h1 h2)

/-- BST tail separation for order-convex collision walls:
on `cvxTailSet K`, the tree coordinate `u i` corresponding to `Wall.cvx K hK` is bounded
below by `1 / (2 * (K.card - 1))`. -/
lemma cvx_tail_bst_sep {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : K ∈ cvxWalls P) (hKne : K.Nonempty)
    (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1))
    {i : Fin (Fintype.card P)} (hi : wallOfNode e T i = Wall.cvx K hK)
    {u : Fin (Fintype.card P) → ℝ} (hu : ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1)
    (ht : (fun x : P ↦ toU (Fintype.card P) (treeChart (Fintype.card P) T u) (e.1.symm x)) ∈
      cvxTailSet K hKne) :
    (1 : ℝ) / (2 * ((K.card : ℝ) - 1)) ≤ u i := by
  let n := Fintype.card P
  let Δ := treeChart n T u
  let t : P → ℝ := fun x ↦ toU n Δ (e.1.symm x)
  let j₀ := nonRootNat T i
  let l := (T.subInterval j₀).1
  let r := (T.subInterval j₀).2
  have hlj : 0 ≤ j₀ := Nat.zero_le _
  have hjr : j₀ < n + 1 := nonRootNat_lt T i
  have hb := T.subInterval_bounds hlj hjr
  have hbounds : 0 < l ∧ r < n + 1 := by
    have h1 : l ≠ 0 := by
      intro hl0
      unfold wallOfNode at hi
      simp only [show (T.subInterval (nonRootNat T i)).1 = 0 from hl0, ↓reduceDIte] at hi
      cases hi
    have h2 : r ≠ n + 1 := by
      intro hrn
      unfold wallOfNode at hi
      simp only [show (T.subInterval (nonRootNat T i)).1 ≠ 0 from h1,
        show (T.subInterval (nonRootNat T i)).2 = Fintype.card P + 1 from hrn, ↓reduceDIte] at hi
      cases hi
    exact ⟨Nat.pos_of_ne_zero h1, Nat.lt_of_le_of_ne hb.2.2.2 h2⟩
  have hK_eq : K = Finset.univ.filter fun x : P ↦
      l - 1 ≤ (e.1.symm x).1 ∧ (e.1.symm x).1 < r := by
    unfold wallOfNode at hi
    simp only [show (T.subInterval (nonRootNat T i)).1 ≠ 0 from hbounds.1.ne',
      show (T.subInterval (nonRootNat T i)).2 ≠ Fintype.card P + 1 from hbounds.2.ne,
      ↓reduceDIte] at hi
    injection hi with hEq
    rw [← hEq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [l, r, j₀] at *
    omega
  have hj_lt : l < r := by omega
  have hK_card : K.card = r - l + 1 := by
    rw [hK_eq]
    have hbij : (Finset.univ.filter fun x : P ↦
        l - 1 ≤ (e.1.symm x).1 ∧ (e.1.symm x).1 < r).card =
        (Finset.Ico (l - 1) r).card := by
      refine Finset.card_bij (fun x _ ↦ (e.1.symm x).1) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨h1, h2⟩
      · intro x₁ _ x₂ _ h
        exact e.1.symm.injective (Fin.ext h)
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        have hkn : k < n := by omega
        refine ⟨e.1 ⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [h1, h2]
        · simp
    rw [hbij, Nat.card_Ico]
    omega
  have hu_ext : ∀ j, 0 ≤ j → j < n + 1 → 0 < extU T u j ∧ extU T u j ≤ 1 := by
    intro j _ hj
    unfold extU
    rw [dite_eq_left hj]
    split_ifs with hne
    · exact ⟨(hu _).1, (hu _).2.le⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  let w : ℕ → ℝ := fun k ↦ T.treeWeight (Nat.zero_lt_succ n) (extU T u) k
  let S : ℝ := weightSum n T u
  have hS_pos : 0 < S := by
    unfold S weightSum
    exact Finset.sum_pos (fun k hk ↦ T.treeWeight_pos (Nat.zero_lt_succ _)
      (fun j hj1 hj2 _ ↦ (hu_ext j hj1 hj2).1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hw_pos : ∀ k < n + 1, 0 < w k := fun k _ ↦
    T.treeWeight_pos (Nat.zero_lt_succ _) (fun j hj1 hj2 _ ↦ (hu_ext j hj1 hj2).1)
  have htoU_eq : ∀ m : Fin n, toU n Δ m = (∑ k ∈ Finset.range (m.1 + 1), w k) / S := by
    intro m
    rw [Finset.sum_div]
    have hsum : ∑ k : Fin n with k ≤ m, Δ k =
        ∑ k ∈ Finset.range (m.1 + 1), w k / S := by
      refine Finset.sum_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
        (fun k₁ _ k₂ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; have := m.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)
        (fun k _ ↦ ?_)
      have hk := Δ_full_treeChart n T u hS_pos.ne' ⟨k.1, by omega⟩
      simpa [Δ, Δ_full, k.2, w, S] using hk
    exact hsum
  have ht_formula : ∀ k : Fin n, t (e.1 k) = (∑ m ∈ Finset.range (k.1 + 1), w m) / S := by
    intro k
    change toU n Δ (e.1.symm (e.1 k)) = _
    rw [Equiv.symm_apply_apply, htoU_eq]
  have ht_mono : ∀ k₁ k₂ : Fin n, k₁.1 ≤ k₂.1 → t (e.1 k₁) ≤ t (e.1 k₂) := by
    intro k₁ k₂ hle
    rw [ht_formula k₁, ht_formula k₂]
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun m hm _ ↦ (hw_pos m (by have := Finset.mem_range.mp hm; omega)).le)
  have ht_diff : ∀ k₁ k₂ : Fin n, k₁.1 ≤ k₂.1 →
      t (e.1 k₂) - t (e.1 k₁) = (∑ m ∈ Finset.Ico (k₁.1 + 1) (k₂.1 + 1), w m) / S := by
    intro k₁ k₂ hle
    rw [ht_formula k₁, ht_formula k₂, ← sub_div]
    congr 1
    have hsplit := Finset.sum_range_add_sum_Ico w (show k₁.1 + 1 ≤ k₂.1 + 1 by omega)
    linarith
  let k_lo : Fin n := ⟨l - 1, by omega⟩
  let k_hi : Fin n := ⟨r - 1, by omega⟩
  have hk_lo_mem : e.1 k_lo ∈ K := by
    rw [hK_eq]; simp [k_lo]; omega
  have hk_hi_mem : e.1 k_hi ∈ K := by
    rw [hK_eq]; simp [k_hi]; omega
  have hinf_eq : K.inf' hKne t = t (e.1 k_lo) := by
    apply le_antisymm (Finset.inf'_le t hk_lo_mem)
    refine Finset.le_inf' hKne t fun x hxK ↦ ?_
    rw [hK_eq] at hxK
    rcases (Finset.mem_filter.mp hxK).2 with ⟨h1, _⟩
    have hx_eq : x = e.1 (e.1.symm x) := (e.1.apply_symm_apply x).symm
    rw [hx_eq]
    exact ht_mono k_lo (e.1.symm x) h1
  have hsup_eq : K.sup' hKne t = t (e.1 k_hi) := by
    apply le_antisymm
    · refine Finset.sup'_le hKne t fun x hxK ↦ ?_
      rw [hK_eq] at hxK
      rcases (Finset.mem_filter.mp hxK).2 with ⟨_, h2⟩
      have hx_eq : x = e.1 (e.1.symm x) := (e.1.apply_symm_apply x).symm
      rw [hx_eq]
      exact ht_mono (e.1.symm x) k_hi (by dsimp [k_hi]; omega)
    · exact Finset.le_sup' t hk_hi_mem
  let m_bd := min (w (l - 1)) (w r)
  have hm_bd_pos : 0 < m_bd := lt_min (hw_pos (l - 1) (by omega)) (hw_pos r hbounds.2)
  have hy_ge : m_bd / S ≤ t (e.1 k_lo) := by
    rw [ht_formula k_lo]
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    have hmem : l - 1 ∈ Finset.range (k_lo.1 + 1) := by simp [k_lo]
    exact (min_le_left _ _).trans
      (Finset.single_le_sum (fun m hm ↦ (hw_pos m (by have := Finset.mem_range.mp hm; omega)).le) hmem)
  have hone_sub_y_ge : m_bd / S ≤ 1 - t (e.1 k_lo) := by
    rw [ht_formula k_lo, one_sub_div hS_pos.ne']
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    have hsplit := Finset.sum_range_add_sum_Ico w (show k_lo.1 + 1 ≤ n + 1 by dsimp [k_lo]; omega)
    have hS_eq : S = ∑ m ∈ Finset.range (n + 1), w m := rfl
    have hsub_eq : S - ∑ m ∈ Finset.range (k_lo.1 + 1), w m =
        ∑ m ∈ Finset.Ico (k_lo.1 + 1) (n + 1), w m := by linarith
    rw [hsub_eq]
    have hmem : r ∈ Finset.Ico (k_lo.1 + 1) (n + 1) := by
      simp [Finset.mem_Ico, k_lo]; omega
    exact (min_le_right _ _).trans
      (Finset.single_le_sum (fun m hm ↦ (hw_pos m (Finset.mem_Ico.mp hm).2).le) hmem)
  have hv_ge : ∀ v : {x : P // x ∉ K}, m_bd / S ≤ |t v.1 - t (e.1 k_lo)| := by
    intro v
    set kv := e.1.symm v.1
    have hv_eq : v.1 = e.1 kv := (e.1.apply_symm_apply v.1).symm
    have hnot : ¬ (l - 1 ≤ kv.1 ∧ kv.1 < r) := by
      intro h
      exact v.2 ((Finset.ext_iff.mp hK_eq v.1).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have htv_eq : t v.1 = t (e.1 kv) := by rw [hv_eq]
    rw [htv_eq]
    by_cases hlt : kv.1 < l - 1
    · have hle : kv.1 ≤ k_lo.1 := by dsimp [k_lo]; omega
      have hnonneg : 0 ≤ t (e.1 k_lo) - t (e.1 kv) := sub_nonneg.mpr (ht_mono kv k_lo hle)
      rw [abs_sub_comm, abs_of_nonneg hnonneg, ht_diff kv k_lo hle]
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      have hmem : l - 1 ∈ Finset.Ico (kv.1 + 1) (k_lo.1 + 1) := by
        simp [Finset.mem_Ico, k_lo]; omega
      exact (min_le_left _ _).trans
        (Finset.single_le_sum (fun m hm ↦ (hw_pos m (by have := (Finset.mem_Ico.mp hm).2; omega)).le) hmem)
    · have hge : r ≤ kv.1 := by omega
      have hle : k_lo.1 ≤ kv.1 := by dsimp [k_lo]; omega
      have hnonneg : 0 ≤ t (e.1 kv) - t (e.1 k_lo) := sub_nonneg.mpr (ht_mono k_lo kv hle)
      rw [abs_of_nonneg hnonneg, ht_diff k_lo kv hle]
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      have hmem : r ∈ Finset.Ico (k_lo.1 + 1) (kv.1 + 1) := by
        simp [Finset.mem_Ico, k_lo]; omega
      exact (min_le_right _ _).trans
        (Finset.single_le_sum (fun m hm ↦ (hw_pos m (by have := (Finset.mem_Ico.mp hm).2; omega)).le) hmem)
  have hdelta_ge : (1 / 2 : ℝ) * (m_bd / S) ≤ cvxDelta K hKne t := by
    unfold cvxDelta
    rw [hinf_eq]
    refine mul_le_mul_of_nonneg_left (le_fold_min _ _ _ _ (le_min hy_ge hone_sub_y_ge) fun v _ ↦ hv_ge v)
      (by norm_num)
  have hdiff_le : K.sup' hKne t - K.inf' hKne t ≤
      ((K.card : ℝ) - 1) * u i * (m_bd / S) := by
    rw [hsup_eq, hinf_eq, ht_diff k_lo k_hi (by dsimp [k_lo, k_hi]; omega)]
    have hIco_eq : Finset.Ico (k_lo.1 + 1) (k_hi.1 + 1) = Finset.Ico l r := by
      congr 1 <;> dsimp [k_lo, k_hi] <;> omega
    rw [hIco_eq]
    have hterm_le : ∀ m ∈ Finset.Ico l r, w m ≤ u i * m_bd := by
      intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
      have hanc : T.isAnc j₀ m := by unfold IntervalBST.isAnc; exact ⟨h1, h2⟩
      have hL := treeWeight_le_mul_of_subInterval_left T (Nat.zero_lt_succ n) hu_ext hlj hjr hbounds.1 hanc
      rw [extU_nonRootNat] at hL
      have hR := treeWeight_le_mul_of_subInterval_right T (Nat.zero_lt_succ n) hu_ext hlj hjr hbounds.2 hanc
      rw [extU_nonRootNat] at hR
      rw [mul_min_of_nonneg _ _ (hu i).1.le]
      exact le_min hL hR
    have hsum_le : ∑ m ∈ Finset.Ico l r, w m ≤ ((Finset.Ico l r).card : ℝ) * (u i * m_bd) := by
      calc ∑ m ∈ Finset.Ico l r, w m
          ≤ ∑ _m ∈ Finset.Ico l r, (u i * m_bd) := Finset.sum_le_sum hterm_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : ((Finset.Ico l r).card : ℝ) = (K.card : ℝ) - 1 := by
      rw [Nat.card_Ico]
      have : r - l + 1 = K.card := hK_card.symm
      have hcast : ((r - l : ℕ) : ℝ) + 1 = (K.card : ℝ) := by exact_mod_cast this
      linarith
    rw [hcard_eq] at hsum_le
    calc (∑ m ∈ Finset.Ico l r, w m) / S
        ≤ (((K.card : ℝ) - 1) * (u i * m_bd)) / S :=
          div_le_div_of_nonneg_right hsum_le hS_pos.le
      _ = ((K.card : ℝ) - 1) * u i * (m_bd / S) := by ring
  have hineq : (1 / 2 : ℝ) * (m_bd / S) ≤ ((K.card : ℝ) - 1) * u i * (m_bd / S) :=
    hdelta_ge.trans (ht.2.trans hdiff_le)
  have hpos_ms : 0 < m_bd / S := div_pos hm_bd_pos hS_pos
  have hhalf : (1 / 2 : ℝ) ≤ ((K.card : ℝ) - 1) * u i :=
    le_of_mul_le_mul_right hineq hpos_ms
  have hKcard_pos : (0 : ℝ) < (K.card : ℝ) - 1 := by
    have : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
    have : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast this
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((K.card : ℝ) - 1))]
  linarith

/-- On `cvxTailSet K`, the real kernel at `Re(p₀)` is integrable (even though `L_K^cvx(p₀) = 0`),
and therefore `ε * ∫_{cvxTailSet K} kernel(p₀ + ε v_K) → 0`. -/
lemma integrableOn_cvxTailSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : K ∈ cvxWalls P) (hKne : K.Nonempty)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re) :
    IntegrableOn (posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re)
      (fun x ↦ (p₀.2.1 x).re) (fun x y ↦ (p₀.2.2 x y).re))
      (cvxTailSet K hKne) volume := by
  have hKcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
  have hKpos : (0 : ℝ) < (K.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hKcard
    linarith
  refine integrableOn_tail_of_single_wall_zero (Wall.cvx K hK) p₀ h0 hpos
    (cvxTailSet K hKne) (measurableSet_cvxTailSet K hKne) (fun t ht ↦ ht.1)
    (1 / (2 * ((K.card : ℝ) - 1))) (by positivity) ?_
  intro e T u hu ht i hi
  exact cvx_tail_bst_sep K hK hKne e T hi hu ht

/-- Blowup coordinate map for a sector `(m, M) ∈ cvxMinMaxFinset K`:
`(t_out, r, s) ↦ t` where
- `t v = t_out ⟨some v⟩` for `v ∉ K`,
- `t M = t_out ⟨none⟩`,
- `t m = t_out ⟨none⟩ + r`,
- `t x = t_out ⟨none⟩ + r * s x` for `x ∈ K \ {m, M}`. -/
def cvxCombine {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) (m M : P)
    (t_out : QuotientPoset P K hK → ℝ) (r : ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) : P → ℝ :=
  fun x ↦
    if hxK : x ∈ K then
      if hxm : x = m then t_out ⟨none⟩ + r
      else if hxM : x = M then t_out ⟨none⟩
      else t_out ⟨none⟩ + r * s ⟨x, hxK, hxm, hxM⟩
    else
      t_out ⟨some ⟨x, hxK⟩⟩

/-- Inverse blowup map: extracts `(t_out, r, s)` from `t`. -/
noncomputable def cvxSplit {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) (m M : P) (t : P → ℝ) :
    (QuotientPoset P K hK → ℝ) × ℝ × ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) :=
  (fun q ↦ match q.val with
    | none => t M
    | some v => t v.1,
   t m - t M,
   fun x ↦ (t x.1 - t M) / (t m - t M))

lemma cvxCombine_out {P : Type*} [PartialOrder P] [DecidableEq P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (t_out : QuotientPoset P K hK → ℝ) (r : ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) (v : {x : P // x ∉ K}) :
    cvxCombine K hK m M t_out r s v.1 = t_out ⟨some v⟩ := by
  simp [cvxCombine, v.2]

lemma cvxCombine_M {P : Type*} [PartialOrder P] [DecidableEq P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (hMK : M ∈ K) (hmM : m ≠ M)
    (t_out : QuotientPoset P K hK → ℝ) (r : ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) :
    cvxCombine K hK m M t_out r s M = t_out ⟨none⟩ := by
  simp [cvxCombine, hMK, Ne.symm hmM]

lemma cvxCombine_m {P : Type*} [PartialOrder P] [DecidableEq P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (hmK : m ∈ K)
    (t_out : QuotientPoset P K hK → ℝ) (r : ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) :
    cvxCombine K hK m M t_out r s m = t_out ⟨none⟩ + r := by
  simp [cvxCombine, hmK]

lemma cvxCombine_inner {P : Type*} [PartialOrder P] [DecidableEq P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (t_out : QuotientPoset P K hK → ℝ) (r : ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ)
    (x : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}) :
    cvxCombine K hK m M t_out r s x.1 = t_out ⟨none⟩ + r * s x := by
  simp [cvxCombine, x.2.1, x.2.2.1, x.2.2.2]

/-- Exact characterization of `cvxCombine K hK m M t_out r s ∈ cvxSectorSet K hKne m M`. -/
lemma mem_cvxSectorSet_iff_split {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) (hKne : K.Nonempty)
    {m M : P} (hmM : (m, M) ∈ cvxMinMaxFinset K)
    (t_out : QuotientPoset P K hK → ℝ) (r : ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) :
    cvxCombine K hK m M t_out r s ∈ cvxSectorSet K hKne m M ↔
      (t_out ∈ MultipleZeta.orderPolytope (QuotientPoset P K hK) ∧
        (∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩)) ∧
      r ∈ Set.Ioo (0 : ℝ) (cvxDeltaOut hK t_out) ∧
      s ∈ MultipleZeta.orderPolytope {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} := by
  simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product] at hmM
  rcases hmM with ⟨⟨hmK, hMK⟩, hmM_ne, hmin, hmax⟩
  set t := cvxCombine K hK m M t_out r s
  have htM : t M = t_out ⟨none⟩ := cvxCombine_M hK hMK hmM_ne t_out r s
  have htm : t m = t_out ⟨none⟩ + r := cvxCombine_m hK hmK t_out r s
  have htv : ∀ v : {x : P // x ∉ K}, t v.1 = t_out ⟨some v⟩ := cvxCombine_out hK t_out r s
  have htx : ∀ x : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}, t x.1 = t_out ⟨none⟩ + r * s x :=
    cvxCombine_inner hK t_out r s
  -- Whenever `t M` is the minimum on `K`, `cvxDelta K t = cvxDeltaOut hK t_out`.
  have hdelta_eq : (∀ x ∈ K, t M ≤ t x) → cvxDelta K hKne t = cvxDeltaOut hK t_out := by
    intro hMle
    have hinf : K.inf' hKne t = t M :=
      le_antisymm (Finset.inf'_le t hMK) (Finset.le_inf' hKne t hMle)
    unfold cvxDelta cvxDeltaOut
    rw [hinf, htM]
    simp_rw [htv]
  constructor
  · rintro ⟨ht_ord, hM_min, hm_max, hv_ne, hr_lt⟩
    have hr_pos : 0 < r := by
      have := hM_min m hmK hmM_ne
      rw [htM, htm] at this; linarith
    have hMle : ∀ x ∈ K, t M ≤ t x := fun x hxK ↦ by
      by_cases hxM : x = M
      · rw [hxM]
      · exact (hM_min x hxK hxM).le
    rw [hdelta_eq hMle, htm, htM, add_sub_cancel_left] at hr_lt
    have hv_ne' : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩ := by
      intro v; rw [← htv v, ← htM]; exact hv_ne v
    -- Helper: if `k ∈ K` and `v ∉ K` with `k < v`, then `t_out ⟨some v⟩ < t_out ⟨none⟩`.
    have hkv_lt : ∀ (k : P) (_hk : k ∈ K) (v : {x : P // x ∉ K}), k < v.1 →
        t_out ⟨some v⟩ < t_out ⟨none⟩ := by
      intro k hk v hlt
      have h1 : t v.1 < t k := ht_ord.2 v.1 k hlt
      have h2 : t k ≤ t m := by
        by_cases hkm : k = m
        · rw [hkm]
        · exact (hm_max k hk hkm).le
      have h3 : t_out ⟨some v⟩ < t_out ⟨none⟩ + r := by rw [← htv v, ← htm]; linarith
      have hr_half : r < (1 / 2 : ℝ) * |t_out ⟨some v⟩ - t_out ⟨none⟩| :=
        lt_of_lt_of_le hr_lt (cvxDeltaOut_le_half_abs hK t_out v)
      by_contra hge
      push Not at hge
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hr_half
      linarith
    -- Helper: if `v ∉ K` and `k ∈ K` with `v < k`, then `t_out ⟨none⟩ < t_out ⟨some v⟩`.
    have hvk_lt : ∀ (v : {x : P // x ∉ K}) (k : P) (_hk : k ∈ K), v.1 < k →
        t_out ⟨none⟩ < t_out ⟨some v⟩ := by
      intro v k hk hlt
      have h1 : t k < t v.1 := ht_ord.2 k v.1 hlt
      have h2 : t M ≤ t k := hMle k hk
      rw [← htM, ← htv v]
      linarith
    -- Show `t_out ∈ orderPolytope (QuotientPoset P K hK)`.
    have ht_out_mem : t_out ∈ MultipleZeta.orderPolytope (QuotientPoset P K hK) := by
      refine ⟨fun q ↦ ?_, fun q₁ q₂ hlt ↦ ?_⟩
      · rcases q with ⟨_ | v⟩
        · rw [← htM]; exact ht_ord.1 M
        · rw [← htv v]; exact ht_ord.1 v.1
      · rcases q₁ with ⟨_ | v₁⟩ <;> rcases q₂ with ⟨_ | v₂⟩
        · exact absurd rfl hlt.ne
        · rcases hlt.le with ⟨k, hk, hvk⟩
          exact hvk_lt v₂ k hk (lt_of_le_of_ne hvk (fun h ↦ v₂.2 (h.symm ▸ hk)))
        · rcases hlt.le with ⟨k, hk, hkv⟩
          exact hkv_lt k hk v₁ (lt_of_le_of_ne hkv (fun h ↦ v₁.2 (h ▸ hk)))
        · rcases hlt.le with hle | ⟨k₁, hk₁, k₂, hk₂, hv₂k₁, hk₂v₁⟩
          · rw [← htv v₁, ← htv v₂]
            exact ht_ord.2 v₁.1 v₂.1 (lt_of_le_of_ne hle fun h ↦
              hlt.ne (by congr 1; exact congrArg some (Subtype.ext h)))
          · exact lt_trans (hkv_lt k₂ hk₂ v₁ (lt_of_le_of_ne hk₂v₁ fun h ↦ v₁.2 (h ▸ hk₂)))
              (hvk_lt v₂ k₁ hk₁ (lt_of_le_of_ne hv₂k₁ fun h ↦ v₂.2 (h.symm ▸ hk₁)))
    -- Show `s ∈ orderPolytope {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}`.
    have hs_mem : s ∈ MultipleZeta.orderPolytope {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} := by
      refine ⟨fun x ↦ ?_, fun x₁ x₂ hlt ↦ ?_⟩
      · have h1 := hM_min x.1 x.2.1 x.2.2.2
        have h2 := hm_max x.1 x.2.1 x.2.2.1
        rw [htM, htx x] at h1
        rw [htm, htx x] at h2
        exact ⟨by nlinarith, by nlinarith⟩
      · have h1 : t x₁.1 < t x₂.1 := ht_ord.2 x₁.1 x₂.1 hlt
        rw [htx x₁, htx x₂] at h1
        nlinarith
    exact ⟨⟨ht_out_mem, hv_ne'⟩, ⟨hr_pos, hr_lt⟩, hs_mem⟩
  · rintro ⟨⟨ht_out_mem, hv_ne'⟩, ⟨hr_pos, hr_lt⟩, hs_mem⟩
    have hr_half_y : r < (1 / 2 : ℝ) * t_out ⟨none⟩ :=
      lt_of_lt_of_le hr_lt (cvxDeltaOut_le_half_y hK t_out)
    have hr_half_1y : r < (1 / 2 : ℝ) * (1 - t_out ⟨none⟩) :=
      lt_of_lt_of_le hr_lt (cvxDeltaOut_le_half_one_sub_y hK t_out)
    have hr_half_v : ∀ v : {x : P // x ∉ K},
        r < (1 / 2 : ℝ) * |t_out ⟨some v⟩ - t_out ⟨none⟩| :=
      fun v ↦ lt_of_lt_of_le hr_lt (cvxDeltaOut_le_half_abs hK t_out v)
    -- Every `x ∈ K` satisfies `t M ≤ t x ≤ t m` with strictness when `x ≠ M` / `x ≠ m`.
    have hM_min : ∀ x ∈ K, x ≠ M → t M < t x := by
      intro x hxK hxM
      rw [htM]
      by_cases hxm : x = m
      · rw [hxm, htm]; linarith
      · rw [htx ⟨x, hxK, hxm, hxM⟩]
        have := (hs_mem.1 ⟨x, hxK, hxm, hxM⟩).1
        nlinarith
    have hm_max : ∀ x ∈ K, x ≠ m → t x < t m := by
      intro x hxK hxm
      rw [htm]
      by_cases hxM : x = M
      · rw [hxM, htM]; linarith
      · rw [htx ⟨x, hxK, hxm, hxM⟩]
        have := (hs_mem.1 ⟨x, hxK, hxm, hxM⟩).2
        nlinarith
    have hMle : ∀ x ∈ K, t M ≤ t x := fun x hxK ↦ by
      by_cases hxM : x = M
      · rw [hxM]
      · exact (hM_min x hxK hxM).le
    have hle_m : ∀ x ∈ K, t x ≤ t m := fun x hxK ↦ by
      by_cases hxm : x = m
      · rw [hxm]
      · exact (hm_max x hxK hxm).le
    have hy01 := ht_out_mem.1 ⟨none⟩
    -- Check `t ∈ orderPolytope P`.
    have ht_ord : t ∈ MultipleZeta.orderPolytope P := by
      refine ⟨fun x ↦ ?_, fun x₁ x₂ hlt ↦ ?_⟩
      · by_cases hxK : x ∈ K
        · have h1 := hMle x hxK
          have h2 := hle_m x hxK
          rw [htM] at h1; rw [htm] at h2
          exact ⟨by linarith [hy01.1], by linarith [hy01.2, hr_half_1y]⟩
        · rw [htv ⟨x, hxK⟩]; exact ht_out_mem.1 ⟨some ⟨x, hxK⟩⟩
      · by_cases hx₁ : x₁ ∈ K <;> by_cases hx₂ : x₂ ∈ K
        · -- Both in `K`, `x₂ < x₁`.
          by_cases h2m : x₂ = m
          · subst h2m; exact hm_max x₁ hx₁ hlt.ne'
          · by_cases h1M : x₁ = M
            · subst h1M; exact hM_min x₂ hx₂ hlt.ne
            · have h2M : x₂ ≠ M := fun h ↦ h1M (hmax x₁ hx₁ (h ▸ hlt.le))
              have h1m : x₁ ≠ m := fun h ↦ h2m (hmin x₂ hx₂ (h ▸ hlt.le))
              rw [htx ⟨x₁, hx₁, h1m, h1M⟩, htx ⟨x₂, hx₂, h2m, h2M⟩]
              have hlt' : (⟨x₂, hx₂, h2m, h2M⟩ : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}) <
                  ⟨x₁, hx₁, h1m, h1M⟩ := hlt
              have hs_lt := hs_mem.2 ⟨x₁, hx₁, h1m, h1M⟩ ⟨x₂, hx₂, h2m, h2M⟩ hlt'
              nlinarith
        · -- `x₁ ∈ K`, `x₂ ∉ K`, `x₂ < x₁`: then `⟨some v₂⟩ < ⟨none⟩` in `QuotientPoset P K hK`.
          let v₂ : {x : P // x ∉ K} := ⟨x₂, hx₂⟩
          have hq_lt : (⟨some v₂⟩ : QuotientPoset P K hK) < ⟨none⟩ :=
            lt_of_le_of_ne ⟨x₁, hx₁, hlt.le⟩ (by simp)
          have hout_lt : t_out ⟨none⟩ < t_out ⟨some v₂⟩ :=
            ht_out_mem.2 ⟨none⟩ ⟨some v₂⟩ hq_lt
          have hrv := hr_half_v v₂
          rw [abs_of_pos (sub_pos.mpr hout_lt)] at hrv
          calc t x₁ ≤ t m := hle_m x₁ hx₁
            _ = t_out ⟨none⟩ + r := htm
            _ < t_out ⟨some v₂⟩ := by linarith
            _ = t x₂ := (htv v₂).symm
        · -- `x₁ ∉ K`, `x₂ ∈ K`, `x₂ < x₁`: then `⟨none⟩ < ⟨some v₁⟩` in `QuotientPoset P K hK`.
          let v₁ : {x : P // x ∉ K} := ⟨x₁, hx₁⟩
          have hq_lt : (⟨none⟩ : QuotientPoset P K hK) < ⟨some v₁⟩ :=
            lt_of_le_of_ne ⟨x₂, hx₂, hlt.le⟩ (by simp)
          have hout_lt : t_out ⟨some v₁⟩ < t_out ⟨none⟩ :=
            ht_out_mem.2 ⟨some v₁⟩ ⟨none⟩ hq_lt
          calc t x₁ = t_out ⟨some v₁⟩ := htv v₁
            _ < t_out ⟨none⟩ := hout_lt
            _ = t M := htM.symm
            _ ≤ t x₂ := hMle x₂ hx₂
        · -- Both outside `K`, `x₂ < x₁`.
          let v₁ : {x : P // x ∉ K} := ⟨x₁, hx₁⟩
          let v₂ : {x : P // x ∉ K} := ⟨x₂, hx₂⟩
          have hq_lt : (⟨some v₂⟩ : QuotientPoset P K hK) < ⟨some v₁⟩ :=
            lt_of_le_of_ne (Or.inl hlt.le) (by
              intro h; injection h with h'; injection h' with h''
              exact hlt.ne (congrArg Subtype.val h''))
          rw [htv v₁, htv v₂]
          exact ht_out_mem.2 ⟨some v₁⟩ ⟨some v₂⟩ hq_lt
    refine ⟨ht_ord, hM_min, hm_max, ?_, ?_⟩
    · intro v; rw [htv v, htM]; exact hv_ne' v
    · rw [hdelta_eq hMle, htm, htM, add_sub_cancel_left]; exact hr_lt

/-- Pure `r`-dependent remainder factor in the order-convex blowup `t = cvxCombine K hK m M t_out r s`
(independent of `ε`, equals `1` at `r = 0`). -/
noncomputable def cvxRRemFactor {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) (m M : P)
    (p₀ : ParamSpace P)
    (t_out : QuotientPoset P K hK → ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) (r : ℝ) : ℂ :=
  let y := t_out ⟨none⟩
  let g := fun x : P ↦
    if hx : x = m then (1 : ℝ)
    else if hxM : x = M then (0 : ℝ)
    else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩
    else 0
  let F_a : ℂ :=
    ∏ x ∈ K, ((1 + r * g x / y : ℝ) : ℂ) ^ (p₀.1 x - 1)
  let F_b : ℂ :=
    ∏ x ∈ K, ((1 - r * g x / (1 - y) : ℝ) : ℂ) ^ (p₀.2.1 x - 1)
  let F_cross : ℂ :=
    ∏ v : {x : P // x ∉ K}, ∏ x ∈ K,
      ((1 + r * g x / (y - t_out ⟨some v⟩) : ℝ) : ℂ) ^ (p₀.2.2 x v.1 + p₀.2.2 v.1 x)
  F_a * F_b * F_cross

/-- Pure `(ε, s)`-dependent factor in the order-convex blowup (independent of `r` and `t_out`). -/
noncomputable def cvxEpsFactor {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (m M : P) (ε : ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) : ℂ :=
  (∏ x ∈ (Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}),
    ((s x : ℂ) ^ ((2 * ε / (K.offDiag.card : ℝ) : ℝ) : ℂ)) *
    (((1 - s x : ℝ) : ℂ) ^ ((2 * ε / (K.offDiag.card : ℝ) : ℝ) : ℂ))) *
  (∏ pq ∈ (Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}).offDiag,
    ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ ((ε / (K.offDiag.card : ℝ) : ℝ) : ℂ))

/-- Exact kernel factorization under the order-convex blowup `cvxCombine K hK m M t_out r s`. -/
lemma kernel_cvx_blowup {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hK : K ∈ cvxWalls P) (hKne : K.Nonempty)
    {m M : P} (hmM : (m, M) ∈ cvxMinMaxFinset K)
    {p₀ : ParamSpace P} (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0)
    (ε : ℝ)
    {t_out : QuotientPoset P K (Finset.mem_filter.mp hK).2.2 → ℝ}
    {r : ℝ}
    {s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ}
    (ht_out : t_out ∈ MultipleZeta.orderPolytope (QuotientPoset P K (Finset.mem_filter.mp hK).2.2))
    (hv_ne : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩)
    (hr : r ∈ Set.Ioo (0 : ℝ) (cvxDeltaOut (Finset.mem_filter.mp hK).2.2 t_out))
    (hs : s ∈ MultipleZeta.orderPolytope {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M})
    (hs_ne : ∀ x y : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}, x ≠ y → s x ≠ s y) :
    let hKord := (Finset.mem_filter.mp hK).2.2
    let p_eps := p₀ + (ε : ℂ) • cvxTransverseDir K
    let p_out := cvxOuterParam K hKord p₀
    let p_in := cvxInnerParam K m M p₀
    ((r ^ (K.card - 2) : ℝ) : ℂ) *
      posetSelbergKernelℂ P p_eps (cvxCombine K hKord m M t_out r s) =
      posetSelbergKernelℂ (QuotientPoset P K hKord) p_out t_out *
      posetSelbergKernelℂ {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} p_in s *
      cvxEpsFactor K m M ε s *
      (((r : ℂ) ^ ((ε : ℂ) - 1)) * cvxRRemFactor K hKord m M p₀ t_out s r) := by
  have hKord : Set.OrdConnected (K : Set P) := (Finset.mem_filter.mp hK).2.2
  have hKcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
  simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product] at hmM
  rcases hmM with ⟨⟨hmK, hMK⟩, hmM_ne, _, _⟩
  set p_eps := p₀ + (ε : ℂ) • cvxTransverseDir K
  set p_out := cvxOuterParam K hKord p₀
  set p_in := cvxInnerParam K m M p₀
  set t := cvxCombine K hKord m M t_out r s
  set y := t_out ⟨none⟩
  have hy0 : 0 < y := (ht_out.1 ⟨none⟩).1
  have h1y0 : 0 < 1 - y := by linarith [(ht_out.1 ⟨none⟩).2]
  have hr_pos : 0 < r := hr.1
  have hr_half_y : r < (1 / 2 : ℝ) * y :=
    lt_of_lt_of_le hr.2 (cvxDeltaOut_le_half_y hKord t_out)
  have hr_half_1y : r < (1 / 2 : ℝ) * (1 - y) :=
    lt_of_lt_of_le hr.2 (cvxDeltaOut_le_half_one_sub_y hKord t_out)
  have hr_half_v : ∀ v : {x : P // x ∉ K}, r < (1 / 2 : ℝ) * |t_out ⟨some v⟩ - y| :=
    fun v ↦ lt_of_lt_of_le hr.2 (cvxDeltaOut_le_half_abs hKord t_out v)
  let g : P → ℝ := fun x ↦
    if hx : x = m then 1
    else if hxM : x = M then 0
    else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩
    else 0
  have hg_bounds : ∀ x ∈ K, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x hxK
    dsimp only [g]
    split_ifs with h1 h2
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨(hs.1 ⟨x, hxK, h1, h2⟩).1.le, (hs.1 ⟨x, hxK, h1, h2⟩).2.le⟩
  have ht_K : ∀ x ∈ K, t x = y + r * g x := by
    intro x hxK
    simp only [t, cvxCombine, g, hxK, ↓reduceDIte]
    split_ifs <;> ring
  have htv : ∀ v : {x : P // x ∉ K}, t v.1 = t_out ⟨some v⟩ := cvxCombine_out hKord t_out r s
  -- Useful real-product cpow splitting helper for positive reals.
  have hcpow_mul : ∀ (u w : ℝ) (hu : 0 < u) (hw : 0 < w) (z : ℂ),
      ((u * w : ℝ) : ℂ) ^ z = (u : ℂ) ^ z * (w : ℂ) ^ z := fun u w hu hw z ↦ by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu.le hw.le]
  -- Partition `Finset.univ : Finset P` into `K` and `Kᶜ`.
  let embOutP : {x : P // x ∉ K} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  let embOutQ : {x : P // x ∉ K} ↪ QuotientPoset P K hKord :=
    ⟨fun v ↦ ⟨some v⟩, fun _ _ h ↦ Option.some.inj (congrArg QuotientPoset.val h)⟩
  let Kc : Finset P := (Finset.univ : Finset {x : P // x ∉ K}).map embOutP
  have hdisj_KKc : Disjoint K Kc := Finset.disjoint_left.mpr fun x hxK hxKc ↦ by
    rcases Finset.mem_map.mp hxKc with ⟨v, _, rfl⟩; exact v.2 hxK
  have huniv_P : (Finset.univ : Finset P) = K ∪ Kc := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Kc, Finset.mem_map, embOutP,
      Function.Embedding.coeFn_mk, true_and, true_iff]
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr ⟨⟨x, hxK⟩, rfl⟩
  have hnone_not : (⟨none⟩ : QuotientPoset P K hKord) ∉
      (Finset.univ : Finset {x : P // x ∉ K}).map embOutQ := by
    intro h; rcases Finset.mem_map.mp h with ⟨v, _, hv⟩; cases hv
  have huniv_Q : (Finset.univ : Finset (QuotientPoset P K hKord)) =
      insert ⟨none⟩ ((Finset.univ : Finset {x : P // x ∉ K}).map embOutQ) := by
    ext ⟨_ | v⟩
    · simp
    · simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      exact Or.inr ⟨v, rfl⟩
  -- 1. Factor the `a`-product: `∏_{x ∈ P} (t x)^(a_eps x - 1)`.
  have hprod_a : ∏ x : P, (t x : ℂ) ^ (p_eps.1 x - 1) =
      (∏ q : QuotientPoset P K hKord, (t_out q : ℂ) ^ (p_out.1 q - 1)) *
      (y : ℂ) ^ (-(K.card : ℂ) + 1 + ((K.card : ℂ) - 1)) *
      (∏ x ∈ K, ((1 + r * g x / y : ℝ) : ℂ) ^ (p₀.1 x - 1)) := by
    have ha_eps : ∀ x, p_eps.1 x = p₀.1 x := fun x ↦ by simp [p_eps, cvxTransverseDir]
    simp_rw [ha_eps]
    rw [huniv_P, Finset.prod_union hdisj_KKc, huniv_Q, Finset.prod_insert hnone_not]
    have hembP : ∀ v : {x : P // x ∉ K}, embOutP v = v.1 := fun _ ↦ rfl
    have hembQ : ∀ v : {x : P // x ∉ K}, embOutQ v = ⟨some v⟩ := fun _ ↦ rfl
    simp only [Kc, Finset.prod_map, hembP, hembQ, htv, p_out, cvxOuterParam]
    have hK_a : ∏ x ∈ K, (t x : ℂ) ^ (p₀.1 x - 1) =
        (y : ℂ) ^ (∑ x ∈ K, (p₀.1 x - 1)) *
        ∏ x ∈ K, ((1 + r * g x / y : ℝ) : ℂ) ^ (p₀.1 x - 1) := by
      rw [cpow_sum_cvx _ (Complex.ofReal_ne_zero.mpr hy0.ne'), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hxK ↦ ?_
      have hfac_pos : 0 < 1 + r * g x / y := by
        have := (hg_bounds x hxK).1
        positivity
      rw [ht_K x hxK, show y + r * g x = y * (1 + r * g x / y) by field_simp [hy0.ne']]
      exact hcpow_mul y (1 + r * g x / y) hy0 hfac_pos _
    rw [hK_a]
    have hexp : ∑ x ∈ K, (p₀.1 x - 1) = ((∑ x ∈ K, p₀.1 x) - ((K.card : ℂ) - 1)) - 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    rw [hexp]
    have hzero : -(K.card : ℂ) + 1 + ((K.card : ℂ) - 1) = 0 := by ring
    rw [hzero, Complex.cpow_zero, mul_one]
    have hy_eq : (y : ℂ) = (t_out ⟨none⟩ : ℂ) := rfl
    rw [hy_eq]
    ring
  -- Simplify the trivial `y^0` factor out of `hprod_a`.
  have hprod_a' : ∏ x : P, (t x : ℂ) ^ (p_eps.1 x - 1) =
      (∏ q : QuotientPoset P K hKord, (t_out q : ℂ) ^ (p_out.1 q - 1)) *
      (∏ x ∈ K, ((1 + r * g x / y : ℝ) : ℂ) ^ (p₀.1 x - 1)) := by
    rw [hprod_a]
    have hzero : -(K.card : ℂ) + 1 + ((K.card : ℂ) - 1) = 0 := by ring
    rw [hzero, Complex.cpow_zero, mul_one]
  -- 2. Factor the `b`-product: `∏_{x ∈ P} (1 - t x)^(b_eps x - 1)`.
  have hprod_b : ∏ x : P, ((1 - t x : ℝ) : ℂ) ^ (p_eps.2.1 x - 1) =
      (∏ q : QuotientPoset P K hKord, ((1 - t_out q : ℝ) : ℂ) ^ (p_out.2.1 q - 1)) *
      (∏ x ∈ K, ((1 - r * g x / (1 - y) : ℝ) : ℂ) ^ (p₀.2.1 x - 1)) := by
    have hb_eps : ∀ x, p_eps.2.1 x = p₀.2.1 x := fun x ↦ by simp [p_eps, cvxTransverseDir]
    simp_rw [hb_eps]
    rw [huniv_P, Finset.prod_union hdisj_KKc, huniv_Q, Finset.prod_insert hnone_not]
    have hembP : ∀ v : {x : P // x ∉ K}, embOutP v = v.1 := fun _ ↦ rfl
    have hembQ : ∀ v : {x : P // x ∉ K}, embOutQ v = ⟨some v⟩ := fun _ ↦ rfl
    simp only [Kc, Finset.prod_map, hembP, hembQ, htv, p_out, cvxOuterParam]
    have hK_b : ∏ x ∈ K, ((1 - t x : ℝ) : ℂ) ^ (p₀.2.1 x - 1) =
        ((1 - y : ℝ) : ℂ) ^ (∑ x ∈ K, (p₀.2.1 x - 1)) *
        ∏ x ∈ K, ((1 - r * g x / (1 - y) : ℝ) : ℂ) ^ (p₀.2.1 x - 1) := by
      rw [cpow_sum_cvx _ (Complex.ofReal_ne_zero.mpr h1y0.ne'), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hxK ↦ ?_
      have hg1 := (hg_bounds x hxK).2
      have hrg : r * g x < (1 / 2 : ℝ) * (1 - y) := by
        calc r * g x ≤ r * 1 := mul_le_mul_of_nonneg_left hg1 hr_pos.le
          _ = r := mul_one r
          _ < (1 / 2 : ℝ) * (1 - y) := hr_half_1y
      have hfac_pos : 0 < 1 - r * g x / (1 - y) := by
        rw [sub_pos, div_lt_one h1y0]; linarith
      rw [ht_K x hxK, show 1 - (y + r * g x) = (1 - y) * (1 - r * g x / (1 - y)) by
        field_simp [h1y0.ne']; ring]
      exact hcpow_mul (1 - y) (1 - r * g x / (1 - y)) h1y0 hfac_pos _
    rw [hK_b]
    have hexp : ∑ x ∈ K, (p₀.2.1 x - 1) = ((∑ x ∈ K, p₀.2.1 x) - ((K.card : ℂ) - 1)) - 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    rw [hexp]
    have hy_eq : ((1 - y : ℝ) : ℂ) = ((1 - t_out ⟨none⟩ : ℝ) : ℂ) := rfl
    rw [hy_eq]
    ring
  -- 3. Factor the off-diagonal `c`-product into `K.offDiag`, `Kc.offDiag`, and `K × Kc`.
  have hprod_c_split :
      ∏ pq ∈ (Finset.univ : Finset P).offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2) =
      (∏ pq ∈ K.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2)) *
      (∏ pq ∈ Kc.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2)) *
      (∏ x ∈ K, ∏ b ∈ Kc,
        ((|t x - t b| : ℝ) : ℂ) ^ (p_eps.2.2 x b) * ((|t b - t x| : ℝ) : ℂ) ^ (p_eps.2.2 b x)) := by
    rw [huniv_P, prod_offDiag_union_disjoint_cvx K Kc hdisj_KKc
      (f := fun a b ↦ ((|t a - t b| : ℝ) : ℂ) ^ (p_eps.2.2 a b))]
  -- 3a. Outer `Kc.offDiag` + cross `K × Kc` gives `∏_{Q.offDiag} |t_out q₁ - t_out q₂|^{c_out} * F_cross`.
  have hprod_c_outer :
      (∏ pq ∈ Kc.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2)) *
      (∏ x ∈ K, ∏ b ∈ Kc,
        ((|t x - t b| : ℝ) : ℂ) ^ (p_eps.2.2 x b) * ((|t b - t x| : ℝ) : ℂ) ^ (p_eps.2.2 b x)) =
      (∏ pq ∈ (Finset.univ : Finset (QuotientPoset P K hKord)).offDiag,
        ((|t_out pq.1 - t_out pq.2| : ℝ) : ℂ) ^ (p_out.2.2 pq.1 pq.2)) *
      (∏ v : {x : P // x ∉ K}, ∏ x ∈ K,
        ((1 + r * g x / (y - t_out ⟨some v⟩) : ℝ) : ℂ) ^ (p₀.2.2 x v.1 + p₀.2.2 v.1 x)) := by
    have hQ_off :
        ∏ pq ∈ (Finset.univ : Finset (QuotientPoset P K hKord)).offDiag,
          ((|t_out pq.1 - t_out pq.2| : ℝ) : ℂ) ^ (p_out.2.2 pq.1 pq.2) =
        (∏ pq ∈ (Finset.univ : Finset {x : P // x ∉ K}).offDiag,
          ((|t_out ⟨some pq.1⟩ - t_out ⟨some pq.2⟩| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1)) *
        (∏ v : {x : P // x ∉ K},
          ((|y - t_out ⟨some v⟩| : ℝ) : ℂ) ^ (∑ x ∈ K, (p₀.2.2 x v.1 + p₀.2.2 v.1 x))) := by
      rw [huniv_Q,
        prod_offDiag_insert_cvx _ _ hnone_not
          (f := fun a b ↦ ((|t_out a - t_out b| : ℝ) : ℂ) ^ (p_out.2.2 a b)),
        prod_offDiag_map_cvx _ embOutQ
          (f := fun a b ↦ ((|t_out a - t_out b| : ℝ) : ℂ) ^ (p_out.2.2 a b)),
        Finset.prod_map]
      congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hne_vy : |y - t_out ⟨some v⟩| ≠ 0 :=
        abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm (hv_ne v)))
      have hemb : embOutQ v = ⟨some v⟩ := rfl
      rw [hemb]
      simp only [p_out, cvxOuterParam]
      have hy_eq : t_out ⟨none⟩ = y := rfl
      rw [hy_eq, abs_sub_comm (t_out ⟨some v⟩) y,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hne_vy),
        ← Finset.sum_add_distrib]
    rw [hQ_off]
    -- `Kc.offDiag` matches the first factor directly.
    have hKc_eq :
        ∏ pq ∈ Kc.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2) =
        ∏ pq ∈ (Finset.univ : Finset {x : P // x ∉ K}).offDiag,
          ((|t_out ⟨some pq.1⟩ - t_out ⟨some pq.2⟩| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1) := by
      rw [show Kc = (Finset.univ : Finset {x : P // x ∉ K}).map embOutP from rfl,
        prod_offDiag_map_cvx _ embOutP
          (f := fun a b ↦ ((|t a - t b| : ℝ) : ℂ) ^ (p_eps.2.2 a b))]
      refine Finset.prod_congr rfl fun pq _ ↦ ?_
      have h1 : p_eps.2.2 pq.1.1 pq.2.1 = p₀.2.2 pq.1.1 pq.2.1 := by
        simp [p_eps, cvxTransverseDir, pq.1.2]
      simpa [embOutP, htv pq.1, htv pq.2, h1]
    -- Cross factor `K × Kc`:
    have hcross_eq :
        ∏ x ∈ K, ∏ b ∈ Kc,
          ((|t x - t b| : ℝ) : ℂ) ^ (p_eps.2.2 x b) * ((|t b - t x| : ℝ) : ℂ) ^ (p_eps.2.2 b x) =
        (∏ v : {x : P // x ∉ K},
          ((|y - t_out ⟨some v⟩| : ℝ) : ℂ) ^ (∑ x ∈ K, (p₀.2.2 x v.1 + p₀.2.2 v.1 x))) *
        (∏ v : {x : P // x ∉ K}, ∏ x ∈ K,
          ((1 + r * g x / (y - t_out ⟨some v⟩) : ℝ) : ℂ) ^ (p₀.2.2 x v.1 + p₀.2.2 v.1 x)) := by
      simp only [Kc, Finset.prod_map, embOutP, Function.Embedding.coeFn_mk]
      rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hvy_pos : 0 < |y - t_out ⟨some v⟩| :=
        abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hv_ne v)))
      rw [cpow_sum_cvx _ (Complex.ofReal_ne_zero.mpr hvy_pos.ne'),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hxK ↦ ?_
      have hc1 : p_eps.2.2 x v.1 = p₀.2.2 x v.1 := by simp [p_eps, cvxTransverseDir, v.2]
      have hc2 : p_eps.2.2 v.1 x = p₀.2.2 v.1 x := by simp [p_eps, cvxTransverseDir, v.2]
      rw [hc1, hc2, htv v, ht_K x hxK]
      have hfac_pos : 0 < 1 + r * g x / (y - t_out ⟨some v⟩) := by
        have hrg_abs : |r * g x / (y - t_out ⟨some v⟩)| < 1 / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hr_pos, abs_of_nonneg (hg_bounds x hxK).1,
            div_lt_iff₀ hvy_pos]
          have h1 : r * g x ≤ r := by nlinarith [(hg_bounds x hxK).2]
          have h2 := hr_half_v v
          rw [abs_sub_comm] at h2
          linarith
        linarith [(abs_lt.mp hrg_abs).1]
      have habs_eq : |y + r * g x - t_out ⟨some v⟩| =
          |y - t_out ⟨some v⟩| * (1 + r * g x / (y - t_out ⟨some v⟩)) := by
        have hne : y - t_out ⟨some v⟩ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hv_ne v))
        have hrew : y + r * g x - t_out ⟨some v⟩ =
            (y - t_out ⟨some v⟩) * (1 + r * g x / (y - t_out ⟨some v⟩)) := by
          field_simp [hne]; ring
        rw [hrew, abs_mul, abs_of_pos hfac_pos]
      have hpos_tx : 0 < |y + r * g x - t_out ⟨some v⟩| := by
        rw [habs_eq]; exact mul_pos hvy_pos hfac_pos
      rw [abs_sub_comm (t_out ⟨some v⟩) (y + r * g x),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos_tx.ne'),
        habs_eq, hcpow_mul _ _ hvy_pos hfac_pos]
    rw [hKc_eq, hcross_eq]; ring
  -- 3b. Inner `K.offDiag` gives `r^{∑_{K.offDiag} c_eps} * kernel_in(s) * F_eps`.
  have hprod_c_inner :
      ((r ^ (K.card - 2) : ℝ) : ℂ) *
      (∏ pq ∈ K.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2)) =
      posetSelbergKernelℂ {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} p_in s *
      ((r : ℂ) ^ ((ε : ℂ) - 1)) *
      cvxEpsFactor K m M ε s := by
    -- Express `K` as `insert m (insert M (K_in.map embIn))`.
    let embIn : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
    let KinP : Finset P := (Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}).map embIn
    have hM_not : M ∉ KinP := by
      intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩; exact x.2.2.2 hx
    have hm_not : m ∉ insert M KinP := by
      intro h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hmM_ne h1
      · rcases Finset.mem_map.mp h2 with ⟨x, _, hx⟩; exact x.2.2.1 hx
    have hK_decomp : K = insert m (insert M KinP) := by
      ext x
      simp only [Finset.mem_insert, KinP, Finset.mem_map, Finset.mem_univ, true_and, embIn,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hxK
        by_cases hxm : x = m
        · exact Or.inl hxm
        · by_cases hxM : x = M
          · exact Or.inr (Or.inl hxM)
          · exact Or.inr (Or.inr ⟨⟨x, hxK, hxm, hxM⟩, rfl⟩)
      · rintro (rfl | rfl | ⟨u, rfl⟩)
        · exact hmK
        · exact hMK
        · exact u.2.1
    -- For every `(p, q) ∈ K.offDiag`, `|t p - t q| = r * |g p - g q|`, and `|g p - g q| > 0`
    -- on `K.offDiag`? Careful: `s` may have `s x = s y` for incomparable `x, y`!
    -- Wait: in `posetSelbergKernelℂ`, `(0 : ℂ) ^ z` behaves identically on both sides if we split
    -- `((r * |g p - g q| : ℝ) : ℂ) ^ z = (r : ℂ) ^ z * (|g p - g q| : ℂ) ^ z` using
    -- `Complex.mul_cpow_ofReal_nonneg hr_pos.le (abs_nonneg _)`, which works EVEN when `|g p - g q| = 0`!
    have hpull_r :
        ∏ pq ∈ K.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2) =
        ((r : ℂ) ^ (∑ pq ∈ K.offDiag, p_eps.2.2 pq.1 pq.2)) *
        ∏ pq ∈ K.offDiag, ((|g pq.1 - g pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2) := by
      rw [cpow_sum_cvx _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun pq hpq ↦ ?_
      rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, _⟩
      rw [ht_K pq.1 h1, ht_K pq.2 h2,
        show (y + r * g pq.1) - (y + r * g pq.2) = r * (g pq.1 - g pq.2) by ring,
        abs_mul, abs_of_pos hr_pos, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hr_pos.le (abs_nonneg _)]
    -- Compute the total exponent of `r`: `(K.card - 2) + ∑_{K.offDiag} p_eps.2.2 = ε - 1`.
    have hoff_pos : 0 < K.offDiag.card := by
      rw [Finset.offDiag_card]
      have hlt : K.card < K.card * K.card := by nlinarith
      omega
    have hoff_ne : (K.offDiag.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hoff_pos.ne'
    have hsum_eps : ∑ pq ∈ K.offDiag, p_eps.2.2 pq.1 pq.2 =
        (∑ pq ∈ K.offDiag, p₀.2.2 pq.1 pq.2) + (ε : ℂ) := by
      simp only [p_eps, Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ pq ∈ K.offDiag, (cvxTransverseDir K).2.2 pq.1 pq.2 = 1 := by
        have : ∑ pq ∈ K.offDiag, (cvxTransverseDir K).2.2 pq.1 pq.2 =
            ∑ _pq ∈ K.offDiag, ((K.offDiag.card : ℂ)⁻¹) :=
          Finset.sum_congr rfl fun pq hpq ↦ by
            rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
            simp [cvxTransverseDir, h1, h2, hne]
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hoff_ne]
      rw [h1, mul_one]
    have hKsum : ∑ pq ∈ K.offDiag, p₀.2.2 pq.1 pq.2 = -((K.card : ℂ) - 1) := by
      have h := h0; simp only [wallFunctional, cvxFunctional] at h; linear_combination h
    have hr_pow_eq :
        ((r ^ (K.card - 2) : ℝ) : ℂ) * ((r : ℂ) ^ (∑ pq ∈ K.offDiag, p_eps.2.2 pq.1 pq.2)) =
        (r : ℂ) ^ ((ε : ℂ) - 1) := by
      rw [Complex.ofReal_pow, ← Complex.cpow_natCast,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        hsum_eps, hKsum, Nat.cast_sub hKcard]
      congr 1; push_cast; ring
    -- Expand `∏_{pq ∈ K.offDiag} |g pq.1 - g pq.2|^{p_eps.2.2 pq.1 pq.2}` via `K = insert m (insert M KinP)`.
    have hK_off_expand :
        ∏ pq ∈ K.offDiag, ((|g pq.1 - g pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2) =
        posetSelbergKernelℂ {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} p_in s *
        cvxEpsFactor K m M ε s := by
      conv_lhs => rw [hK_decomp,
        prod_offDiag_insert_cvx m _ hm_not (f := fun a b ↦ ((|g a - g b| : ℝ) : ℂ) ^ (p_eps.2.2 a b)),
        prod_offDiag_insert_cvx M _ hM_not (f := fun a b ↦ ((|g a - g b| : ℝ) : ℂ) ^ (p_eps.2.2 a b)),
        Finset.prod_insert hM_not]
      -- The `(m, M)` factor has `|g m - g M| = |1 - 0| = 1`.
      have hgm : g m = 1 := by simp [g]
      have hgM : g M = 0 := by simp [g, Ne.symm hmM_ne]
      have hg_in : ∀ u : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}, g u.1 = s u := fun u ↦ by
        simp [g, u.2.1, u.2.2.1, u.2.2.2]
      have hmM_fac :
          ((|g m - g M| : ℝ) : ℂ) ^ (p_eps.2.2 m M) * ((|g M - g m| : ℝ) : ℂ) ^ (p_eps.2.2 M m) = 1 := by
        rw [hgm, hgM]; norm_num
      rw [hmM_fac, one_mul]
      simp only [KinP, prod_offDiag_map_cvx, Finset.prod_map, embIn, Function.Embedding.coeFn_mk,
        hg_in, hgm, hgM]
      unfold posetSelbergKernelℂ
      -- Pair up the `M`-cross terms (`s u` powers), `m`-cross terms (`1 - s u` powers), and `Kin.offDiag`.
      have hM_cross :
          ∏ u : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M},
            ((|0 - s u| : ℝ) : ℂ) ^ (p_eps.2.2 M u.1) * ((|s u - 0| : ℝ) : ℂ) ^ (p_eps.2.2 u.1 M) =
          (∏ u : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}, (s u : ℂ) ^ (p_in.1 u - 1)) *
          (∏ u : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M},
            (s u : ℂ) ^ ((2 * ε / (K.offDiag.card : ℝ) : ℝ) : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        have hsu_pos : 0 < s u := (hs.1 u).1
        have hsu_ne : (s u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsu_pos.ne'
        rw [zero_sub, abs_neg, sub_zero, abs_of_pos hsu_pos,
          ← Complex.cpow_add _ _ hsu_ne, ← Complex.cpow_add _ _ hsu_ne]
        congr 1
        simp only [p_eps, p_in, cvxInnerParam, cvxTransverseDir, Prod.snd_add, Pi.add_apply,
          Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hMK, u.2.1, u.2.2.2, u.2.2.2.symm,
          ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        push_cast; ring
      have hm_cross :
          ∏ u : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M},
            ((|1 - s u| : ℝ) : ℂ) ^ (p_eps.2.2 m u.1) * ((|s u - 1| : ℝ) : ℂ) ^ (p_eps.2.2 u.1 m) =
          (∏ u : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}, ((1 - s u : ℝ) : ℂ) ^ (p_in.2.1 u - 1)) *
          (∏ u : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M},
            ((1 - s u : ℝ) : ℂ) ^ ((2 * ε / (K.offDiag.card : ℝ) : ℝ) : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        have h1su_pos : 0 < 1 - s u := by linarith [(hs.1 u).2]
        have h1su_ne : ((1 - s u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1su_pos.ne'
        rw [abs_sub_comm (s u) 1, abs_of_pos h1su_pos,
          ← Complex.cpow_add _ _ h1su_ne, ← Complex.cpow_add _ _ h1su_ne]
        congr 1
        simp only [p_eps, p_in, cvxInnerParam, cvxTransverseDir, Prod.snd_add, Pi.add_apply,
          Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hmK, u.2.1, u.2.2.1, u.2.2.1.symm,
          ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        push_cast; ring
      have hin_off :
          ∏ pq ∈ (Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}).offDiag,
            ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1.1 pq.2.1) =
          (∏ pq ∈ (Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}).offDiag,
            ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ (p_in.2.2 pq.1 pq.2)) *
          (∏ pq ∈ (Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}).offDiag,
            ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ ((ε / (K.offDiag.card : ℝ) : ℝ) : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun pq hpq ↦ ?_
        have hne_val : pq.1.1 ≠ pq.2.1 := fun h ↦
          (Finset.mem_offDiag.mp hpq).2.2 (Subtype.ext h)
        have hdiff : |s pq.1 - s pq.2| ≠ 0 :=
          abs_ne_zero.mpr (sub_ne_zero.mpr (hs_ne pq.1 pq.2 (Finset.mem_offDiag.mp hpq).2.2))
        have hne_c : ((|s pq.1 - s pq.2| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdiff
        rw [← Complex.cpow_add _ _ hne_c]
        congr 1
        simp only [p_eps, p_in, cvxInnerParam, cvxTransverseDir, Prod.snd_add, Pi.add_apply,
          Prod.smul_snd, Pi.smul_apply, smul_eq_mul, pq.1.2.1, pq.2.2.1, hne_val,
          ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        push_cast; ring
      have hmap_in :
          ∏ pq ∈ ((Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}).map embIn).offDiag,
            ((|g pq.1 - g pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2) =
          ∏ pq ∈ (Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}).offDiag,
            ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1.1 pq.2.1) := by
        rw [prod_offDiag_map_cvx _ embIn
          (f := fun a b ↦ ((|g a - g b| : ℝ) : ℂ) ^ (p_eps.2.2 a b))]
        refine Finset.prod_congr rfl fun pq _ ↦ ?_
        simp only [embIn, Function.Embedding.coeFn_mk, hg_in pq.1, hg_in pq.2]
      rw [hM_cross, hm_cross, hmap_in, hin_off, Finset.prod_mul_distrib]
      simp only [posetSelbergKernelℂ, cvxEpsFactor, Finset.prod_mul_distrib]
      ring
    rw [hpull_r, ← mul_assoc, hr_pow_eq, hK_off_expand]
    ring
  -- Assemble all four factors!
  dsimp only
  simp only [posetSelbergKernelℂ, Finset.prod_mul_distrib]
  rw [hprod_a', hprod_b, hprod_c_split]
  have hrearr :
      ((r ^ (K.card - 2) : ℝ) : ℂ) *
      ((∏ q : QuotientPoset P K hKord, (t_out q : ℂ) ^ (p_out.1 q - 1)) *
       (∏ x ∈ K, ((1 + r * g x / y : ℝ) : ℂ) ^ (p₀.1 x - 1)) *
       ((∏ q : QuotientPoset P K hKord, ((1 - t_out q : ℝ) : ℂ) ^ (p_out.2.1 q - 1)) *
        (∏ x ∈ K, ((1 - r * g x / (1 - y) : ℝ) : ℂ) ^ (p₀.2.1 x - 1))) *
       ((∏ pq ∈ K.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2)) *
        (∏ pq ∈ Kc.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2)) *
        (∏ x ∈ K, ∏ b ∈ Kc,
          ((|t x - t b| : ℝ) : ℂ) ^ (p_eps.2.2 x b) *
          ((|t b - t x| : ℝ) : ℂ) ^ (p_eps.2.2 b x)))) =
      ((∏ q : QuotientPoset P K hKord, (t_out q : ℂ) ^ (p_out.1 q - 1)) *
       (∏ q : QuotientPoset P K hKord, ((1 - t_out q : ℝ) : ℂ) ^ (p_out.2.1 q - 1)) *
       ((∏ pq ∈ Kc.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2)) *
        (∏ x ∈ K, ∏ b ∈ Kc,
          ((|t x - t b| : ℝ) : ℂ) ^ (p_eps.2.2 x b) *
          ((|t b - t x| : ℝ) : ℂ) ^ (p_eps.2.2 b x)))) *
      (((r ^ (K.card - 2) : ℝ) : ℂ) *
       (∏ pq ∈ K.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p_eps.2.2 pq.1 pq.2))) *
      ((∏ x ∈ K, ((1 + r * g x / y : ℝ) : ℂ) ^ (p₀.1 x - 1)) *
       (∏ x ∈ K, ((1 - r * g x / (1 - y) : ℝ) : ℂ) ^ (p₀.2.1 x - 1))) := by ring
  rw [hrearr, hprod_c_outer, hprod_c_inner]
  unfold posetSelbergKernelℂ cvxRRemFactor
  simp only [Finset.prod_mul_distrib]
  dsimp only [y, g, p_out]
  ring

/-- Uniform bound on `cvxRRemFactor` over `r ∈ [0, cvxDeltaOut hK t_out]` (independent of `t_out, s, r`). -/
noncomputable def cvxRemBound {P : Type*} [Fintype P] [DecidableEq P]
    (K : Finset P) (p₀ : ParamSpace P) : ℝ :=
  (∏ x ∈ K, (2 : ℝ) ^ |(p₀.1 x - 1).re|) *
  (∏ x ∈ K, (2 : ℝ) ^ |(p₀.2.1 x - 1).re|) *
  (∏ v : {x : P // x ∉ K}, ∏ x ∈ K, (2 : ℝ) ^ |(p₀.2.2 x v.1 + p₀.2.2 v.1 x).re|)

lemma cvxRemBound_pos {P : Type*} [Fintype P] [DecidableEq P]
    (K : Finset P) (p₀ : ParamSpace P) : 0 < cvxRemBound K p₀ := by
  unfold cvxRemBound
  refine mul_pos (mul_pos ?_ ?_) ?_
  · exact Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by norm_num) _
  · exact Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by norm_num) _
  · exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by norm_num) _

lemma norm_ofReal_cpow_le_two_rpow {x : ℝ} (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x ≤ 2) (z : ℂ) :
    ‖(x : ℂ) ^ z‖ ≤ (2 : ℝ) ^ |z.re| := by
  have hx0 : 0 < x := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  by_cases hz : 0 ≤ z.re
  · rw [abs_of_nonneg hz]
    exact Real.rpow_le_rpow hx0.le hx2 hz
  · push_neg at hz
    rw [abs_of_neg hz]
    calc x ^ z.re = (x⁻¹) ^ (-z.re) := by
          rw [Real.inv_rpow hx0.le, Real.rpow_neg hx0.le, inv_inv]
      _ ≤ (2 : ℝ) ^ (-z.re) := by
          refine Real.rpow_le_rpow (inv_nonneg.mpr hx0.le) ?_ (neg_nonneg.mpr hz.le)
          rw [inv_le_comm₀ hx0 (by norm_num : (0 : ℝ) < 2)]
          linarith

lemma norm_cvxRRemFactor_le {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (p₀ : ParamSpace P)
    {t_out : QuotientPoset P K hK → ℝ}
    (ht_out : t_out ∈ MultipleZeta.orderPolytope (QuotientPoset P K hK))
    (hv_ne : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩)
    {s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ}
    (hs : s ∈ MultipleZeta.orderPolytope {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M})
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ cvxDeltaOut hK t_out) :
    ‖cvxRRemFactor K hK m M p₀ t_out s r‖ ≤ cvxRemBound K p₀ := by
  unfold cvxRRemFactor cvxRemBound
  set y := t_out ⟨none⟩
  have hy0 : 0 < y := (ht_out.1 ⟨none⟩).1
  have h1y0 : 0 < 1 - y := by linarith [(ht_out.1 ⟨none⟩).2]
  let g : P → ℝ := fun x ↦
    if hx : x = m then 1
    else if hxM : x = M then 0
    else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩
    else 0
  have hg_bounds : ∀ x ∈ K, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x hxK; dsimp only [g]; split_ifs with h1 h2
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨(hs.1 ⟨x, hxK, h1, h2⟩).1.le, (hs.1 ⟨x, hxK, h1, h2⟩).2.le⟩
  rw [norm_mul, norm_mul, norm_prod, norm_prod, norm_prod]
  refine mul_le_mul (mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by norm_num) _)) ?_
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by norm_num) _)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by norm_num) _))
  · refine finset_prod_le_prod_real _ _ _ (fun _ _ ↦ norm_nonneg _) fun x hxK ↦ ?_
    have hrg_nonneg : 0 ≤ r * g x / y := by have := (hg_bounds x hxK).1; positivity
    have hrg_le : r * g x / y ≤ 1 / 2 := by
      rw [div_le_iff₀ hy0]
      calc r * g x ≤ r * 1 := mul_le_mul_of_nonneg_left (hg_bounds x hxK).2 hr0
        _ = r := mul_one r
        _ ≤ cvxDeltaOut hK t_out := hr1
        _ ≤ (1 / 2 : ℝ) * y := cvxDeltaOut_le_half_y hK t_out
    exact norm_ofReal_cpow_le_two_rpow (by linarith) (by linarith) _
  · refine finset_prod_le_prod_real _ _ _ (fun _ _ ↦ norm_nonneg _) fun x hxK ↦ ?_
    have hrg_nonneg : 0 ≤ r * g x / (1 - y) := by have := (hg_bounds x hxK).1; positivity
    have hrg_le : r * g x / (1 - y) ≤ 1 / 2 := by
      rw [div_le_iff₀ h1y0]
      calc r * g x ≤ r * 1 := mul_le_mul_of_nonneg_left (hg_bounds x hxK).2 hr0
        _ = r := mul_one r
        _ ≤ cvxDeltaOut hK t_out := hr1
        _ ≤ (1 / 2 : ℝ) * (1 - y) := cvxDeltaOut_le_half_one_sub_y hK t_out
    exact norm_ofReal_cpow_le_two_rpow (by linarith) (by linarith) _
  · refine finset_prod_le_prod_real _ _ _ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
    rw [norm_prod]
    refine finset_prod_le_prod_real _ _ _ (fun _ _ ↦ norm_nonneg _) fun x hxK ↦ ?_
    have hvy_pos : 0 < |y - t_out ⟨some v⟩| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hv_ne v)))
    have hrg_abs : |r * g x / (y - t_out ⟨some v⟩)| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (hg_bounds x hxK).1, div_le_iff₀ hvy_pos]
      calc r * g x ≤ r * 1 := mul_le_mul_of_nonneg_left (hg_bounds x hxK).2 hr0
        _ = r := mul_one r
        _ ≤ cvxDeltaOut hK t_out := hr1
        _ ≤ (1 / 2 : ℝ) * |t_out ⟨some v⟩ - y| := cvxDeltaOut_le_half_abs hK t_out v
        _ = (1 / 2 : ℝ) * |y - t_out ⟨some v⟩| := by rw [abs_sub_comm]
    rcases abs_le.mp hrg_abs with ⟨h1, h2⟩
    exact norm_ofReal_cpow_le_two_rpow (by linarith) (by linarith) _

lemma cvxRRemFactor_zero {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) (m M : P)
    (p₀ : ParamSpace P)
    (t_out : QuotientPoset P K hK → ℝ)
    (s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) :
    cvxRRemFactor K hK m M p₀ t_out s 0 = 1 := by
  simp [cvxRRemFactor]

lemma continuousOn_cvxRRemFactor_prod {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) (m M : P)
    (p₀ : ParamSpace P)
    {t_out : QuotientPoset P K hK → ℝ}
    (ht_out : t_out ∈ MultipleZeta.orderPolytope (QuotientPoset P K hK))
    (hv_ne : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩) :
    ContinuousOn
      (fun p : ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) × ℝ ↦
        cvxRRemFactor K hK m M p₀ t_out p.1 p.2)
      (MultipleZeta.orderPolytope {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} ×ˢ
        Set.Icc (0 : ℝ) (cvxDeltaOut hK t_out)) := by
  intro ⟨s, r⟩ ⟨hs, hr⟩
  set y := t_out ⟨none⟩
  have hy0 : 0 < y := (ht_out.1 ⟨none⟩).1
  have h1y0 : 0 < 1 - y := by linarith [(ht_out.1 ⟨none⟩).2]
  have hcont_g : ∀ x : P, ContinuousAt
      (fun p : ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) × ℝ ↦
        if hx : x = m then (1 : ℝ)
        else if hxM : x = M then 0
        else if hxK : x ∈ K then p.1 ⟨x, hxK, hx, hxM⟩
        else 0) (s, r) := by
    intro x
    split_ifs
    · exact continuousAt_const
    · exact continuousAt_const
    · exact (continuous_apply _).continuousAt.comp continuousAt_fst
    · exact continuousAt_const
  have hg_bounds : ∀ x ∈ K,
      0 ≤ (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩ else 0) ∧
      (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩ else 0) ≤ 1 := by
    intro x hxK; split_ifs with h1 h2
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨(hs.1 ⟨x, hxK, h1, h2⟩).1.le, (hs.1 ⟨x, hxK, h1, h2⟩).2.le⟩
  unfold cvxRRemFactor
  refine ContinuousAt.continuousWithinAt ?_
  refine ((continuousAt_finset_prod_cvx K fun x hxK ↦ ?_).mul
    (continuousAt_finset_prod_cvx K fun x hxK ↦ ?_)).mul
    (continuousAt_finset_prod_cvx Finset.univ fun v _ ↦
      continuousAt_finset_prod_cvx K fun x hxK ↦ ?_)
  · have hpos : 0 < 1 + r * (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩ else 0) / y := by
      have := (hg_bounds x hxK).1; have := hr.1; positivity
    have h1 : ContinuousAt (fun p : ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) × ℝ ↦
        1 + p.2 * (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then p.1 ⟨x, hxK, hx, hxM⟩ else 0) / y) (s, r) :=
      continuousAt_const.add ((continuousAt_snd.mul (hcont_g x)).div_const y)
    exact ContinuousAt.comp (g := fun z : ℝ ↦ (z : ℂ) ^ (p₀.1 x - 1))
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hpos.ne')) h1
  · have hpos : 0 < 1 - r * (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩ else 0) / (1 - y) := by
      have hle : r * (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩ else 0) ≤ (1 / 2 : ℝ) * (1 - y) := by
        calc _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hg_bounds x hxK).2 hr.1
          _ = r := mul_one r
          _ ≤ cvxDeltaOut hK t_out := hr.2
          _ ≤ (1 / 2 : ℝ) * (1 - y) := cvxDeltaOut_le_half_one_sub_y hK t_out
      rw [sub_pos, div_lt_one h1y0]; linarith
    have h1 : ContinuousAt (fun p : ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) × ℝ ↦
        1 - p.2 * (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then p.1 ⟨x, hxK, hx, hxM⟩ else 0) / (1 - y)) (s, r) :=
      continuousAt_const.sub ((continuousAt_snd.mul (hcont_g x)).div_const (1 - y))
    exact ContinuousAt.comp (g := fun z : ℝ ↦ (z : ℂ) ^ (p₀.2.1 x - 1))
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hpos.ne')) h1
  · have hvy_pos : 0 < |y - t_out ⟨some v⟩| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hv_ne v)))
    have hpos : 0 < 1 + r * (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩ else 0) / (y - t_out ⟨some v⟩) := by
      have habs : |r * (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then s ⟨x, hxK, hx, hxM⟩ else 0) / (y - t_out ⟨some v⟩)| ≤ 1 / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (hg_bounds x hxK).1, div_le_iff₀ hvy_pos]
        calc _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hg_bounds x hxK).2 hr.1
          _ = r := mul_one r
          _ ≤ cvxDeltaOut hK t_out := hr.2
          _ ≤ (1 / 2 : ℝ) * |t_out ⟨some v⟩ - y| := cvxDeltaOut_le_half_abs hK t_out v
          _ = (1 / 2 : ℝ) * |y - t_out ⟨some v⟩| := by rw [abs_sub_comm]
      linarith [(abs_le.mp habs).1]
    have h1 : ContinuousAt (fun p : ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) × ℝ ↦
        1 + p.2 * (if hx : x = m then (1 : ℝ) else if hxM : x = M then 0 else if hxK : x ∈ K then p.1 ⟨x, hxK, hx, hxM⟩ else 0) / (y - t_out ⟨some v⟩)) (s, r) :=
      continuousAt_const.add ((continuousAt_snd.mul (hcont_g x)).div_const (y - t_out ⟨some v⟩))
    exact ContinuousAt.comp (g := fun z : ℝ ↦ (z : ℂ) ^ (p₀.2.2 x v.1 + p₀.2.2 v.1 x))
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hpos.ne')) h1

lemma continuousOn_cvxRRemFactor_r {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) (m M : P)
    (p₀ : ParamSpace P)
    {t_out : QuotientPoset P K hK → ℝ}
    (ht_out : t_out ∈ MultipleZeta.orderPolytope (QuotientPoset P K hK))
    (hv_ne : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩)
    {s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ}
    (hs : s ∈ MultipleZeta.orderPolytope {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}) :
    ContinuousOn (fun r : ℝ ↦ cvxRRemFactor K hK m M p₀ t_out s r)
      (Set.Icc (0 : ℝ) (cvxDeltaOut hK t_out)) := by
  intro r hr
  exact ((continuousOn_cvxRRemFactor_prod K hK m M p₀ ht_out hv_ne) (s, r) ⟨hs, hr⟩).comp
    (g := fun p : ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) × ℝ ↦
      cvxRRemFactor K hK m M p₀ t_out p.1 p.2)
    (f := fun r : ℝ ↦ (s, r))
    ((continuous_const.prodMk continuous_id).continuousWithinAt)
    (fun r' hr' ↦ ⟨hs, hr'⟩)

lemma norm_cvxEpsFactor_le_one {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (m M : P) {ε : ℝ} (hε : 0 < ε)
    {s : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ}
    (hs : s ∈ MultipleZeta.orderPolytope {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}) :
    ‖cvxEpsFactor K m M ε s‖ ≤ 1 := by
  unfold cvxEpsFactor
  rw [norm_mul, norm_prod, norm_prod]
  have h1 : ∏ x : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M},
      ‖((s x : ℂ) ^ ((2 * ε / (K.offDiag.card : ℝ) : ℝ) : ℂ)) *
        (((1 - s x : ℝ) : ℂ) ^ ((2 * ε / (K.offDiag.card : ℝ) : ℝ) : ℂ))‖ ≤ 1 := by
    refine finset_prod_le_one_real _ _ (fun _ _ ↦ norm_nonneg _) fun x _ ↦ ?_
    have hx0 : 0 < s x := (hs.1 x).1
    have hx1 : s x < 1 := (hs.1 x).2
    have h1x0 : 0 < 1 - s x := by linarith
    have hexp : 0 ≤ 2 * ε / (K.offDiag.card : ℝ) := by positivity
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.norm_cpow_eq_rpow_re_of_pos h1x0, Complex.ofReal_re]
    exact mul_le_one₀ (Real.rpow_le_one hx0.le hx1.le hexp)
      (Real.rpow_nonneg h1x0.le _) (Real.rpow_le_one h1x0.le (by linarith) hexp)
  have h2 : ∏ pq ∈ (Finset.univ : Finset {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}).offDiag,
      ‖((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ ((ε / (K.offDiag.card : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    refine finset_prod_le_one_real _ _ (fun _ _ ↦ norm_nonneg _) fun pq _ ↦ ?_
    have hexp : 0 ≤ ε / (K.offDiag.card : ℝ) := by positivity
    by_cases h0 : |s pq.1 - s pq.2| = 0
    · rw [h0, Complex.ofReal_zero]
      by_cases he : ((ε / (K.offDiag.card : ℝ) : ℝ) : ℂ) = 0
      · rw [he, Complex.cpow_zero, norm_one]
      · rw [Complex.zero_cpow he, norm_zero]; norm_num
    · have hpos : 0 < |s pq.1 - s pq.2| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hle1 : |s pq.1 - s pq.2| ≤ 1 := by
        rw [abs_le]
        have h1 := hs.1 pq.1; have h2 := hs.1 pq.2
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
      exact Real.rpow_le_one hpos.le hle1 hexp
  exact mul_le_one₀ h1 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) h2

private def cvxSplitOutEquiv {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) {M : P} (hMK : M ∈ K) :
    {x : P // x ∉ K ∨ x = M} ≃ QuotientPoset P K hK where
  toFun := fun x ↦ if hx : x.1 ∈ K then ⟨none⟩ else ⟨some ⟨x.1, hx⟩⟩
  invFun := fun q ↦ match q.val with
    | none => ⟨M, Or.inr rfl⟩
    | some v => ⟨v.1, Or.inl v.2⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    by_cases hxK : x ∈ K
    · have hxM : x = M := hx.resolve_left (not_not.mpr hxK)
      subst hxM; simp [hxK]
    · simp [hxK]
  right_inv := fun ⟨q⟩ ↦ by
    cases q with
    | none => simp [hMK]
    | some v => simp [v.2]

private def cvxSplitRestEquiv {P : Type*} [DecidableEq P] (K : Finset P) (M : P) :
    {x : P // ¬(x ∉ K ∨ x = M)} ≃ {x : P // x ∈ K ∧ x ≠ M} :=
  Equiv.subtypeEquivRight fun x ↦ by simp [not_or]

private def cvxSplitMEquiv {P : Type*} [DecidableEq P] (K : Finset P) {m M : P}
    (hmK : m ∈ K) (hmM : m ≠ M) :
    {x : {y : P // y ∈ K ∧ y ≠ M} // x.1 = m} ≃ Unit where
  toFun := fun _ ↦ ()
  invFun := fun _ ↦ ⟨⟨m, hmK, hmM⟩, rfl⟩
  left_inv := fun ⟨⟨x, _, _⟩, hx⟩ ↦ by subst hx; rfl
  right_inv := fun ⟨⟩ ↦ rfl

private def cvxSplitInEquiv {P : Type*} [DecidableEq P] (K : Finset P) (m M : P) :
    {x : {y : P // y ∈ K ∧ y ≠ M} // ¬(x.1 = m)} ≃ {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} where
  toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.2, x.1.2.2⟩
  invFun := fun x ↦ ⟨⟨x.1, x.2.1, x.2.2.2⟩, x.2.2.1⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ rfl

/-- Volume-preserving coordinate splitting equivalence for `(m, M) ∈ cvxMinMaxFinset K`:
`(P → ℝ) ≃ᵐ (QuotientPoset P K hK → ℝ) × (ℝ × ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ))`
defined by `t ↦ (q ↦ match q with | none => t M | some v => t v.1, (t m, x ↦ t x.1))`. -/
noncomputable def cvxSplitEquiv {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (hmK : m ∈ K) (hMK : M ∈ K) (hmM : m ≠ M) :
    (P → ℝ) ≃ᵐ (QuotientPoset P K hK → ℝ) × (ℝ × ({x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P ↦ ℝ) (fun x : P ↦ x ∉ K ∨ x = M)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (cvxSplitOutEquiv K hK hMK))
      (((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (cvxSplitRestEquiv K M)).trans
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {x : P // x ∈ K ∧ x ≠ M} ↦ ℝ)
          (fun x ↦ x.1 = m))).trans
        (MeasurableEquiv.prodCongr
          ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (cvxSplitMEquiv K hmK hmM)).trans
            (MeasurableEquiv.funUnique Unit ℝ))
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (cvxSplitInEquiv K m M)))))

lemma volume_preserving_cvxSplitEquiv {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (hmK : m ∈ K) (hMK : M ∈ K) (hmM : m ≠ M) :
    MeasurePreserving (cvxSplitEquiv K hK hmK hMK hmM) volume volume := by
  unfold cvxSplitEquiv
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : P ↦ ℝ) (fun x : P ↦ x ∉ K ∨ x = M)
  have h2 := MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ))
    (cvxSplitOutEquiv K hK hMK)
  have h3 := MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ))
    (cvxSplitRestEquiv K M)
  have h4 := volume_preserving_piEquivPiSubtypeProd (fun _ : {x : P // x ∈ K ∧ x ≠ M} ↦ ℝ)
    (fun x ↦ x.1 = m)
  have h5 := (volume_preserving_funUnique Unit ℝ).comp
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ))
      (cvxSplitMEquiv K hmK hmM))
  have h6 := MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ))
    (cvxSplitInEquiv K m M)
  exact ((h2.prod ((h5.prod h6).comp (h4.comp h3))).comp h1)

lemma cvxSplitEquiv_apply {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (hmK : m ∈ K) (hMK : M ∈ K) (hmM : m ≠ M) (t : P → ℝ) :
    cvxSplitEquiv K hK hmK hMK hmM t =
      ((fun q ↦ match q.val with | none => t M | some v => t v.1),
       (t m, fun x ↦ t x.1)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext q
    have hq : q = cvxSplitOutEquiv K hK hMK ((cvxSplitOutEquiv K hK hMK).symm q) :=
      ((cvxSplitOutEquiv K hK hMK).apply_symm_apply q).symm
    conv_lhs => rw [hq]
    simp only [cvxSplitEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
      MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply,
      MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_apply]
    rcases q with ⟨_ | v⟩ <;> rfl
  · change t m = t m; rfl
  · ext x; change t x.1 = t x.1; rfl

lemma cvxSplitEquiv_symm_apply {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : Set.OrdConnected (K : Set P)) {m M : P}
    (hmK : m ∈ K) (hMK : M ∈ K) (hmM : m ≠ M)
    (t_out : QuotientPoset P K hK → ℝ) (y_m : ℝ)
    (y_in : {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M} → ℝ) (x : P) :
    (cvxSplitEquiv K hK hmK hMK hmM).symm (t_out, y_m, y_in) x =
      if hxK : x ∈ K then
        if hxm : x = m then y_m
        else if hxM : x = M then t_out ⟨none⟩
        else y_in ⟨x, hxK, hxm, hxM⟩
      else t_out ⟨some ⟨x, hxK⟩⟩ := by
  let t : P → ℝ := fun x ↦
    if hxK : x ∈ K then
      if hxm : x = m then y_m
      else if hxM : x = M then t_out ⟨none⟩
      else y_in ⟨x, hxK, hxm, hxM⟩
    else t_out ⟨some ⟨x, hxK⟩⟩
  have h : cvxSplitEquiv K hK hmK hMK hmM t = (t_out, y_m, y_in) := by
    rw [cvxSplitEquiv_apply]
    ext q
    · rcases q with ⟨_ | v⟩
      · simp [t, hMK, Ne.symm hmM]
      · simp [t, v.2]
    · simp [t, hmK]
    · simp [t, q.2.1, q.2.2.1, q.2.2.2]
  exact congrFun ((cvxSplitEquiv K hK hmK hMK hmM).symm_apply_eq.mpr h.symm) x

set_option maxHeartbeats 800000 in
/-- Sector limit for a single `(m, M) ∈ cvxMinMaxFinset K`:
`ε * ∫_{cvxSectorSet K m M} kernel(p₀ + ε v_K) → I_{P/K}(p_out) * I_{K \ {m, M}}(p_in)`. -/
lemma cvxSector_integral_tendsto {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hK : K ∈ cvxWalls P) (hKne : K.Nonempty)
    {m M : P} (hmM : (m, M) ∈ cvxMinMaxFinset K)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re) :
    Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) * ∫ t in cvxSectorSet K hKne m M,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (posetSelbergIntegralℂ (QuotientPoset P K (Finset.mem_filter.mp hK).2.2)
            (cvxOuterParam K (Finset.mem_filter.mp hK).2.2 p₀) *
          posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}
            (cvxInnerParam K m M p₀))) := by
  have hKord : Set.OrdConnected (K : Set P) := (Finset.mem_filter.mp hK).2.2
  have hKcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
  have hmM_orig : (m, M) ∈ cvxMinMaxFinset K := hmM
  simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product] at hmM
  rcases hmM with ⟨⟨hmK, hMK⟩, hmM_ne, _, _⟩
  let Pout := QuotientPoset P K hKord
  let Pin := {x : P // x ∈ K ∧ x ≠ m ∧ x ≠ M}
  have hcard_Pin : Fintype.card Pin = K.card - 2 := by
    have h1 : (Finset.univ : Finset Pin).card = ((K.erase m).erase M).card := by
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x _; exact Finset.mem_erase.mpr ⟨x.2.2.2, Finset.mem_erase.mpr ⟨x.2.2.1, x.2.1⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxM, hx1⟩
        rcases Finset.mem_erase.mp hx1 with ⟨hxm, hxK⟩
        exact ⟨⟨x, hxK, hxm, hxM⟩, Finset.mem_univ _, rfl⟩
    rw [Fintype.card, h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmM_ne.symm, hMK⟩),
      Finset.card_erase_of_mem hmK]
    omega
  have hint_out : IntegrableOn (posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀))
      (MultipleZeta.orderPolytope Pout) volume :=
    (integrableOn_orderPolytope_selbergℂ_iff _).mpr (cvxOuterParam_mem_tube K hK h0 hpos)
  have hint_in : IntegrableOn (posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀))
      (MultipleZeta.orderPolytope Pin) volume :=
    (integrableOn_orderPolytope_selbergℂ_iff _).mpr (cvxInnerParam_mem_tube K hK hmM_orig hpos)
  -- Null sets of equal coordinates in `Pout` and `Pin`.
  have hae_out_ne : ∀ᵐ t_out ∂(volume.restrict (MultipleZeta.orderPolytope Pout)),
      ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩ := by
    have hnull : volume (⋃ v : {x : P // x ∉ K},
        {t_out : Pout → ℝ | t_out ⟨some v⟩ = t_out ⟨none⟩}) = 0 :=
      measure_iUnion_null fun v ↦ MultipleZeta.measure_diag_eq_zero
        (by intro h; exact Option.some_ne_none v (congrArg QuotientPoset.val h))
    exact ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull) |>.mono fun t_out ht v hEq ↦
      ht (Set.mem_iUnion.mpr ⟨v, hEq⟩)
  have hae_in_ne : ∀ᵐ s ∂(volume.restrict (MultipleZeta.orderPolytope Pin)),
      ∀ x y : Pin, x ≠ y → s x ≠ s y := by
    have hnull : volume (⋃ pq ∈ (Finset.univ : Finset Pin).offDiag,
        {s : Pin → ℝ | s pq.1 = s pq.2}) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun pq hpq ↦
        MultipleZeta.measure_diag_eq_zero (Finset.mem_offDiag.mp hpq).2.2
    exact ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull) |>.mono fun s hs x y hxy hEq ↦
      hs (Set.mem_biUnion (x := (x, y))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩) hEq)
  let g : ℝ → (Pout → ℝ) → (Pin → ℝ) → ℂ := fun ε t_out s ↦
    cvxEpsFactor K m M ε s *
      ((ε : ℂ) * ∫ r in Ioo (0 : ℝ) (cvxDeltaOut hKord t_out),
        ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * cvxRRemFactor K hKord m M p₀ t_out s r)
  let B := cvxRemBound K p₀
  have hB_pos : 0 < B := cvxRemBound_pos K p₀
  -- Step 1: Rewrite `(ε : ℂ) * ∫_{cvxSectorSet} kernel(p₀ + ε v_K)` as iterated integral with `g`.
  have hinner_eq : ∀ {ε : ℝ} (hε : 0 < ε) {t_out : Pout → ℝ}
      (ht_out : t_out ∈ MultipleZeta.orderPolytope Pout)
      (hv_ne : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩),
      let e := cvxSplitEquiv K hKord hmK hMK hmM_ne
      let E : Set ((Pout → ℝ) × (ℝ × (Pin → ℝ))) := e.symm ⁻¹' cvxSectorSet K hKne m M
      Integrable (fun p : ℝ × (Pin → ℝ) ↦
        E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q))
          (t_out, p)) →
      (ε : ℂ) * ∫ p : ℝ × (Pin → ℝ),
        E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q))
          (t_out, p) =
      posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out *
        ∫ s in MultipleZeta.orderPolytope Pin,
          posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s * g ε t_out s := by
    intro ε hε t_out ht_out hv_ne e E hint_slice
    set y := t_out ⟨none⟩
    have hslice_prod : Integrable (fun p : ℝ × (Pin → ℝ) ↦
        E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q))
          (t_out, p)) (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hslice_prod]
    -- Translate `y_m = y + r` in the outer real integral.
    rw [← integral_add_left_eq_self _ y]
    -- For each `r`, translate `y_in = (fun _ ↦ y) + r • s`!
    have hr_slice : ∀ r : ℝ,
        ∫ y_in : Pin → ℝ,
          E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q))
            (t_out, y + r, y_in) =
        (Ioo (0 : ℝ) (cvxDeltaOut hKord t_out)).indicator
          (fun r ↦ posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out *
            (((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) *
            ∫ s in MultipleZeta.orderPolytope Pin,
              posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s *
              cvxEpsFactor K m M ε s * cvxRRemFactor K hKord m M p₀ t_out s r) r := by
      intro r
      by_cases hr : r ∈ Ioo (0 : ℝ) (cvxDeltaOut hKord t_out)
      · rw [Set.indicator_of_mem hr]
        -- Shift `y_in ↦ (fun _ ↦ y) + y_in`
        rw [← integral_add_left_eq_self _ (fun _ : Pin ↦ y)]
        -- Match the slice set `{z : Pin → ℝ | (t_out, y + r, y + z) ∈ E}` with `r • orderPolytope Pin`.
        have hset_eq : {z : Pin → ℝ | (t_out, y + r, (fun _ ↦ y) + z) ∈ E} =
            r • MultipleZeta.orderPolytope Pin := by
          ext z
          simp only [Set.mem_setOf_eq, E, Set.mem_preimage, Set.mem_smul_set]
          constructor
          · intro hz
            let s : Pin → ℝ := r⁻¹ • z
            have hz_eq : r • s = z := smul_inv_smul₀ hr.1.ne' z
            have hcomb : e.symm (t_out, y + r, (fun _ ↦ y) + z) =
                cvxCombine K hKord m M t_out r s := by
              funext x
              rw [cvxSplitEquiv_symm_apply]
              simp only [cvxCombine, Pi.add_apply, s, Pi.smul_apply, smul_eq_mul]
              split_ifs <;> try rfl
              rw [mul_inv_cancel_left₀ hr.1.ne']
            rw [hcomb] at hz
            have hs_mem := ((mem_cvxSectorSet_iff_split K hKord hKne hmM_orig t_out r s).mp hz).2.2
            exact ⟨s, hs_mem, hz_eq⟩
          · rintro ⟨s, hs_mem, rfl⟩
            have hcomb : e.symm (t_out, y + r, (fun _ ↦ y) + r • s) =
                cvxCombine K hKord m M t_out r s := by
              funext x
              rw [cvxSplitEquiv_symm_apply]
              simp only [cvxCombine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              split_ifs <;> rfl
            rw [hcomb]
            exact (mem_cvxSectorSet_iff_split K hKord hKne hmM_orig t_out r s).mpr
              ⟨⟨ht_out, hv_ne⟩, hr, hs_mem⟩
        have hind_eq : (fun z : Pin → ℝ ↦
            E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q))
              (t_out, y + r, (fun _ ↦ y) + z)) =
            (r • MultipleZeta.orderPolytope Pin).indicator
              (fun z ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K)
                (e.symm (t_out, y + r, (fun _ ↦ y) + z))) := by
          funext z
          by_cases hz : z ∈ r • MultipleZeta.orderPolytope Pin
          · have hz' : (t_out, y + r, (fun _ ↦ y) + z) ∈ E := by rw [← hset_eq] at hz; exact hz
            rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
          · have hz' : (t_out, y + r, (fun _ ↦ y) + z) ∉ E := by rw [← hset_eq] at hz; exact hz
            rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
        have hmeas_smul : MeasurableSet (r • MultipleZeta.orderPolytope Pin) := by
          have heq : r • MultipleZeta.orderPolytope Pin =
              (fun z : Pin → ℝ ↦ r⁻¹ • z) ⁻¹' MultipleZeta.orderPolytope Pin := by
            ext z; simp only [Set.mem_smul_set, Set.mem_preimage]
            constructor
            · rintro ⟨s, hs, rfl⟩; rwa [inv_smul_smul₀ hr.1.ne']
            · intro hz; exact ⟨r⁻¹ • z, hz, smul_inv_smul₀ hr.1.ne' z⟩
          rw [heq]
          exact (measurableSet_orderPolytope Pin).preimage (measurable_const_smul r⁻¹)
        have hsmul_img : r • MultipleZeta.orderPolytope Pin =
            (fun s : Pin → ℝ ↦ r • s) '' MultipleZeta.orderPolytope Pin := rfl
        rw [hind_eq, integral_indicator hmeas_smul, hsmul_img,
          setIntegral_smul_set_pi hr.1 (measurableSet_orderPolytope Pin), hcard_Pin,
          ← integral_const_mul]
        have hpull : ∀ᵐ s ∂(volume.restrict (MultipleZeta.orderPolytope Pin)),
            ((r ^ (K.card - 2) : ℝ) : ℂ) *
              posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K)
                (e.symm (t_out, y + r, (fun _ ↦ y) + r • s)) =
            (posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out *
              (((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1))) *
            (posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s *
              cvxEpsFactor K m M ε s * cvxRRemFactor K hKord m M p₀ t_out s r) := by
          filter_upwards [ae_restrict_mem (measurableSet_orderPolytope Pin), hae_in_ne] with s hs hs_ne
          have hcomb : e.symm (t_out, y + r, (fun _ ↦ y) + r • s) =
              cvxCombine K hKord m M t_out r s := by
            funext x; rw [cvxSplitEquiv_symm_apply]
            simp only [cvxCombine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            split_ifs <;> rfl
          rw [hcomb, kernel_cvx_blowup K hK hKne hmM_orig h0 ε ht_out hv_ne hr hs hs_ne]
          ring
        rw [MeasureTheory.integral_congr_ae hpull, integral_const_mul]
      · rw [Set.indicator_of_notMem hr]
        have hzero : ∀ y_in : Pin → ℝ, (t_out, y + r, y_in) ∉ E := by
          intro y_in hmem
          have ht_sec : e.symm (t_out, y + r, y_in) ∈ cvxSectorSet K hKne m M := hmem
          have hM_val : e.symm (t_out, y + r, y_in) M = y := by
            rw [cvxSplitEquiv_symm_apply]; simp [hMK, Ne.symm hmM_ne, y]
          have hm_val : e.symm (t_out, y + r, y_in) m = y + r := by
            rw [cvxSplitEquiv_symm_apply]; simp [hmK]
          have hr_pos : 0 < r := by
            have := ht_sec.2.1 m hmK hmM_ne
            rw [hM_val, hm_val] at this; linarith
          have hinf : K.inf' hKne (e.symm (t_out, y + r, y_in)) = y := by
            apply le_antisymm
            · exact (Finset.inf'_le _ hMK).trans_eq hM_val
            · refine Finset.le_inf' hKne _ fun x hxK ↦ ?_
              by_cases hxM : x = M
              · rw [hxM, hM_val]
              · exact hM_val.symm.le.trans (ht_sec.2.1 x hxK hxM).le
          have hdelta : cvxDelta K hKne (e.symm (t_out, y + r, y_in)) = cvxDeltaOut hKord t_out := by
            unfold cvxDelta cvxDeltaOut
            rw [hinf]
            dsimp only
            congr 1
            have hf : (fun v : {x : P // x ∉ K} ↦ |e.symm (t_out, y + r, y_in) v.1 - y|) =
                (fun v : {x : P // x ∉ K} ↦ |t_out ⟨some v⟩ - t_out ⟨none⟩|) := by
              funext v; rw [cvxSplitEquiv_symm_apply]; simp [v.2, y]
            rw [hf]
          have hlt := ht_sec.2.2.2.2
          rw [hm_val, hM_val, add_sub_cancel_left, hdelta] at hlt
          exact hr ⟨hr_pos, hlt⟩
        simp [Set.indicator_of_notMem (hzero _)]
    simp_rw [hr_slice]
    rw [integral_indicator measurableSet_Ioo]
    -- Now swap the `r` and `s` integrals via Fubini on `Ioo 0 (cvxDeltaOut hKord t_out) × orderPolytope Pin`.
    have hδ_pos : 0 < cvxDeltaOut hKord t_out := cvxDeltaOut_pos_of_mem hKord ht_out hv_ne
    have hF_int : Integrable
        (fun p : ℝ × (Pin → ℝ) ↦
          (((p.1 : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) *
          (posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) p.2 *
            cvxEpsFactor K m M ε p.2 * cvxRRemFactor K hKord m M p₀ t_out p.2 p.1))
        ((volume.restrict (Ioo 0 (cvxDeltaOut hKord t_out))).prod
          (volume.restrict (MultipleZeta.orderPolytope Pin))) := by
      have hr_int : IntegrableOn (fun r : ℝ ↦ r ^ (ε - 1)) (Ioo 0 (cvxDeltaOut hKord t_out)) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1)).1.mono_set Set.Ioo_subset_Ioc_self
      have hdom : Integrable
          (fun p : ℝ × (Pin → ℝ) ↦
            (p.1 ^ (ε - 1)) * (‖posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) p.2‖ * B))
          ((volume.restrict (Ioo 0 (cvxDeltaOut hKord t_out))).prod
            (volume.restrict (MultipleZeta.orderPolytope Pin))) :=
        hr_int.mul_prod (hint_in.norm.mul_const B)
      refine hdom.mono' ?_ ?_
      · have hmeas1 : AEStronglyMeasurable
            (fun p : ℝ × (Pin → ℝ) ↦ (((p.1 : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) *
              cvxRRemFactor K hKord m M p₀ t_out p.2 p.1)
            ((volume.restrict (Ioo 0 (cvxDeltaOut hKord t_out))).prod
              (volume.restrict (MultipleZeta.orderPolytope Pin))) := by
          rw [Measure.prod_restrict]
          refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod (measurableSet_orderPolytope Pin))
          intro ⟨r, s⟩ ⟨hr, hs⟩
          have h1 : ContinuousAt (fun p : ℝ × (Pin → ℝ) ↦ ((p.1 : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) (r, s) :=
            (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hr.1.ne')).comp continuousAt_fst
          have h2 : ContinuousWithinAt
              (fun p : ℝ × (Pin → ℝ) ↦ cvxRRemFactor K hKord m M p₀ t_out p.2 p.1)
              (Ioo 0 (cvxDeltaOut hKord t_out) ×ˢ MultipleZeta.orderPolytope Pin) (r, s) :=
            ContinuousWithinAt.comp
              (g := fun q : (Pin → ℝ) × ℝ ↦ cvxRRemFactor K hKord m M p₀ t_out q.1 q.2)
              (f := Prod.swap)
              (continuousOn_cvxRRemFactor_prod K hKord m M p₀ ht_out hv_ne (s, r)
                ⟨hs, Set.Ioo_subset_Icc_self hr⟩)
              continuous_swap.continuousWithinAt
              (fun p hp ↦ ⟨hp.2, Set.Ioo_subset_Icc_self hp.1⟩)
          exact h1.continuousWithinAt.mul h2
        have hmeas2 : AEStronglyMeasurable
            (fun p : ℝ × (Pin → ℝ) ↦
              posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) p.2 * cvxEpsFactor K m M ε p.2)
            ((volume.restrict (Ioo 0 (cvxDeltaOut hKord t_out))).prod
              (volume.restrict (MultipleZeta.orderPolytope Pin))) := by
          have hmeas_eps : AEStronglyMeasurable (cvxEpsFactor K m M ε)
              (volume.restrict (MultipleZeta.orderPolytope Pin)) := by
            refine Measurable.aestronglyMeasurable ?_
            unfold cvxEpsFactor
            refine (Finset.measurable_prod _ fun x _ ↦ ?_).mul (Finset.measurable_prod _ fun pq _ ↦ ?_)
            · exact ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply x)).pow_const _).mul
                ((Complex.continuous_ofReal.measurable.comp
                  (measurable_const.sub (measurable_pi_apply x))).pow_const _)
            · exact (Complex.continuous_ofReal.measurable.comp
                (continuous_abs.measurable.comp
                  ((measurable_pi_apply pq.1).sub (measurable_pi_apply pq.2)))).pow_const _
          exact (hint_in.aestronglyMeasurable.mul hmeas_eps).comp_snd
        exact (hmeas1.mul hmeas2).congr (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Pi.mul_apply]; ring)
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_orderPolytope Pin))]
          with ⟨r, s⟩ ⟨hr, hs⟩
        rw [norm_mul, norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hr.1,
          show ((ε : ℂ) - 1).re = ε - 1 by simp]
        have h1 := norm_cvxEpsFactor_le_one K m M hε hs
        have h2 := norm_cvxRRemFactor_le K hKord p₀ ht_out hv_ne hs hr.1.le hr.2.le
        have h3 : ‖posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s‖ *
            ‖cvxEpsFactor K m M ε s‖ * ‖cvxRRemFactor K hKord m M p₀ t_out s r‖ ≤
            ‖posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s‖ * B := by
          calc _ ≤ ‖posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s‖ * 1 * B :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) zero_le_one)
            _ = _ := by rw [mul_one]
        exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hr.1.le _)
    have hpull_out :
        ∫ r in Ioo (0 : ℝ) (cvxDeltaOut hKord t_out),
          posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out *
          (((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) *
          ∫ s in MultipleZeta.orderPolytope Pin,
            posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s *
            cvxEpsFactor K m M ε s * cvxRRemFactor K hKord m M p₀ t_out s r =
        posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out *
          ∫ r in Ioo (0 : ℝ) (cvxDeltaOut hKord t_out),
            ∫ s in MultipleZeta.orderPolytope Pin,
              (((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) *
              (posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s *
                cvxEpsFactor K m M ε s * cvxRRemFactor K hKord m M p₀ t_out s r) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [mul_assoc, ← integral_const_mul]
    rw [hpull_out, MeasureTheory.integral_integral_swap hF_int, ← mul_assoc,
      mul_comm (ε : ℂ), mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun (measurableSet_orderPolytope Pin) fun s _ ↦ ?_
    simp only [g]
    have hpull_s :
        ∫ r in Ioo (0 : ℝ) (cvxDeltaOut hKord t_out),
          (((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) *
          (posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s *
            cvxEpsFactor K m M ε s * cvxRRemFactor K hKord m M p₀ t_out s r) =
        (posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s * cvxEpsFactor K m M ε s) *
          ∫ r in Ioo (0 : ℝ) (cvxDeltaOut hKord t_out),
            (((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) * cvxRRemFactor K hKord m M p₀ t_out s r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring
    rw [hpull_s]; ring
  -- Step 1b: Full outer integral rewrite for `ε > 0`.
  have hrewrite : ∀ ε : ℝ, 0 < ε →
      (ε : ℂ) * ∫ t in cvxSectorSet K hKne m M,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) t =
      ∫ t_out in MultipleZeta.orderPolytope Pout,
        posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out *
        ∫ s in MultipleZeta.orderPolytope Pin,
          posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s * g ε t_out s := by
    intro ε hε
    have hint_K : IntegrableOn (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K))
        (cvxSectorSet K hKne m M) volume :=
      ((integrableOn_orderPolytope_selbergℂ_iff _).mpr
        (wallFunctional_cvx_shift_re_pos K hK p₀ h0 hpos hε)).mono_set (fun t ht ↦ ht.1)
    let e := cvxSplitEquiv K hKord hmK hMK hmM_ne
    let E : Set ((Pout → ℝ) × (ℝ × (Pin → ℝ))) := e.symm ⁻¹' cvxSectorSet K hKne m M
    have hmp := volume_preserving_cvxSplitEquiv K hKord hmK hMK hmM_ne
    have hstep1 : ∫ t in cvxSectorSet K hKne m M,
          posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) t =
        ∫ q : (Pout → ℝ) × (ℝ × (Pin → ℝ)),
          E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q)) q := by
      rw [← integral_indicator (measurableSet_cvxSectorSet K hKne m M),
        ← hmp.integral_comp e.measurableEmbedding]
      congr 1; funext t
      by_cases ht : t ∈ cvxSectorSet K hKne m M
      · have hte : e t ∈ E := by simp [E, e, ht]
        simp [ht, hte, e]
      · have hte : e t ∉ E := by simp [E, e, ht]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hte]
    have hint_E : Integrable
        (E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q)))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h1 : Integrable ((cvxSectorSet K hKne m M).indicator
          (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K))) :=
        (integrable_indicator_iff (measurableSet_cvxSectorSet K hKne m M)).mpr hint_K
      refine (hmp.integrable_comp_emb e.measurableEmbedding (g := E.indicator
        (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q)))).mp ?_
      convert h1 using 1; funext t
      by_cases ht : t ∈ cvxSectorSet K hKne m M
      · have hte : e t ∈ E := by simp [E, e, ht]
        simp [ht, hte, e]
      · have hte : e t ∉ E := by simp [E, e, ht]
        simp only [Function.comp_apply]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hte]
    rw [hstep1, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_E, ← integral_const_mul]
    -- The outer integral is supported on `orderPolytope Pout`!
    have hsupp : ∀ t_out : Pout → ℝ, t_out ∉ MultipleZeta.orderPolytope Pout →
        ∫ p : ℝ × (Pin → ℝ),
          E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q))
            (t_out, p) = 0 := by
      intro t_out ht_out_not
      have hzero : ∀ p : ℝ × (Pin → ℝ), (t_out, p) ∉ E := by
        intro ⟨y_m, y_in⟩ hmem
        have ht_sec : e.symm (t_out, y_m, y_in) ∈ cvxSectorSet K hKne m M := hmem
        let r := y_m - t_out ⟨none⟩
        have hr_pos : 0 < r := by
          have := ht_sec.2.1 m hmK hmM_ne
          rw [cvxSplitEquiv_symm_apply, cvxSplitEquiv_symm_apply] at this
          simp [hmK, hMK, hmM_ne, Ne.symm hmM_ne] at this; linarith
        let s : Pin → ℝ := fun x ↦ (y_in x - t_out ⟨none⟩) / r
        have hcomb : e.symm (t_out, y_m, y_in) = cvxCombine K hKord m M t_out r s := by
          funext x; rw [cvxSplitEquiv_symm_apply]; simp only [cvxCombine, s, r]
          split_ifs <;> try rfl
          · ring
          · rw [mul_div_cancel₀ _ hr_pos.ne']; ring
        rw [hcomb] at ht_sec
        exact ht_out_not ((mem_cvxSectorSet_iff_split K hKord hKne hmM_orig t_out r s).mp ht_sec).1.1
      simp [Set.indicator_of_notMem (hzero _)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := MultipleZeta.orderPolytope Pout)
      fun t_out ht ↦ by rw [hsupp t_out ht, mul_zero]]
    have hae_slice := ((MeasureTheory.integrable_prod_iff hint_E.aestronglyMeasurable).mp hint_E).1
    refine setIntegral_congr_ae (measurableSet_orderPolytope Pout) ?_
    rw [← ae_restrict_iff' (measurableSet_orderPolytope Pout)]
    filter_upwards [ae_restrict_mem (measurableSet_orderPolytope Pout),
      hae_out_ne, ae_restrict_of_ae hae_slice] with t_out ht_out hv_ne hslice
    exact hinner_eq hε ht_out hv_ne hslice
  -- Step 2: Uniform bound `‖g ε t_out s‖ ≤ B` and pointwise limit `g ε t_out s → 1`.
  have hg_bound : ∀ {ε : ℝ} (_hε : 0 < ε) {t_out : Pout → ℝ}
      (_ht_out : t_out ∈ MultipleZeta.orderPolytope Pout)
      (_hv_ne : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩)
      {s : Pin → ℝ} (_hs : s ∈ MultipleZeta.orderPolytope Pin),
      ‖g ε t_out s‖ ≤ B := by
    intro ε hε t_out ht_out hv_ne s hs
    have hδ_pos : 0 < cvxDeltaOut hKord t_out := cvxDeltaOut_pos_of_mem hKord ht_out hv_ne
    have hδ_le1 : cvxDeltaOut hKord t_out ≤ 1 := by
      have h1 := cvxDeltaOut_le_half_y hKord t_out
      have h2 := (ht_out.1 ⟨none⟩).2
      linarith
    have hnorm_int : ‖(ε : ℂ) * ∫ r in Ioo 0 (cvxDeltaOut hKord t_out),
        ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * cvxRRemFactor K hKord m M p₀ t_out s r‖ ≤ B := by
      have hr_int : IntegrableOn (fun r : ℝ ↦ r ^ (ε - 1) * B)
          (Ioo 0 (cvxDeltaOut hKord t_out)) volume :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1)).1.mono_set
          Set.Ioo_subset_Ioc_self).mul_const B
      have hle : ‖∫ r in Ioo 0 (cvxDeltaOut hKord t_out),
          ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * cvxRRemFactor K hKord m M p₀ t_out s r‖ ≤
          ∫ r in Ioo 0 (cvxDeltaOut hKord t_out), r ^ (ε - 1) * B := by
        refine norm_integral_le_of_norm_le hr_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1,
          show ((ε : ℂ) - 1).re = ε - 1 by simp]
        exact mul_le_mul_of_nonneg_left
          (norm_cvxRRemFactor_le K hKord p₀ ht_out hv_ne hs hr.1.le hr.2.le)
          (Real.rpow_nonneg hr.1.le _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      calc ε * ‖∫ r in Ioo 0 (cvxDeltaOut hKord t_out),
              ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * cvxRRemFactor K hKord m M p₀ t_out s r‖
          ≤ ε * ∫ r in Ioo 0 (cvxDeltaOut hKord t_out), r ^ (ε - 1) * B :=
            mul_le_mul_of_nonneg_left hle hε.le
        _ = (ε * ∫ r in Ioo 0 (cvxDeltaOut hKord t_out), r ^ (ε - 1)) * B := by
            rw [integral_mul_const]; ring
        _ = (cvxDeltaOut hKord t_out) ^ ε * B := by
            have hpow : ε * ∫ r in Ioo 0 (cvxDeltaOut hKord t_out), r ^ (ε - 1) =
                (cvxDeltaOut hKord t_out) ^ ε := by
              rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
                ← intervalIntegral.integral_of_le hδ_pos.le,
                integral_rpow (Or.inl (by linarith : (-1 : ℝ) < ε - 1)),
                sub_add_cancel, Real.zero_rpow hε.ne', sub_zero]
              field_simp [hε.ne']
            rw [hpow]
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one hδ_pos.le hδ_le1 hε.le) hB_pos.le
        _ = B := one_mul B
    calc ‖g ε t_out s‖ = ‖cvxEpsFactor K m M ε s‖ *
            ‖(ε : ℂ) * ∫ r in Ioo 0 (cvxDeltaOut hKord t_out),
              ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * cvxRRemFactor K hKord m M p₀ t_out s r‖ := norm_mul _ _
      _ ≤ 1 * B := mul_le_mul (norm_cvxEpsFactor_le_one K m M hε hs) hnorm_int
            (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hg_tendsto : ∀ {t_out : Pout → ℝ}
      (_ht_out : t_out ∈ MultipleZeta.orderPolytope Pout)
      (_hv_ne : ∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩)
      {s : Pin → ℝ} (_hs : s ∈ MultipleZeta.orderPolytope Pin)
      (_hs_ne : ∀ x y : Pin, x ≠ y → s x ≠ s y),
      Tendsto (fun ε : ℝ ↦ g ε t_out s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro t_out ht_out hv_ne s hs hs_ne
    have hδ_pos : 0 < cvxDeltaOut hKord t_out := cvxDeltaOut_pos_of_mem hKord ht_out hv_ne
    have heps_lim : Tendsto (fun ε : ℝ ↦ cvxEpsFactor K m M ε s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hcpow_lim : ∀ (a : ℝ) (_ha : 0 < a) (c : ℝ),
          Tendsto (fun ε : ℝ ↦ ((a : ℝ) : ℂ) ^ ((c * ε : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        intro a ha c
        have ha_ne : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        have hcont : ContinuousAt (fun ε : ℝ ↦ ((a : ℝ) : ℂ) ^ ((c * ε : ℝ) : ℂ)) 0 := by
          have heq : (fun ε : ℝ ↦ ((a : ℝ) : ℂ) ^ ((c * ε : ℝ) : ℂ)) =
              fun ε : ℝ ↦ Complex.exp (Complex.log ((a : ℝ) : ℂ) * ((c * ε : ℝ) : ℂ)) := by
            ext ε; exact Complex.cpow_def_of_ne_zero ha_ne _
          rw [heq]
          exact (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)))).continuousAt
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      unfold cvxEpsFactor
      have h1 : Tendsto (fun ε : ℝ ↦ ∏ x : Pin,
          ((s x : ℂ) ^ ((2 * ε / (K.offDiag.card : ℝ) : ℝ) : ℂ)) *
          (((1 - s x : ℝ) : ℂ) ^ ((2 * ε / (K.offDiag.card : ℝ) : ℝ) : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        rw [show (1 : ℂ) = ∏ _x : Pin, ((1 : ℂ) * 1) by simp]
        refine tendsto_finset_prod_cvx _ fun x _ ↦ ?_
        have h1a := hcpow_lim (s x) (hs.1 x).1 (2 / (K.offDiag.card : ℝ))
        have h1b := hcpow_lim (1 - s x) (by linarith [(hs.1 x).2]) (2 / (K.offDiag.card : ℝ))
        simpa only [div_mul_eq_mul_div] using h1a.mul h1b
      have h2 : Tendsto (fun ε : ℝ ↦ ∏ pq ∈ (Finset.univ : Finset Pin).offDiag,
          ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ ((ε / (K.offDiag.card : ℝ) : ℝ) : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        rw [show (1 : ℂ) = ∏ _pq ∈ (Finset.univ : Finset Pin).offDiag, (1 : ℂ) by simp]
        refine tendsto_finset_prod_cvx _ fun pq hpq ↦ ?_
        have hpos : 0 < |s pq.1 - s pq.2| :=
          abs_pos.mpr (sub_ne_zero.mpr (hs_ne pq.1 pq.2 (Finset.mem_offDiag.mp hpq).2.2))
        have h2a := hcpow_lim |s pq.1 - s pq.2| hpos (1 / (K.offDiag.card : ℝ))
        simpa only [one_div_mul_eq_div] using h2a
      simpa using h1.mul h2
    have hint_lim : Tendsto
        (fun ε : ℝ ↦ (ε : ℂ) * ∫ r in Ioo 0 (cvxDeltaOut hKord t_out),
          ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * cvxRRemFactor K hKord m M p₀ t_out s r)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hcont_r := continuousOn_cvxRRemFactor_r K hKord m M p₀ ht_out hv_ne hs
      have hbound_r : ∀ r ∈ Ioo (0 : ℝ) (cvxDeltaOut hKord t_out),
          ‖cvxRRemFactor K hKord m M p₀ t_out s r‖ ≤ B :=
        fun r hr ↦ norm_cvxRRemFactor_le K hKord (m := m) (M := M) p₀ ht_out hv_ne (s := s) hs
          (r := r) hr.1.le hr.2.le
      have h := eps_mul_integral_rpow_mul_tendsto
        (δ := cvxDeltaOut hKord t_out) (M := B)
        (f := fun r ↦ cvxRRemFactor K hKord m M p₀ t_out s r)
        hδ_pos hB_pos.le (hcont_r.mono Set.Ico_subset_Icc_self) hbound_r
      have h0 : 𝓝 (cvxRRemFactor K hKord m M p₀ t_out s 0) = 𝓝 (1 : ℂ) :=
        congrArg 𝓝 (cvxRRemFactor_zero K hKord m M p₀ t_out s)
      exact h0 ▸ h
    simpa [g] using heps_lim.mul hint_lim
  -- Step 3: Inner dominated convergence on `s ∈ orderPolytope Pin`.
  have hinner_tendsto : ∀ {t_out : Pout → ℝ},
      t_out ∈ MultipleZeta.orderPolytope Pout →
      (∀ v : {x : P // x ∉ K}, t_out ⟨some v⟩ ≠ t_out ⟨none⟩) →
      Tendsto
        (fun ε : ℝ ↦ ∫ s in MultipleZeta.orderPolytope Pin,
          posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s * g ε t_out s)
        (𝓝[>] (0 : ℝ))
        (𝓝 (posetSelbergIntegralℂ Pin (cvxInnerParam K m M p₀))) := by
    intro t_out ht_out hv_ne
    unfold posetSelbergIntegralℂ
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s ↦ ‖posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s‖ * B)
      ?_ ?_ (hint_in.norm.mul_const B) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hmeas_eps : AEStronglyMeasurable (cvxEpsFactor K m M ε)
          (volume.restrict (MultipleZeta.orderPolytope Pin)) := by
        refine Measurable.aestronglyMeasurable ?_
        unfold cvxEpsFactor
        refine (Finset.measurable_prod _ fun x _ ↦ ?_).mul (Finset.measurable_prod _ fun pq _ ↦ ?_)
        · exact ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply x)).pow_const _).mul
            ((Complex.continuous_ofReal.measurable.comp
              (measurable_const.sub (measurable_pi_apply x))).pow_const _)
        · exact (Complex.continuous_ofReal.measurable.comp
            (continuous_abs.measurable.comp
              ((measurable_pi_apply pq.1).sub (measurable_pi_apply pq.2)))).pow_const _
      have hmeas_int : AEStronglyMeasurable
          (fun s : Pin → ℝ ↦
            (ε : ℂ) * ∫ r in Ioo 0 (cvxDeltaOut hKord t_out),
              ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * cvxRRemFactor K hKord m M p₀ t_out s r)
          (volume.restrict (MultipleZeta.orderPolytope Pin)) := by
        refine AEStronglyMeasurable.const_mul ?_ _
        refine AEStronglyMeasurable.integral_prod_right'
          (f := fun p : (Pin → ℝ) × ℝ ↦
            ((p.2 : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * cvxRRemFactor K hKord m M p₀ t_out p.1 p.2)
          (μ := volume.restrict (MultipleZeta.orderPolytope Pin))
          (ν := volume.restrict (Ioo 0 (cvxDeltaOut hKord t_out))) ?_
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_
          ((measurableSet_orderPolytope Pin).prod measurableSet_Ioo)
        intro ⟨s, r⟩ ⟨hs, hr⟩
        have h1 : ContinuousAt (fun p : (Pin → ℝ) × ℝ ↦ ((p.2 : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) (s, r) :=
          (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hr.1.ne')).comp continuousAt_snd
        have h2 := continuousOn_cvxRRemFactor_prod K hKord m M p₀ ht_out hv_ne (s, r)
          ⟨hs, Set.Ioo_subset_Icc_self hr⟩
        exact h1.continuousWithinAt.mul
          (h2.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self))
      exact hint_in.aestronglyMeasurable.mul (hmeas_eps.mul hmeas_int)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem (measurableSet_orderPolytope Pin)] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg_bound hε ht_out hv_ne hs) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (measurableSet_orderPolytope Pin), hae_in_ne] with s hs hs_ne
      simpa using tendsto_const_nhds.mul (hg_tendsto ht_out hv_ne hs hs_ne)
  -- Step 4: Outer dominated convergence on `t_out ∈ orderPolytope Pout`.
  have houter_tendsto : Tendsto
      (fun ε : ℝ ↦ ∫ t_out in MultipleZeta.orderPolytope Pout,
        posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out *
        (∫ s in MultipleZeta.orderPolytope Pin,
          posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s * g ε t_out s))
      (𝓝[>] (0 : ℝ))
      (𝓝 (posetSelbergIntegralℂ Pout (cvxOuterParam K hKord p₀) *
          posetSelbergIntegralℂ Pin (cvxInnerParam K m M p₀))) := by
    have hlim_eq : posetSelbergIntegralℂ Pout (cvxOuterParam K hKord p₀) *
        posetSelbergIntegralℂ Pin (cvxInnerParam K m M p₀) =
        ∫ t_out in MultipleZeta.orderPolytope Pout,
          posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out *
          posetSelbergIntegralℂ Pin (cvxInnerParam K m M p₀) := by
      unfold posetSelbergIntegralℂ; rw [integral_mul_const]
    rw [hlim_eq]
    let C_in : ℝ := ∫ s in MultipleZeta.orderPolytope Pin,
      ‖posetSelbergKernelℂ Pin (cvxInnerParam K m M p₀) s‖ * B
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun t_out ↦
        ‖posetSelbergKernelℂ Pout (cvxOuterParam K hKord p₀) t_out‖ * C_in)
      ?_ ?_ (hint_out.norm.mul_const C_in) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hint_K : IntegrableOn (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K))
          (cvxSectorSet K hKne m M) volume :=
        ((integrableOn_orderPolytope_selbergℂ_iff _).mpr
          (wallFunctional_cvx_shift_re_pos K hK p₀ h0 hpos hε)).mono_set (fun t ht ↦ ht.1)
      let e := cvxSplitEquiv K hKord hmK hMK hmM_ne
      let E : Set ((Pout → ℝ) × (ℝ × (Pin → ℝ))) := e.symm ⁻¹' cvxSectorSet K hKne m M
      have hmp := volume_preserving_cvxSplitEquiv K hKord hmK hMK hmM_ne
      have hint_E : Integrable
          (E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q)))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have h1 : Integrable ((cvxSectorSet K hKne m M).indicator
            (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K))) :=
          (integrable_indicator_iff (measurableSet_cvxSectorSet K hKne m M)).mpr hint_K
        refine (hmp.integrable_comp_emb e.measurableEmbedding (g := E.indicator
          (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q)))).mp ?_
        convert h1 using 1; funext t
        by_cases ht : t ∈ cvxSectorSet K hKne m M
        · have hte : e t ∈ E := by simp [E, e, ht]
          simp [ht, hte, e]
        · have hte : e t ∉ E := by simp [E, e, ht]
          simp only [Function.comp_apply]
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hte]
      have hae_slice := ((MeasureTheory.integrable_prod_iff hint_E.aestronglyMeasurable).mp hint_E).1
      have hmeas_E : AEStronglyMeasurable
          (fun t_out ↦ (ε : ℂ) * ∫ p : ℝ × (Pin → ℝ),
            E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • cvxTransverseDir K) (e.symm q))
              (t_out, p))
          (volume.restrict (MultipleZeta.orderPolytope Pout)) :=
        (hint_E.aestronglyMeasurable.integral_prod_right'.const_mul _).mono_measure
          Measure.restrict_le_self
      refine hmeas_E.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderPolytope Pout),
        hae_out_ne, ae_restrict_of_ae hae_slice] with t_out ht_out hv_ne hslice
      exact hinner_eq hε ht_out hv_ne hslice
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem (measurableSet_orderPolytope Pout), hae_out_ne]
        with t_out ht_out hv_ne
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine norm_integral_le_of_norm_le (hint_in.norm.mul_const B) ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderPolytope Pin)] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg_bound hε ht_out hv_ne hs) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (measurableSet_orderPolytope Pout), hae_out_ne]
        with t_out ht_out hv_ne
      exact tendsto_const_nhds.mul (hinner_tendsto ht_out hv_ne)
  refine houter_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hrewrite ε hε).symm

/-- **Main Theorem 3c (Order-Convex Collision Wall Residue Value)**: at any interior point `p₀`
of an order-convex collision wall `L_K^cvx(p₀) = 0` (`K ∈ cvxWalls P`), the residue value equals
the outer integral on `QuotientPoset P K` times the sum over `(m, M) ∈ cvxMinMaxFinset K` of
the inner integrals on `K \ {m, M}`. -/
theorem wallResidueValue_cvx {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hK : K ∈ cvxWalls P)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re) :
    wallResidueValue (Wall.cvx K hK) p₀ =
      posetSelbergIntegralℂ (QuotientPoset P K (Finset.mem_filter.mp hK).2.2)
        (cvxOuterParam K (Finset.mem_filter.mp hK).2.2 p₀) *
      ∑ p ∈ cvxMinMaxFinset K,
        posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ p.1 ∧ x ≠ p.2}
          (cvxInnerParam K p.1 p.2 p₀) := by
  have hKcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  let v := cvxTransverseDir K
  have hv1 : wallFunctional (Wall.cvx K hK) (p₀ + v) = 1 :=
    wallFunctional_cvx_transverseDir K hK p₀ h0
  have hmem_tube : ∀ ε : ℝ, 0 < ε → p₀ + (ε : ℂ) • v ∈ posetSelbergTube P := fun ε hε ↦
    wallFunctional_cvx_shift_re_pos K hK p₀ h0 hpos hε
  -- Tail limit = 0
  have htail_tendsto : Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) * ∫ t in cvxTailSet K hKne,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_eps_mul_integral_tail_zero p₀ v (cvxTransverseDir_re_nonneg K)
      (cvxTailSet K hKne) (fun t ht ↦ ht.1)
      (integrableOn_cvxTailSet K hK hKne h0 hpos)
  -- Near-wall limit = ∑_{(m, M) ∈ cvxMinMaxFinset K} I_{P/K} * I_{K \ {m, M}}
  have hnear_tendsto : Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) * ∫ t in cvxNearSet K hKne,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v) t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (posetSelbergIntegralℂ (QuotientPoset P K (Finset.mem_filter.mp hK).2.2)
            (cvxOuterParam K (Finset.mem_filter.mp hK).2.2 p₀) *
          ∑ p ∈ cvxMinMaxFinset K,
            posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ p.1 ∧ x ≠ p.2}
              (cvxInnerParam K p.1 p.2 p₀))) := by
    have hsum_tendsto : Tendsto
        (fun ε : ℝ ↦ ∑ p ∈ cvxMinMaxFinset K,
          (ε : ℂ) * ∫ t in cvxSectorSet K hKne p.1 p.2,
            posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v) t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ p ∈ cvxMinMaxFinset K,
          posetSelbergIntegralℂ (QuotientPoset P K (Finset.mem_filter.mp hK).2.2)
            (cvxOuterParam K (Finset.mem_filter.mp hK).2.2 p₀) *
          posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ p.1 ∧ x ≠ p.2}
            (cvxInnerParam K p.1 p.2 p₀))) :=
      tendsto_finset_sum_cvx _ fun p hp ↦ cvxSector_integral_tendsto K hK hKne hp h0 hpos
    rw [← Finset.mul_sum] at hsum_tendsto
    refine hsum_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint_OP : IntegrableOn (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v))
        (MultipleZeta.orderPolytope P) volume :=
      (integrableOn_orderPolytope_selbergℂ_iff _).mpr (hmem_tube ε hε)
    rw [← Finset.mul_sum]
    congr 1
    rw [setIntegral_congr_set (cvxNearSet_ae_eq_biUnion_sectors K hKcard hKne)]
    convert (MeasureTheory.integral_biUnion_finset (cvxMinMaxFinset K)
      (fun p _ ↦ measurableSet_cvxSectorSet K hKne p.1 p.2)
      (cvxSectorSet_pairwiseDisjoint K hKne)
      (fun p _ ↦ hint_OP.mono_set (fun t ht ↦ ht.1))).symm
  -- Combine near + tail = full `orderPolytope P`
  have hfull_tendsto : Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) * posetSelbergIntegralℂ P (p₀ + (ε : ℂ) • v))
      (𝓝[>] (0 : ℝ))
      (𝓝 (posetSelbergIntegralℂ (QuotientPoset P K (Finset.mem_filter.mp hK).2.2)
            (cvxOuterParam K (Finset.mem_filter.mp hK).2.2 p₀) *
          ∑ p ∈ cvxMinMaxFinset K,
            posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ p.1 ∧ x ≠ p.2}
              (cvxInnerParam K p.1 p.2 p₀))) := by
    have hadd := hnear_tendsto.add htail_tendsto
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint_OP : IntegrableOn (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v))
        (MultipleZeta.orderPolytope P) volume :=
      (integrableOn_orderPolytope_selbergℂ_iff _).mpr (hmem_tube ε hε)
    have hunion : MultipleZeta.orderPolytope P = cvxNearSet K hKne ∪ cvxTailSet K hKne := by
      ext t; simp only [Set.mem_union, cvxNearSet, cvxTailSet, Set.mem_setOf_eq]
      constructor
      · intro ht
        rcases lt_or_ge (K.sup' hKne t - K.inf' hKne t) (cvxDelta K hKne t) with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr ⟨ht, h⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hdisj : Disjoint (cvxNearSet K hKne) (cvxTailSet K hKne) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h2.2 h1.2
    unfold posetSelbergIntegralℂ
    rw [hunion, setIntegral_union hdisj (measurableSet_cvxTailSet K hKne)
      (hint_OP.mono_set (fun t ht ↦ ht.1))
      (hint_OP.mono_set (fun t ht ↦ ht.1)), mul_add]
  exact wallResidueValue_eq_of_real_limit (Wall.cvx K hK) p₀ v _ h0 hpos hv1 hfull_tendsto

/-- **Main Theorem 3c (Order-Convex Collision Wall Complex Transverse Residue)**: for any
interior point `p₀` of an order-convex collision wall `L_K^cvx(p₀) = 0` (`K ∈ cvxWalls P`) and
any transverse complex direction `v` with `L_K^cvx(p₀ + v) ≠ 0`,
`L_K^cvx(p₀ + z v) * I_P^ext(p₀ + z v)` converges as `z → 0` (`z ≠ 0`) to
`I_{P/K}^ℂ(cvxOuterParam) * ∑_{(m, M) ∈ cvxMinMaxFinset K} I_{K \ {m, M}}^ℂ(cvxInnerParam)`. -/
theorem posetSelberg_residue_ordConnected {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hK : K ∈ cvxWalls P)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re)
    {v : ParamSpace P} (hv : wallFunctional (Wall.cvx K hK) (p₀ + v) ≠ 0) :
    Tendsto
      (fun z : ℂ ↦ wallFunctional (Wall.cvx K hK) (p₀ + z • v) *
        posetSelbergExt P (p₀ + z • v))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (posetSelbergIntegralℂ (QuotientPoset P K (Finset.mem_filter.mp hK).2.2)
            (cvxOuterParam K (Finset.mem_filter.mp hK).2.2 p₀) *
          ∑ p ∈ cvxMinMaxFinset K,
            posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ p.1 ∧ x ≠ p.2}
              (cvxInnerParam K p.1 p.2 p₀))) := by
  rw [← wallResidueValue_cvx K hK h0 hpos]
  exact tendsto_wall_mul_posetSelbergExt (Wall.cvx K hK) p₀ v h0 hpos hv

end CvxWallResidue

end PosetSelbergMeromorphic

