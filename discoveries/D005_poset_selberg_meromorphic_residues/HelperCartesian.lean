import HelperCore
import HelperMellin
import HelperCartesianTree

open MeasureTheory Set BigOperators Filter Topology Function PosetSelbergHelper PosetSelbergCartesian PosetSelbergMellin
open scoped Classical ENNReal

namespace PosetSelbergMeromorphic

/-! # Module 3b-2: Full Cartesian-Tree Monomialization & Theorem 2

We assemble the recursive subtree charts from `HelperCartesianTree` with `projMap` and `shear_m`
into a full change-of-variables chart `treeChart n T : (0, 1)^n → gapSimplexRegion n T`, prove
that `gapSimplex n` is partitioned a.e. into the disjoint `gapSimplexRegion n T`, monomialize the
complex poset Selberg–Beta kernel on every `(e, T)` chamber, and invoke `entireMellin` from
`HelperMellin` to establish Theorem 2 (`existsUnique_entire_posetSelberg_regularization`).
-/

section TreeChart

/-- Bijection between `Fin n` and the `n` non-root indices `{k : Fin (n + 1) // k.1 ≠ rt}`
induced by swapping `⟨rt, hr⟩` with `Fin.last n`. -/
def nonRootIndex {n : ℕ} (T : IntervalBST 0 (n + 1)) :
    Fin n ≃ {k : Fin (n + 1) // k.1 ≠ T.root (Nat.zero_lt_succ n)} :=
  let m : Fin (n + 1) := ⟨T.root (Nat.zero_lt_succ n), T.root_lt (Nat.zero_lt_succ n)⟩
  { toFun := fun i ↦
      ⟨Equiv.swap m (Fin.last n) i.castSucc, fun h ↦ by
        have h1 : Equiv.swap m (Fin.last n) i.castSucc = m := Fin.ext h
        have h2 : i.castSucc = Fin.last n := by
          have := congrArg (Equiv.swap m (Fin.last n)) h1
          simpa [Equiv.swap_apply_left] using this
        have := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega⟩
    invFun := fun k ↦
      ⟨(Equiv.swap m (Fin.last n) k.1).1, by
        have hne : Equiv.swap m (Fin.last n) k.1 ≠ Fin.last n := fun h ↦ by
          have h1 : k.1 = m := by
            have := congrArg (Equiv.swap m (Fin.last n)) h
            simpa [Equiv.swap_apply_right] using this
          exact k.2 (congrArg Fin.val h1)
        have hlt := (Equiv.swap m (Fin.last n) k.1).2
        have hne' : (Equiv.swap m (Fin.last n) k.1).1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega⟩
    left_inv := fun i ↦ by
      ext
      simp only [Equiv.swap_apply_self, Fin.val_castSucc]
    right_inv := fun k ↦ by
      ext
      have hcast : (⟨(Equiv.swap m (Fin.last n) k.1).1, by
          have hne : Equiv.swap m (Fin.last n) k.1 ≠ Fin.last n := fun h ↦ by
            have h1 : k.1 = m := by
              have := congrArg (Equiv.swap m (Fin.last n)) h
              simpa [Equiv.swap_apply_right] using this
            exact k.2 (congrArg Fin.val h1)
          have hlt := (Equiv.swap m (Fin.last n) k.1).2
          have hne' : (Equiv.swap m (Fin.last n) k.1).1 ≠ n := fun h ↦ hne (Fin.ext h)
          omega⟩ : Fin n).castSucc = Equiv.swap m (Fin.last n) k.1 := by
        ext; rfl
      simp [hcast] }

/-- The natural number node index `∈ [0, n + 1) \ {rt}` corresponding to `i : Fin n`. -/
def nonRootNat {n : ℕ} (T : IntervalBST 0 (n + 1)) (i : Fin n) : ℕ :=
  (nonRootIndex T i).1.1

lemma nonRootNat_lt {n : ℕ} (T : IntervalBST 0 (n + 1)) (i : Fin n) :
    nonRootNat T i < n + 1 := (nonRootIndex T i).1.2

lemma nonRootNat_ne_root {n : ℕ} (T : IntervalBST 0 (n + 1)) (i : Fin n) :
    nonRootNat T i ≠ T.root (Nat.zero_lt_succ n) := (nonRootIndex T i).2

lemma nonRootNat_injective {n : ℕ} (T : IntervalBST 0 (n + 1)) :
    Function.Injective (nonRootNat T) := fun i j h ↦
  (nonRootIndex T).injective (Subtype.ext (Fin.ext h))

/-- Equivalence between `{k : Fin (n + 1) // k.1 ≠ rt}` and `SubNodes 0 rt ⊕ SubNodes (rt + 1) (n + 1)`. -/
def nonRootSumEquiv {n : ℕ} (rt : ℕ) (hr : rt < n + 1) :
    {k : Fin (n + 1) // k.1 ≠ rt} ≃ SubNodes 0 rt ⊕ SubNodes (rt + 1) (n + 1) where
  toFun := fun k ↦
    if hlt : k.1.1 < rt then
      Sum.inl ⟨k.1.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩⟩
    else
      Sum.inr ⟨k.1.1, Finset.mem_Ico.mpr ⟨by have := k.2; omega, k.1.2⟩⟩
  invFun := fun s ↦ match s with
    | Sum.inl j =>
      let hj := Finset.mem_Ico.mp j.2
      ⟨⟨j.1, by omega⟩, by dsimp; omega⟩
    | Sum.inr j =>
      let hj := Finset.mem_Ico.mp j.2
      ⟨⟨j.1, hj.2⟩, by dsimp; omega⟩
  left_inv := fun k ↦ by
    by_cases hlt : k.1.1 < rt
    · simp [hlt]
    · simp [hlt]
  right_inv := fun s ↦ by
    cases s with
    | inl j =>
      have hj := Finset.mem_Ico.mp j.2
      simp [hj.2]
    | inr j =>
      have hj := Finset.mem_Ico.mp j.2
      have hnot : ¬ j.1 < rt := by omega
      simp [hnot]

/-- Equivalence `Fin n ≃ SubNodes 0 rt ⊕ SubNodes (rt + 1) (n + 1)` for `T : IntervalBST 0 (n + 1)`. -/
def nonRootEquiv {n : ℕ} (T : IntervalBST 0 (n + 1)) :
    Fin n ≃ SubNodes 0 (T.root (Nat.zero_lt_succ n)) ⊕
      SubNodes (T.root (Nat.zero_lt_succ n) + 1) (n + 1) :=
  (nonRootIndex T).trans (nonRootSumEquiv (T.root (Nat.zero_lt_succ n)) (T.root_lt (Nat.zero_lt_succ n)))

/-- Extension of `u : Fin n → ℝ` to `ℕ → ℝ` with value `1` at `T.root` and `u i` at `nonRootNat T i`. -/
def extU {n : ℕ} (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n + 1 then
    if hne : k ≠ T.root (Nat.zero_lt_succ n) then
      u ((nonRootIndex T).symm ⟨⟨k, hk⟩, hne⟩)
    else 1
  else 0

lemma extU_nonRootNat {n : ℕ} (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) (i : Fin n) :
    extU T u (nonRootNat T i) = u i := by
  unfold extU
  rw [dif_pos (nonRootNat_lt T i), dif_pos (nonRootNat_ne_root T i)]
  have h : (⟨⟨nonRootNat T i, nonRootNat_lt T i⟩, nonRootNat_ne_root T i⟩ :
      {k : Fin (n + 1) // k.1 ≠ T.root (Nat.zero_lt_succ n)}) = nonRootIndex T i := by
    ext; rfl
  rw [h, Equiv.symm_apply_apply]

lemma extU_root {n : ℕ} (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) :
    extU T u (T.root (Nat.zero_lt_succ n)) = 1 := by
  unfold extU
  rw [dif_pos (T.root_lt (Nat.zero_lt_succ n)), dif_neg (not_not.mpr rfl)]

/-- Left and right subtrees of `T : IntervalBST 0 (n + 1)`. -/
def leftSub {n : ℕ} (T : IntervalBST 0 (n + 1)) :
    IntervalBST 0 (T.root (Nat.zero_lt_succ n)) :=
  match T with
  | .node _ _ _ left _ => left

def rightSub {n : ℕ} (T : IntervalBST 0 (n + 1)) :
    IntervalBST (T.root (Nat.zero_lt_succ n) + 1) (n + 1) :=
  match T with
  | .node _ _ _ _ right => right

/-- `Δ_full (shear_m n m Δ) k = Δ_full Δ (Equiv.swap m (Fin.last n) k)`. -/
lemma Δ_full_shear_m {n : ℕ} (m : Fin (n + 1)) (Δ : Fin n → ℝ) (k : Fin (n + 1)) :
    Δ_full (shear_m n m Δ) k = Δ_full Δ (Equiv.swap m (Fin.last n) k) := by
  unfold shear_m
  split_ifs with hm
  · -- m.1 < n
    let m₀ : Fin n := ⟨m.1, hm⟩
    have hsum_shear : ∑ i : Fin n, shear_m_aux n m₀ Δ i = 1 - Δ m₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
      have hm₀ : shear_m_aux n m₀ Δ m₀ = 1 - ∑ j : Fin n, Δ j := by
        simp [shear_m_aux]
      have hrest : ∑ i ∈ Finset.univ.erase m₀, shear_m_aux n m₀ Δ i =
          ∑ i ∈ Finset.univ.erase m₀, Δ i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ m₀ := (Finset.mem_erase.mp hi).1
        simp [shear_m_aux, hne]
      rw [hm₀, hrest]
      have hsplit := Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ m₀)
      linarith
    by_cases hkm : k = m
    · subst hkm
      rw [Equiv.swap_apply_left]
      unfold Δ_full
      simp only [hm, Fin.val_last, lt_irrefl, ↓reduceDIte]
      change shear_m_aux n m₀ Δ m₀ = 1 - ∑ i : Fin n, Δ i
      simp [shear_m_aux]
    · by_cases hkl : k = Fin.last n
      · subst hkl
        rw [Equiv.swap_apply_right]
        unfold Δ_full
        simp only [Fin.val_last, lt_irrefl, hm, ↓reduceDIte]
        rw [hsum_shear]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne hkm hkl]
        have hklt : k.1 < n := by
          have := k.2
          have hne : k.1 ≠ n := fun h ↦ hkl (Fin.ext h)
          omega
        unfold Δ_full
        simp only [hklt, ↓reduceDIte]
        have hne : (⟨k.1, hklt⟩ : Fin n) ≠ m₀ := fun h ↦ hkm (Fin.ext (by simpa [m₀] using congrArg Fin.val h))
        change shear_m_aux n m₀ Δ ⟨k.1, hklt⟩ = Δ ⟨k.1, hklt⟩
        simp [shear_m_aux, hne]
  · -- m = Fin.last n
    have hm_last : m = Fin.last n := Fin.ext (by have := m.2; simp only [Fin.val_last]; omega)
    subst hm_last
    simp [Equiv.swap_self]

/-- Region of `gapSimplex n` whose Cartesian tree on `Δ_full Δ` is `T : IntervalBST 0 (n + 1)`. -/
def gapSimplexRegion (n : ℕ) (T : IntervalBST 0 (n + 1)) : Set (Fin n → ℝ) :=
  {Δ ∈ gapSimplex n | T.inRegion (fun k ↦ if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0)}

lemma measurableSet_gapSimplexRegion (n : ℕ) (T : IntervalBST 0 (n + 1)) :
    MeasurableSet (gapSimplexRegion n T) := by
  have haux : ∀ {l r : ℕ} (T' : IntervalBST l r),
      MeasurableSet {Δ : Fin n → ℝ | T'.inRegion (fun k ↦ if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0)} := by
    intro l r T'
    induction T' with
    | empty _ => simp [IntervalBST.inRegion]
    | @node l r rt hl hr left right ihl ihr =>
      have h1 : MeasurableSet {Δ : Fin n → ℝ |
          ∀ k ∈ (Finset.Ico l r).erase rt,
            (if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0) <
            (if hrt : rt < n + 1 then Δ_full Δ ⟨rt, hrt⟩ else 0)} := by
        have hEq1 : {Δ : Fin n → ℝ |
            ∀ k ∈ (Finset.Ico l r).erase rt,
              (if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0) <
              (if hrt : rt < n + 1 then Δ_full Δ ⟨rt, hrt⟩ else 0)} =
            ⋂ k ∈ (((Finset.Ico l r).erase rt : Finset ℕ) : Set ℕ),
              {Δ : Fin n → ℝ |
                (if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0) <
                (if hrt : rt < n + 1 then Δ_full Δ ⟨rt, hrt⟩ else 0)} := by
          ext Δ; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_coe]
        rw [hEq1]
        refine MeasurableSet.biInter (((Finset.Ico l r).erase rt).countable_toSet) fun k _ ↦ ?_
        have hΔm : ∀ j : ℕ, Measurable (fun Δ : Fin n → ℝ ↦
            if hj : j < n + 1 then Δ_full Δ ⟨j, hj⟩ else 0) := fun j ↦ by
          by_cases hj : j < n + 1
          · simp only [hj, ↓reduceDIte]
            unfold Δ_full
            split_ifs
            · exact measurable_pi_apply _
            · exact measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
          · simp only [hj, ↓reduceDIte]; exact measurable_const
        exact measurableSet_lt (hΔm k) (hΔm rt)
      have heq : {Δ : Fin n → ℝ |
            (IntervalBST.node rt hl hr left right).inRegion
              (fun k ↦ if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0)} =
          {Δ : Fin n → ℝ | ∀ k ∈ (Finset.Ico l r).erase rt,
            (if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0) <
            (if hrt : rt < n + 1 then Δ_full Δ ⟨rt, hrt⟩ else 0)} ∩
          {Δ : Fin n → ℝ | left.inRegion (fun k ↦ if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0)} ∩
          {Δ : Fin n → ℝ | right.inRegion (fun k ↦ if hk : k < n + 1 then Δ_full Δ ⟨k, hk⟩ else 0)} := by
        ext Δ
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, IntervalBST.inRegion,
          Finset.mem_erase, Finset.mem_Ico]
        exact ⟨fun ⟨ha, hb, hc⟩ ↦ ⟨⟨fun k ⟨hne, hkl, hkr⟩ ↦ ha k hkl hkr hne, hb⟩, hc⟩,
               fun ⟨⟨ha, hb⟩, hc⟩ ↦ ⟨fun k hkl hkr hne ↦ ha k ⟨hne, hkl, hkr⟩, hb, hc⟩⟩
      rw [heq]
      exact (h1.inter ihl).inter ihr
  exact (measurableSet_gapSimplex n).inter (haux T)

/-- Intermediate map `wT n T : (Fin n → ℝ) → (Fin n → ℝ)` sending ratio coordinates `u`
to the `n` non-root tree weights `w_k = treeWeight T (extU T u) k`. -/
noncomputable def wT (n : ℕ) (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ T.treeWeight (Nat.zero_lt_succ n) (extU T u) (nonRootNat T i)

/-- Full Cartesian-tree chart `treeChart n T : (0, 1)^n → gapSimplexRegion n T`. -/
noncomputable def treeChart (n : ℕ) (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) : Fin n → ℝ :=
  shear_m n ⟨T.root (Nat.zero_lt_succ n), T.root_lt (Nat.zero_lt_succ n)⟩ (projMap n (wT n T u))

/-- Sum of all `n + 1` tree weights `S_T(u) = ∑_{k=0}^n treeWeight T (extU T u) k`. -/
noncomputable def weightSum (n : ℕ) (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), T.treeWeight (Nat.zero_lt_succ n) (extU T u) k

lemma weightSum_eq_one_add_sum_wT (n : ℕ) (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) :
    weightSum n T u = 1 + ∑ i : Fin n, wT n T u i := by
  unfold weightSum wT
  have hrt : T.root (Nat.zero_lt_succ n) ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (T.root_lt (Nat.zero_lt_succ n))
  rw [← Finset.add_sum_erase _ _ hrt, T.treeWeight_root (Nat.zero_lt_succ n)]
  congr 1
  refine Finset.sum_bij (fun k hk ↦ (nonRootIndex T).symm
      ⟨⟨k, Finset.mem_range.mp (Finset.mem_erase.mp hk).2⟩, (Finset.mem_erase.mp hk).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ heq
    have := (nonRootIndex T).symm.injective heq
    exact congrArg (fun x : {k : Fin (n + 1) // k.1 ≠ _} ↦ x.1.1) this
  · intro i _
    refine ⟨nonRootNat T i, Finset.mem_erase.mpr ⟨nonRootNat_ne_root T i,
      Finset.mem_range.mpr (nonRootNat_lt T i)⟩, ?_⟩
    have h : (⟨⟨nonRootNat T i, nonRootNat_lt T i⟩, nonRootNat_ne_root T i⟩ :
        {k : Fin (n + 1) // k.1 ≠ T.root (Nat.zero_lt_succ n)}) = nonRootIndex T i := by
      ext; rfl
    rw [h, Equiv.symm_apply_apply]
  · intro k hk
    have h : nonRootNat T ((nonRootIndex T).symm
        ⟨⟨k, Finset.mem_range.mp (Finset.mem_erase.mp hk).2⟩, (Finset.mem_erase.mp hk).1⟩) = k := by
      unfold nonRootNat
      rw [Equiv.apply_symm_apply]
    rw [h]

lemma Δ_full_treeChart (n : ℕ) (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ)
    (hS : weightSum n T u ≠ 0) (k : Fin (n + 1)) :
    Δ_full (treeChart n T u) k =
      T.treeWeight (Nat.zero_lt_succ n) (extU T u) k.1 / weightSum n T u := by
  unfold treeChart
  rw [Δ_full_shear_m, weightSum_eq_one_add_sum_wT]
  rw [weightSum_eq_one_add_sum_wT] at hS
  let m : Fin (n + 1) := ⟨T.root (Nat.zero_lt_succ n), T.root_lt (Nat.zero_lt_succ n)⟩
  by_cases hkm : k = m
  · subst hkm
    rw [Equiv.swap_apply_left]
    unfold Δ_full
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
    have hsum : ∑ i : Fin n, projMap n (wT n T u) i =
        (∑ i : Fin n, wT n T u i) / (1 + ∑ i : Fin n, wT n T u i) := by
      unfold projMap; rw [Finset.sum_div]
    rw [hsum, T.treeWeight_root (Nat.zero_lt_succ n)]
    field_simp [hS]; ring
  · have hne : k.1 ≠ T.root (Nat.zero_lt_succ n) := fun h ↦ hkm (Fin.ext h)
    let i : Fin n := (nonRootIndex T).symm ⟨k, hne⟩
    have hi_eq : Equiv.swap m (Fin.last n) k = i.castSucc := by
      have h1 : nonRootIndex T i = ⟨k, hne⟩ := Equiv.apply_symm_apply _ _
      have h2 : Equiv.swap m (Fin.last n) i.castSucc = k := congrArg Subtype.val h1
      rw [← h2, Equiv.swap_apply_self]
    rw [hi_eq]
    unfold Δ_full
    simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
    have hwi : projMap n (wT n T u) ⟨i.1, i.2⟩ = wT n T u i / (1 + ∑ j : Fin n, wT n T u j) := rfl
    rw [hwi]
    unfold wT
    have hnat : nonRootNat T i = k.1 := by
      unfold nonRootNat
      have h1 : nonRootIndex T i = ⟨k, hne⟩ := Equiv.apply_symm_apply _ _
      exact congrArg (fun x : {k : Fin (n + 1) // k.1 ≠ _} ↦ x.1.1) h1
    rw [hnat]

/-- Real Jacobian of `treeChart n T` on `(0, 1)^n`:
`S_T(u)^{-(n + 1)} * ∏_{i : Fin n} (u i)^{|I_T(nonRootNat T i)| - 1}`. -/
noncomputable def treeChartJacReal (n : ℕ) (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) : ℝ :=
  (weightSum n T u) ^ (-(n + 1 : ℝ)) *
    ∏ i : Fin n, (u i) ^ ((T.subInterval (nonRootNat T i)).2 - (T.subInterval (nonRootNat T i)).1 - 1)

lemma measurable_wT (n : ℕ) (T : IntervalBST 0 (n + 1)) : Measurable (wT n T) := by
  rw [measurable_pi_iff]
  intro i
  unfold wT IntervalBST.treeWeight
  refine Finset.measurable_prod _ fun j hj ↦ ?_
  have hj_ico := (Finset.mem_filter.mp hj).1
  have hj_ne := (Finset.mem_filter.mp hj).2.1
  have hj_lt : j < n + 1 := (Finset.mem_Ico.mp hj_ico).2
  have heq : (fun u : Fin n → ℝ ↦ extU T u j) =
      fun u ↦ u ((nonRootIndex T).symm ⟨⟨j, hj_lt⟩, hj_ne⟩) := by
    ext u; unfold extU; rw [dif_pos hj_lt, dif_pos hj_ne]
  rw [heq]
  exact measurable_pi_apply _

lemma measurable_treeChart (n : ℕ) (T : IntervalBST 0 (n + 1)) : Measurable (treeChart n T) :=
  (shear_m n _).measurable.comp ((measurable_projMap n).comp (measurable_wT n T))

lemma measurable_treeChartJacReal (n : ℕ) (T : IntervalBST 0 (n + 1)) :
    Measurable (treeChartJacReal n T) := by
  unfold treeChartJacReal
  have hS : Measurable (weightSum n T) := by
    unfold weightSum
    have : (fun u ↦ ∑ k ∈ Finset.range (n + 1), T.treeWeight (Nat.zero_lt_succ n) (extU T u) k) =
        fun u ↦ 1 + ∑ i : Fin n, wT n T u i := by
      ext u; exact weightSum_eq_one_add_sum_wT n T u
    rw [this]
    exact measurable_const.add
      (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp (measurable_wT n T))
  refine (hS.pow_const _).mul ?_
  exact Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const _

lemma treeChartJacReal_pos {n : ℕ} (T : IntervalBST 0 (n + 1)) {u : Fin n → ℝ}
    (hu : u ∈ Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1)) :
    0 < treeChartJacReal n T u := by
  unfold treeChartJacReal
  have hu_pos : ∀ k, 0 ≤ k → k < n + 1 → 0 < extU T u k := fun k _ hk ↦ by
    unfold extU
    rw [dif_pos hk]
    split_ifs with hne
    · exact (hu _ trivial).1
    · exact zero_lt_one
  have hS_pos : 0 < weightSum n T u := by
    rw [weightSum_eq_one_add_sum_wT]
    have hsum : 0 ≤ ∑ i : Fin n, wT n T u i := Finset.sum_nonneg fun i _ ↦
      (T.treeWeight_pos (Nat.zero_lt_succ n) (fun j h1 h2 _ ↦ hu_pos j h1 h2)).le
    linarith
  exact mul_pos (Real.rpow_pos_of_pos hS_pos _)
    (Finset.prod_pos fun i _ ↦ pow_pos (hu i trivial).1 _)

private lemma volume_preserving_sumArrowEquivProdArrow (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (sumArrowEquivProdArrow α β ℝ) volume (volume.prod volume) := by
  let p : α ⊕ β → Prop := fun x ↦ x.isLeft = true
  have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : α ⊕ β ↦ ℝ) p
  let eL : {x : α ⊕ β // p x} ≃ α :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inl a, _ => a | Sum.inr _, hx => absurd hx (by simp [p])
      invFun := fun a ↦ ⟨Sum.inl a, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => simp [p] at hx
      right_inv := fun _ ↦ rfl }
  let eR : {x : α ⊕ β // ¬ p x} ≃ β :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inr b, _ => b | Sum.inl _, hx => absurd rfl hx
      invFun := fun b ↦ ⟨Sum.inr b, by simp [p]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => simp [p] at hx | inr _ => rfl
      right_inv := fun _ ↦ rfl }
  have hL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eL) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eL
  have hR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eR) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eR
  have hcomp := (hL.prod hR).comp hp
  convert hcomp using 1
  ext f
  · rfl
  · rfl

/-- Pushforward of `(volume.restrict (0, 1)^n).withDensity (ENNReal.ofReal ∘ treeChartJacReal n T)`
along `treeChart n T` is `volume.restrict (gapSimplexRegion n T)`. -/
theorem map_treeChart_eq_restrict_gapSimplexRegion (n : ℕ) (T : IntervalBST 0 (n + 1)) :
    Measure.map (treeChart n T)
      ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))).withDensity
        (fun u ↦ ENNReal.ofReal (treeChartJacReal n T u))) =
      volume.restrict (gapSimplexRegion n T) := by
  cases T with
  | @node _ _ rt hl hr left right =>
    let T0 : IntervalBST 0 (n + 1) := IntervalBST.node rt hl hr left right
    let e := nonRootEquiv T0
    let Φ : (Fin n → ℝ) ≃ᵐ ((SubNodes 0 rt → ℝ) × (SubNodes (rt + 1) (n + 1) → ℝ)) :=
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).trans
        (sumArrowEquivProdArrow (SubNodes 0 rt) (SubNodes (rt + 1) (n + 1)) ℝ)
    have hΦ_mp : MeasurePreserving Φ volume volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
      have h2 : MeasurePreserving (sumArrowEquivProdArrow (SubNodes 0 rt)
          (SubNodes (rt + 1) (n + 1)) ℝ) volume (volume.prod volume) :=
        volume_preserving_sumArrowEquivProdArrow (SubNodes 0 rt) (SubNodes (rt + 1) (n + 1))
      exact h2.comp h1
    let g : ((SubNodes 0 rt → ℝ) × (SubNodes (rt + 1) (n + 1) → ℝ)) →
        ((SubNodes 0 rt → ℝ) × (SubNodes (rt + 1) (n + 1) → ℝ)) :=
      Prod.map (subTreeMap left) (subTreeMap right)
    have hg_meas : Measurable g := (measurable_subTreeMap left).prodMap (measurable_subTreeMap right)
    -- Step 1: Pushforward of `volume.restrict (0, 1)^n` with `subTreeJac` density along `wT`
    let subJac : (Fin n → ℝ) → ℝ≥0∞ := fun u ↦
      ENNReal.ofReal (∏ i : Fin n,
        (u i) ^ ((T0.subInterval (nonRootNat T0 i)).2 - (T0.subInterval (nonRootNat T0 i)).1 - 1))
    have hrt : T0.root (Nat.zero_lt_succ n) = rt := rfl
    have hΦ_apply_1 : ∀ (u : Fin n → ℝ) (j : SubNodes 0 rt),
        (Φ u).1 j = u (e.symm (Sum.inl j)) := fun u j ↦ by
      change (Equiv.piCongrLeft (fun _ ↦ ℝ) e u) (Sum.inl j) = _
      exact (Equiv.piCongrLeft_apply (fun _ ↦ ℝ) e u (Sum.inl j)).trans (by simp)
    have hΦ_apply_2 : ∀ (u : Fin n → ℝ) (j : SubNodes (rt + 1) (n + 1)),
        (Φ u).2 j = u (e.symm (Sum.inr j)) := fun u j ↦ by
      change (Equiv.piCongrLeft (fun _ ↦ ℝ) e u) (Sum.inr j) = _
      exact (Equiv.piCongrLeft_apply (fun _ ↦ ℝ) e u (Sum.inr j)).trans (by simp)
    have hΦ_symm : ∀ (p : (SubNodes 0 rt → ℝ) × (SubNodes (rt + 1) (n + 1) → ℝ)) (i : Fin n),
        Φ.symm p i = Sum.elim p.1 p.2 (e i) := fun p i ↦ by
      simp only [Φ, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply]
      exact Equiv.piCongrLeft_symm_apply (fun _ ↦ ℝ) e _ i
    have hwT_eq : wT n T0 = Φ.symm ∘ g ∘ Φ := by
      ext u i
      simp only [Function.comp_apply]
      rw [hΦ_symm]
      have hΦ_L : ∀ j : SubNodes 0 rt, (Φ u).1 j = extU T0 u j.1 := fun j ↦ by
        rw [hΦ_apply_1]
        have hnat : nonRootNat T0 (e.symm (Sum.inl j)) = j.1 := by
          unfold nonRootNat e nonRootEquiv
          simp [nonRootSumEquiv]
        rw [← hnat, extU_nonRootNat]
      have hΦ_R : ∀ j : SubNodes (rt + 1) (n + 1), (Φ u).2 j = extU T0 u j.1 := fun j ↦ by
        rw [hΦ_apply_2]
        have hnat : nonRootNat T0 (e.symm (Sum.inr j)) = j.1 := by
          unfold nonRootNat e nonRootEquiv
          simp [nonRootSumEquiv]
        rw [← hnat, extU_nonRootNat]
      unfold wT
      have hne_rt : nonRootNat T0 i ≠ rt := nonRootNat_ne_root T0 i
      have hlt_n : nonRootNat T0 i < n + 1 := nonRootNat_lt T0 i
      by_cases hlt : nonRootNat T0 i < rt
      · have hei : e i = Sum.inl ⟨nonRootNat T0 i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩⟩ := by
          have hlt' : (nonRootIndex T0 i).1.1 < T0.root (Nat.zero_lt_succ n) := hlt
          simp only [e, nonRootEquiv, nonRootSumEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
            hlt', ↓reduceDIte]
          rfl
        rw [hei]
        dsimp only [Sum.elim, g, Prod.map, subTreeMap]
        have hlt_l : 0 < rt := by omega
        rw [dif_pos hlt_l]
        have htw := IntervalBST.treeWeight_node_left hl hr left right (extU T0 u) (Nat.zero_le _) hlt
        change T0.treeWeight (Nat.zero_lt_succ n) (extU T0 u) (nonRootNat T0 i) = _
        rw [htw]
        have hroot_L : (Φ u).1 ⟨left.root hlt_l,
            Finset.mem_Ico.mpr ⟨left.root_ge hlt_l, left.root_lt hlt_l⟩⟩ =
            extU T0 u (left.root hlt_l) := hΦ_L _
        rw [hroot_L]
        congr 1
        unfold IntervalBST.treeWeight
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ico := (Finset.mem_filter.mp hj).1
        have hj_b := Finset.mem_Ico.mp hj_ico
        simp only [extendSub, hj_ico, ↓reduceDIte]
        exact (hΦ_L ⟨j, hj_ico⟩).symm
      · have hgt : rt + 1 ≤ nonRootNat T0 i := by omega
        have hei : e i = Sum.inr ⟨nonRootNat T0 i, Finset.mem_Ico.mpr ⟨hgt, hlt_n⟩⟩ := by
          have hnlt' : ¬ (nonRootIndex T0 i).1.1 < T0.root (Nat.zero_lt_succ n) := hlt
          simp only [e, nonRootEquiv, nonRootSumEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
            hnlt', ↓reduceDIte]
          rfl
        rw [hei]
        dsimp only [Sum.elim, g, Prod.map, subTreeMap]
        have hlt_r : rt + 1 < n + 1 := by omega
        rw [dif_pos hlt_r]
        have htw := IntervalBST.treeWeight_node_right hl hr left right (extU T0 u) hgt hlt_n
        change T0.treeWeight (Nat.zero_lt_succ n) (extU T0 u) (nonRootNat T0 i) = _
        rw [htw]
        have hroot_R : (Φ u).2 ⟨right.root hlt_r,
            Finset.mem_Ico.mpr ⟨right.root_ge hlt_r, right.root_lt hlt_r⟩⟩ =
            extU T0 u (right.root hlt_r) := hΦ_R _
        rw [hroot_R]
        congr 1
        unfold IntervalBST.treeWeight
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ico := (Finset.mem_filter.mp hj).1
        simp only [extendSub, hj_ico, ↓reduceDIte]
        exact (hΦ_R ⟨j, hj_ico⟩).symm
    let Wreg : Set (Fin n → ℝ) := Φ ⁻¹' (subTreeRegion left ×ˢ subTreeRegion right)
    have hWreg_meas : MeasurableSet Wreg :=
      Φ.measurable ((measurableSet_subTreeRegion left).prod (measurableSet_subTreeRegion right))
    have hsubJac_eq : ∀ u ∈ Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1),
        subJac u = subTreeJac left (Φ u).1 * subTreeJac right (Φ u).2 := by
      intro u hu
      have hbox : Φ u ∈ subBox 0 rt ×ˢ subBox (rt + 1) (n + 1) := by
        refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩
        · rw [hΦ_apply_1]; exact hu _ trivial
        · rw [hΦ_apply_2]; exact hu _ trivial
      have h1 : subJac u = ∏ i : Fin n,
          ENNReal.ofReal ((u i) ^ ((T0.subInterval (nonRootNat T0 i)).2 -
            (T0.subInterval (nonRootNat T0 i)).1 - 1)) := by
        dsimp [subJac]
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (hu i trivial).1.le _]
      rw [h1, ← e.symm.prod_comp, Fintype.prod_sum_type]
      unfold subTreeJac
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj := Finset.mem_Ico.mp j.2
        have hu1 : u (e.symm (Sum.inl j)) = (Φ u).1 j := (hΦ_apply_1 u j).symm
        have hnat : nonRootNat T0 (e.symm (Sum.inl j)) = j.1 := by
          unfold nonRootNat e nonRootEquiv; simp [nonRootSumEquiv]
        rw [hu1, hnat]
        have hsub : T0.subInterval j.1 = left.subInterval j.1 := by
          have hj2 : j.1 < rt := hj.2
          dsimp only [T0, IntervalBST.subInterval]; rw [if_pos hj2]
        rw [hsub]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj := Finset.mem_Ico.mp j.2
        have hu2 : u (e.symm (Sum.inr j)) = (Φ u).2 j := (hΦ_apply_2 u j).symm
        have hnat : nonRootNat T0 (e.symm (Sum.inr j)) = j.1 := by
          unfold nonRootNat e nonRootEquiv; simp [nonRootSumEquiv]
        rw [hu2, hnat]
        have hnot1 : ¬ j.1 < rt := by omega
        have hnot2 : j.1 ≠ rt := by omega
        have hsub : T0.subInterval j.1 = right.subInterval j.1 := by
          dsimp only [T0, IntervalBST.subInterval]; rw [if_neg hnot1, if_neg hnot2]
        rw [hsub]
    have hmap_wT : Measure.map (wT n T0)
        ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))).withDensity subJac) =
        volume.restrict Wreg := by
      have hbox_pre : Φ ⁻¹' (subBox 0 rt ×ˢ subBox (rt + 1) (n + 1)) =
          Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_prod, subBox, Set.mem_univ_pi]
        constructor
        · rintro ⟨hL, hR⟩ i
          cases hi : e i with
          | inl j =>
            have h1 : (Φ u).1 j = u i := by
              rw [show (Φ u).1 j = u (e.symm (Sum.inl j)) from hΦ_apply_1 u j, ← hi,
                Equiv.symm_apply_apply]
            rw [← h1]; exact hL j
          | inr j =>
            have h1 : (Φ u).2 j = u i := by
              rw [show (Φ u).2 j = u (e.symm (Sum.inr j)) from hΦ_apply_2 u j, ← hi,
                Equiv.symm_apply_apply]
            rw [← h1]; exact hR j
        · intro hu
          refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
          · rw [hΦ_apply_1]; exact hu _
          · rw [hΦ_apply_2]; exact hu _
      have hmeas_subJac : Measurable subJac :=
        ENNReal.measurable_ofReal.comp
          (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const _)
      have hΦ_push : Measure.map Φ
          ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))).withDensity subJac) =
          ((volume.restrict (subBox 0 rt)).withDensity (subTreeJac left)).prod
            ((volume.restrict (subBox (rt + 1) (n + 1))).withDensity (subTreeJac right)) := by
        have hres : Measure.map Φ (volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))) =
            (volume.restrict (subBox 0 rt)).prod (volume.restrict (subBox (rt + 1) (n + 1))) := by
          rw [Measure.prod_restrict]
          ext s hs
          rw [Measure.map_apply Φ.measurable hs, Measure.restrict_apply (Φ.measurable hs),
            Measure.restrict_apply hs, ← hbox_pre, ← Set.preimage_inter]
          exact hΦ_mp.measure_preimage
            (hs.inter ((measurableSet_subBox 0 rt).prod (measurableSet_subBox (rt + 1) (n + 1)))).nullMeasurableSet
        have hsub_eq : subJac = (subJac ∘ Φ.symm) ∘ Φ := by ext u; simp
        rw [hsub_eq, map_withDensity_equiv Φ ⟨Φ.measurable, hres⟩ (hmeas_subJac.comp Φ.symm.measurable)]
        rw [prod_withDensity (measurable_subTreeJac left) (measurable_subTreeJac right)]
        refine withDensity_congr_ae ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem ((measurableSet_subBox 0 rt).prod (measurableSet_subBox (rt + 1) (n + 1)))]
          with p hp
        have hu_mem : Φ.symm p ∈ Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
          rw [← hbox_pre]; simpa [Set.mem_preimage] using hp
        simpa using hsubJac_eq (Φ.symm p) hu_mem
      have hg_push : Measure.map g (Measure.map Φ
          ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))).withDensity subJac)) =
          volume.restrict (subTreeRegion left ×ˢ subTreeRegion right) := by
        rw [hΦ_push]
        have h1 : Measure.map g
            (((volume.restrict (subBox 0 rt)).withDensity (subTreeJac left)).prod
              ((volume.restrict (subBox (rt + 1) (n + 1))).withDensity (subTreeJac right))) =
            (Measure.map (subTreeMap left)
              ((volume.restrict (subBox 0 rt)).withDensity (subTreeJac left))).prod
            (Measure.map (subTreeMap right)
              ((volume.restrict (subBox (rt + 1) (n + 1))).withDensity (subTreeJac right))) :=
          (Measure.map_prod_map _ _ (measurable_subTreeMap left) (measurable_subTreeMap right)).symm
        rw [h1, map_subTreeMap_eq_restrict_subTreeRegion left,
          map_subTreeMap_eq_restrict_subTreeRegion right, Measure.prod_restrict,
          ← Measure.volume_eq_prod]
      rw [hwT_eq, ← Measure.map_map Φ.symm.measurable (hg_meas.comp Φ.measurable),
        ← Measure.map_map hg_meas Φ.measurable, hg_push]
      ext s hs
      rw [Measure.map_apply Φ.symm.measurable hs,
        Measure.restrict_apply (Φ.symm.measurable hs), Measure.restrict_apply hs]
      have hpre : Φ.symm ⁻¹' s ∩ (subTreeRegion left ×ˢ subTreeRegion right) =
          Φ.symm ⁻¹' (s ∩ Wreg) := by
        ext p; simp [Wreg]
      rw [hpre]
      exact hΦ_mp.symm.measure_preimage (hs.inter hWreg_meas).nullMeasurableSet
    -- Step 2: Incorporate `(weightSum n T0 u)^{-(n+1)}` and push forward along `shear_m ∘ projMap`
    let projDen : (Fin n → ℝ) → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal ((1 + ∑ i : Fin n, w i) ^ (-(n + 1 : ℝ)))
    have hprojDen_meas : Measurable projDen :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).pow_const _)
    have hdens_eq :
        ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))).withDensity
          (fun u ↦ ENNReal.ofReal (treeChartJacReal n T0 u))) =
        ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))).withDensity subJac).withDensity
          (fun u ↦ projDen (wT n T0 u)) := by
      have hmeas_subJac' : Measurable subJac :=
        ENNReal.measurable_ofReal.comp
          (Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const _)
      rw [← withDensity_mul _ hmeas_subJac'
        (show Measurable (fun u ↦ projDen (wT n T0 u)) from hprojDen_meas.comp (measurable_wT n T0))]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with u hu
      dsimp only [Pi.mul_apply, subJac, projDen, treeChartJacReal]
      rw [weightSum_eq_one_add_sum_wT,
        mul_comm ((1 + ∑ i : Fin n, wT n T0 u i) ^ (-(n + 1 : ℝ))),
        ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hu i trivial).1.le _)]
    have hmap_wT_proj : Measure.map (wT n T0)
        ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))).withDensity
          (fun u ↦ ENNReal.ofReal (treeChartJacReal n T0 u))) =
        (volume.restrict Wreg).withDensity projDen := by
      rw [hdens_eq, ← hmap_wT]
      ext s hs
      rw [Measure.map_apply (measurable_wT n T0) hs,
        withDensity_apply _ (measurable_wT n T0 hs),
        withDensity_apply _ hs]
      rw [setLIntegral_map hs hprojDen_meas (measurable_wT n T0)]
    have hWreg_eq : Wreg = Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)) ∩
        (fun w ↦ shear_m n ⟨rt, hr⟩ (projMap n w)) ⁻¹' (gapSimplexRegion n T0) := by
      ext w
      simp only [Wreg, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_univ_pi,
        Set.mem_Ioi, gapSimplexRegion, Set.mem_setOf_eq, subTreeRegion]
      have hcoord : ∀ (j : ℕ) (hj : j < n + 1) (hne : j ≠ rt),
          (if hlt : j < rt then (Φ w).1 ⟨j, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩⟩
           else (Φ w).2 ⟨j, Finset.mem_Ico.mpr ⟨by omega, hj⟩⟩) =
          w ((nonRootIndex T0).symm ⟨⟨j, hj⟩, hne⟩) := fun j hj hne ↦ by
        by_cases hlt : j < rt
        · simp only [hlt, ↓reduceDIte]
          rw [hΦ_apply_1]; congr 1
        · simp only [hlt, ↓reduceDIte]
          rw [hΦ_apply_2]; congr 1
      have hΔ_val : ∀ (hw : ∀ i, 0 < w i) (k : Fin (n + 1)),
          Δ_full (shear_m n ⟨rt, hr⟩ (projMap n w)) k =
            (if hne : k.1 ≠ rt then w ((nonRootIndex T0).symm ⟨k, hne⟩) else 1) /
              (1 + ∑ i : Fin n, w i) := fun hw k ↦ by
        rw [Δ_full_shear_m]
        by_cases hkr : k = ⟨rt, hr⟩
        · subst hkr
          rw [Equiv.swap_apply_left, dif_neg (not_not.mpr rfl)]
          unfold Δ_full; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
          have hsum : ∑ i : Fin n, projMap n w i = (∑ i : Fin n, w i) / (1 + ∑ i : Fin n, w i) := by
            unfold projMap; rw [Finset.sum_div]
          rw [hsum]
          have hpos : 0 < 1 + ∑ i : Fin n, w i := by
            have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hw i).le; linarith
          field_simp [hpos.ne']; ring
        · have hne : k.1 ≠ rt := fun h ↦ hkr (Fin.ext h)
          rw [dif_pos hne]
          let i := (nonRootIndex T0).symm ⟨k, hne⟩
          have hi : Equiv.swap ⟨rt, hr⟩ (Fin.last n) k = i.castSucc := by
            have h1 : nonRootIndex T0 i = ⟨k, hne⟩ := Equiv.apply_symm_apply _ _
            have h2 : Equiv.swap ⟨rt, hr⟩ (Fin.last n) i.castSucc = k := congrArg Subtype.val h1
            rw [← h2, Equiv.swap_apply_self]
          rw [hi]; unfold Δ_full; simp only [Fin.val_castSucc, i.2, ↓reduceDIte]; rfl
      have hinReg_scale : ∀ {l r : ℕ} (T' : IntervalBST l r) {c : ℝ} (hc : 0 < c) {v₁ v₂ : ℕ → ℝ},
          (∀ k, l ≤ k → k < r → v₂ k = v₁ k / c) → (T'.inRegion v₁ ↔ T'.inRegion v₂) := by
        intro l r T' c hc v₁ v₂ hsc
        induction T' with
        | empty _ => simp [IntervalBST.inRegion]
        | @node l r rt' hl' hr' L R ihL ihR =>
          simp only [IntervalBST.inRegion]
          constructor
          · rintro ⟨hmax, hL, hR⟩
            refine ⟨fun k hk1 hk2 hkne ↦ ?_,
              (ihL fun k h1 h2 ↦ hsc k h1 (by omega)).mp hL,
              (ihR fun k h1 h2 ↦ hsc k (by omega) h2).mp hR⟩
            rw [hsc k hk1 hk2, hsc rt' hl' hr']
            exact div_lt_div_of_pos_right (hmax k hk1 hk2 hkne) hc
          · rintro ⟨hmax, hL, hR⟩
            refine ⟨fun k hk1 hk2 hkne ↦ ?_,
              (ihL fun k h1 h2 ↦ hsc k h1 (by omega)).mpr hL,
              (ihR fun k h1 h2 ↦ hsc k (by omega) h2).mpr hR⟩
            have := hmax k hk1 hk2 hkne
            rw [hsc k hk1 hk2, hsc rt' hl' hr'] at this
            exact (div_lt_div_iff_of_pos_right hc).mp this
      have hshear_mem : ∀ {Δ : Fin n → ℝ}, Δ ∈ gapSimplex n →
          shear_m n ⟨rt, hr⟩ Δ ∈ gapSimplex n := fun {Δ} hΔ ↦ by
        refine ⟨fun i ↦ ?_, ?_⟩
        · have h1 : shear_m n ⟨rt, hr⟩ Δ i = Δ_full (shear_m n ⟨rt, hr⟩ Δ) i.castSucc := by
            unfold Δ_full; simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
          rw [h1, Δ_full_shear_m]; exact Δ_full_pos hΔ _
        · have h1 : 1 - ∑ i : Fin n, shear_m n ⟨rt, hr⟩ Δ i =
              Δ_full (shear_m n ⟨rt, hr⟩ Δ) (Fin.last n) := by
            unfold Δ_full; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
          rw [Δ_full_shear_m] at h1
          have hpos := Δ_full_pos hΔ (Equiv.swap ⟨rt, hr⟩ (Fin.last n) (Fin.last n))
          linarith
      constructor
      · rintro ⟨⟨hL_mem, hL_reg⟩, ⟨hR_mem, hR_reg⟩⟩
        have hw_Ioo : ∀ i : Fin n, 0 < w i ∧ w i < 1 := fun i ↦ by
          have hlt := nonRootNat_lt T0 i
          have hne := nonRootNat_ne_root T0 i
          have hc := hcoord (nonRootNat T0 i) hlt hne
          have hsym : (nonRootIndex T0).symm ⟨⟨nonRootNat T0 i, hlt⟩, hne⟩ = i := by
            have : (⟨⟨nonRootNat T0 i, hlt⟩, hne⟩ :
                {k : Fin (n + 1) // k.1 ≠ T0.root (Nat.zero_lt_succ n)}) = nonRootIndex T0 i := by
              ext; rfl
            rw [this, Equiv.symm_apply_apply]
          rw [hsym] at hc
          by_cases h1 : nonRootNat T0 i < rt
          · rw [dif_pos h1] at hc; rw [← hc]; exact hL_mem _
          · rw [dif_neg h1] at hc; rw [← hc]; exact hR_mem _
        have hw_pos : ∀ i, 0 < w i := fun i ↦ (hw_Ioo i).1
        have hS_pos : 0 < 1 + ∑ i : Fin n, w i := by
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hw_pos i).le; linarith
        refine ⟨hw_pos, hshear_mem (projMap_mem_gapSimplex hw_pos), ?_, ?_, ?_⟩
        · intro k _ hk hkne
          dsimp only
          rw [dif_pos hk, dif_pos hr, hΔ_val hw_pos ⟨k, hk⟩, hΔ_val hw_pos ⟨rt, hr⟩,
            dif_pos hkne, dif_neg (not_not.mpr rfl)]
          exact div_lt_div_of_pos_right (hw_Ioo _).2 hS_pos
        · refine (hinReg_scale left hS_pos fun k hk1 hk2 ↦ ?_).mp hL_reg
          have hk_lt : k < n + 1 := by omega
          have hk_ne : k ≠ rt := by omega
          rw [dif_pos hk_lt, hΔ_val hw_pos ⟨k, hk_lt⟩, dif_pos hk_ne]
          have hc := hcoord k hk_lt hk_ne
          rw [dif_pos hk2] at hc
          simp only [extendSub, Finset.mem_Ico.mpr ⟨hk1, hk2⟩, ↓reduceDIte, hc]
        · refine (hinReg_scale right hS_pos fun k hk1 hk2 ↦ ?_).mp hR_reg
          have hk_ne : k ≠ rt := by omega
          have hk_nlt : ¬ k < rt := by omega
          rw [dif_pos hk2, hΔ_val hw_pos ⟨k, hk2⟩, dif_pos hk_ne]
          have hc := hcoord k hk2 hk_ne
          rw [dif_neg hk_nlt] at hc
          simp only [extendSub, Finset.mem_Ico.mpr ⟨hk1, hk2⟩, ↓reduceDIte, hc]
      · rintro ⟨hw_pos, _, hmax, hL_reg, hR_reg⟩
        have hS_pos : 0 < 1 + ∑ i : Fin n, w i := by
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hw_pos i).le; linarith
        have hw_lt1 : ∀ i : Fin n, w i < 1 := fun i ↦ by
          have hlt := nonRootNat_lt T0 i
          have hne : nonRootNat T0 i ≠ rt := nonRootNat_ne_root T0 i
          have hm := hmax (nonRootNat T0 i) (Nat.zero_le _) hlt hne
          dsimp only at hm
          rw [dif_pos hlt, dif_pos hr, hΔ_val hw_pos ⟨nonRootNat T0 i, hlt⟩,
            hΔ_val hw_pos ⟨rt, hr⟩, dif_pos hne, dif_neg (not_not.mpr rfl)] at hm
          have hsym : (nonRootIndex T0).symm ⟨⟨nonRootNat T0 i, hlt⟩, hne⟩ = i := by
            have : (⟨⟨nonRootNat T0 i, hlt⟩, hne⟩ :
                {k : Fin (n + 1) // k.1 ≠ T0.root (Nat.zero_lt_succ n)}) = nonRootIndex T0 i := by
              ext; rfl
            rw [this, Equiv.symm_apply_apply]
          rw [hsym] at hm
          exact (div_lt_div_iff_of_pos_right hS_pos).mp hm
        refine ⟨⟨fun j ↦ ?_, ?_⟩, ⟨fun j ↦ ?_, ?_⟩⟩
        · have hj := Finset.mem_Ico.mp j.2
          have hc := hcoord j.1 (by omega) (by omega)
          rw [dif_pos hj.2] at hc; rw [hc]; exact ⟨hw_pos _, hw_lt1 _⟩
        · refine (hinReg_scale left hS_pos fun k hk1 hk2 ↦ ?_).mpr hL_reg
          have hk_lt : k < n + 1 := by omega
          have hk_ne : k ≠ rt := by omega
          rw [dif_pos hk_lt, hΔ_val hw_pos ⟨k, hk_lt⟩, dif_pos hk_ne]
          have hc := hcoord k hk_lt hk_ne
          rw [dif_pos hk2] at hc
          simp only [extendSub, Finset.mem_Ico.mpr ⟨hk1, hk2⟩, ↓reduceDIte, hc]
        · have hj := Finset.mem_Ico.mp j.2
          have hc := hcoord j.1 hj.2 (by omega)
          have hnot : ¬ j.1 < rt := by omega
          rw [dif_neg hnot] at hc; rw [hc]; exact ⟨hw_pos _, hw_lt1 _⟩
        · refine (hinReg_scale right hS_pos fun k hk1 hk2 ↦ ?_).mpr hR_reg
          have hk_ne : k ≠ rt := by omega
          have hk_nlt : ¬ k < rt := by omega
          rw [dif_pos hk2, hΔ_val hw_pos ⟨k, hk2⟩, dif_pos hk_ne]
          have hc := hcoord k hk2 hk_ne
          rw [dif_neg hk_nlt] at hc
          simp only [extendSub, Finset.mem_Ico.mpr ⟨hk1, hk2⟩, ↓reduceDIte, hc]
    -- Final pushforward along `shear_m ∘ projMap`
    let ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun w ↦ shear_m n ⟨rt, hr⟩ (projMap n w)
    have hψ_meas : Measurable ψ := (shear_m n ⟨rt, hr⟩).measurable.comp (measurable_projMap n)
    have hchart_eq : treeChart n T0 = ψ ∘ wT n T0 := rfl
    rw [hchart_eq, ← Measure.map_map hψ_meas (measurable_wT n T0), hmap_wT_proj]
    have h1 : (volume.restrict Wreg).withDensity projDen =
        ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)))).withDensity projDen).restrict
          (ψ ⁻¹' gapSimplexRegion n T0) := by
      rw [hWreg_eq, Set.inter_comm,
        ← Measure.restrict_restrict (hψ_meas (measurableSet_gapSimplexRegion n T0)),
        restrict_withDensity (hψ_meas (measurableSet_gapSimplexRegion n T0))]
    rw [h1]
    have hmap_ψ : Measure.map ψ
        ((volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)))).withDensity projDen) =
        volume.restrict (gapSimplex n) := by
      have hprojDen_congr :
          (volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)))).withDensity projDen =
          (volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)))).withDensity
            (fun w ↦ ENNReal.ofReal ((1 + ∑ i : Fin n, w i)⁻¹ ^ (n + 1))) := by
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with w hw
        dsimp only [projDen]
        congr 1
        have hpos : 0 < 1 + ∑ i : Fin n, w i := by
          have : 0 ≤ ∑ i : Fin n, w i := Finset.sum_nonneg fun i _ ↦ (hw i trivial).le
          linarith
        rw [show (-(n + 1 : ℝ)) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow]
      rw [hprojDen_congr]
      change Measure.map ((shear_m n ⟨rt, hr⟩) ∘ projMap n) _ = _
      rw [← Measure.map_map (shear_m n ⟨rt, hr⟩).measurable (measurable_projMap n),
        map_projMap_eq_restrict_gapSimplex n]
      ext s hs
      rw [Measure.map_apply (shear_m n ⟨rt, hr⟩).measurable hs,
        Measure.restrict_apply ((shear_m n ⟨rt, hr⟩).measurable hs),
        Measure.restrict_apply hs]
      have hpre_simp : (shear_m n ⟨rt, hr⟩) ⁻¹' (gapSimplex n) = gapSimplex n := by
        ext Δ
        simp only [Set.mem_preimage]
        have hmem : ∀ Δ'', Δ'' ∈ gapSimplex n ↔ ∀ k : Fin (n + 1), 0 < Δ_full Δ'' k := fun Δ'' ↦ by
          constructor
          · exact fun h k ↦ Δ_full_pos h k
          · intro h
            refine ⟨fun i ↦ ?_, ?_⟩
            · have := h i.castSucc; unfold Δ_full at this; simp only [Fin.val_castSucc, i.2, ↓reduceDIte] at this; exact this
            · have := h (Fin.last n); unfold Δ_full at this; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at this; linarith
        rw [hmem, hmem]
        constructor
        · intro h k
          have := h (Equiv.swap ⟨rt, hr⟩ (Fin.last n) k)
          rw [Δ_full_shear_m, Equiv.swap_apply_self] at this; exact this
        · intro h k; rw [Δ_full_shear_m]; exact h _
      conv_lhs => rw [← hpre_simp, ← Set.preimage_inter]
      exact (shear_m_measurePreserving n ⟨rt, hr⟩).measure_preimage
        (hs.inter (measurableSet_gapSimplex n)).nullMeasurableSet
    ext s hs
    rw [Measure.map_apply hψ_meas hs,
      Measure.restrict_apply (hψ_meas hs),
      Measure.restrict_apply hs,
      ← Set.preimage_inter,
      ← Measure.map_apply hψ_meas (hs.inter (measurableSet_gapSimplexRegion n T0)),
      hmap_ψ,
      Measure.restrict_apply (hs.inter (measurableSet_gapSimplexRegion n T0))]
    congr 1
    have hsub : gapSimplexRegion n T0 ∩ gapSimplex n = gapSimplexRegion n T0 :=
      Set.inter_eq_left.mpr fun _ h ↦ h.1
    rw [Set.inter_assoc, hsub]

private lemma inRegion_unique :
    ∀ {l r : ℕ} (T₁ T₂ : IntervalBST l r) {v : ℕ → ℝ},
      T₁.inRegion v → T₂.inRegion v → T₁ = T₂
  | _, _, .empty _, .empty _, _, _, _ => rfl
  | _, _, .empty _, .node _ hl hr _ _, _, _, _ => by omega
  | _, _, .node _ hl hr _ _, .empty _, _, _, _ => by omega
  | _, _, .node rt₁ hl₁ hr₁ L₁ R₁, .node rt₂ hl₂ hr₂ L₂ R₂, v, h₁, h₂ => by
    simp only [IntervalBST.inRegion] at h₁ h₂
    rcases h₁ with ⟨hmax₁, hL₁, hR₁⟩
    rcases h₂ with ⟨hmax₂, hL₂, hR₂⟩
    have hrt : rt₁ = rt₂ := by
      by_contra hne
      have h1 : v rt₂ < v rt₁ := hmax₁ rt₂ hl₂ hr₂ (Ne.symm hne)
      have h2 : v rt₁ < v rt₂ := hmax₂ rt₁ hl₁ hr₁ hne
      linarith
    subst hrt
    have hL := inRegion_unique L₁ L₂ hL₁ hL₂
    have hR := inRegion_unique R₁ R₂ hR₁ hR₂
    subst hL; subst hR; rfl

/-- The `gapSimplexRegion n T` are pairwise disjoint for distinct `T : IntervalBST 0 (n + 1)`. -/
lemma pairwise_disjoint_gapSimplexRegion (n : ℕ) :
    Pairwise (Disjoint on gapSimplexRegion n) := by
  intro T₁ T₂ hne
  change Disjoint (gapSimplexRegion n T₁) (gapSimplexRegion n T₂)
  rw [Set.disjoint_left]
  intro Δ h1 h2
  exact hne (inRegion_unique T₁ T₂ h1.2 h2.2)

/-- `gapSimplex n` is covered a.e. by the finite disjoint union `⋃ T, gapSimplexRegion n T`. -/
lemma gapSimplex_ae_eq_iUnion_regions (n : ℕ) :
    (gapSimplex n : Set (Fin n → ℝ)) =ᵐ[volume]
      ⋃ T : IntervalBST 0 (n + 1), gapSimplexRegion n T := by
  let Diag : Set (Fin n → ℝ) :=
    ⋃ k₁ : Fin (n + 1), ⋃ k₂ : Fin (n + 1), ⋃ (_ : k₁ ≠ k₂), {Δ | Δ_full Δ k₁ = Δ_full Δ k₂}
  have hDiag : volume Diag = 0 :=
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hne ↦
      measure_Δ_full_eq_zero hne
  have hsub1 : (⋃ T : IntervalBST 0 (n + 1), gapSimplexRegion n T) ⊆ gapSimplex n :=
    Set.iUnion_subset fun _ _ h ↦ h.1
  have hsub2 : gapSimplex n \ (⋃ T : IntervalBST 0 (n + 1), gapSimplexRegion n T) ⊆ Diag := by
    intro Δ ⟨hΔ, hnot⟩
    by_contra hnotD
    have hinj : ∀ a b, 0 ≤ a → a < n + 1 → 0 ≤ b → b < n + 1 →
        (if hk : a < n + 1 then Δ_full Δ ⟨a, hk⟩ else 0) =
        (if hk : b < n + 1 then Δ_full Δ ⟨b, hk⟩ else 0) → a = b := by
      intro a b _ ha _ hb heq
      rw [dif_pos ha, dif_pos hb] at heq
      by_contra hne
      exact hnotD (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Set.mem_iUnion.mpr ⟨⟨b, hb⟩,
        Set.mem_iUnion.mpr ⟨fun h ↦ hne (congrArg Fin.val h), heq⟩⟩⟩)
    obtain ⟨T, hT, _⟩ := IntervalBST.existsUnique_inRegion (Nat.zero_le (n + 1)) hinj
    exact hnot (Set.mem_iUnion.mpr ⟨T, hΔ, hT⟩)
  exact ae_eq_set.mpr
    ⟨measure_mono_null hsub2 hDiag,
     by rw [Set.diff_eq_empty.mpr hsub1]; simp⟩

end TreeChart

/-! ### Part 2: Smoothness & Positivity of Monomialized Remainder Factors on `mellinBox n δ` -/

section MonomialSmoothness

/-- Explicit radius `δ_n = (2^(n + 1) * (n + 2))⁻¹ > 0` on which every remainder polynomial
`Q_{a,b}(u) = ∑_{k ∈ [a, b)} ∏_{j ∈ I_T(m*) \ {m*}, k ∈ I_T(j)} u_j` is strictly positive. -/
noncomputable def bstDelta (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (n + 1) * (n + 2 : ℝ))⁻¹

lemma bstDelta_pos (n : ℕ) : 0 < bstDelta n := by
  unfold bstDelta; positivity

lemma bstDelta_le_one (n : ℕ) : bstDelta n ≤ 1 := by
  unfold bstDelta
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    nlinarith
  exact inv_le_one_of_one_le₀ h1

/-- Remainder polynomial `Q_{a,b}(T, u)` for an interval `[a, b) ⊆ [0, n + 1)`. -/
noncomputable def intervalRem {n : ℕ} (T : IntervalBST 0 (n + 1)) (a b : ℕ) (u : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico a b,
    ∏ j ∈ (Finset.Ico (T.subInterval (T.lca a b)).1 (T.subInterval (T.lca a b)).2).filter
      (fun j ↦ j ≠ T.lca a b ∧ T.isAnc j k), extU T u j

lemma intervalRem_pos_on_mellinBox {n : ℕ} (T : IntervalBST 0 (n + 1)) {a b : ℕ}
    (hab : a < b) (hbr : b ≤ n + 1) {u : Fin n → ℝ} (hu : u ∈ mellinBox n (bstDelta n)) :
    0 < intervalRem T a b u := by
  unfold intervalRem
  have hm_mem : T.lca a b ∈ Finset.Ico a b :=
    Finset.mem_Ico.mpr (T.lca_mem (Nat.zero_le a) hab hbr)
  rw [← Finset.add_sum_erase _ _ hm_mem]
  have hm_term : (∏ j ∈ (Finset.Ico (T.subInterval (T.lca a b)).1 (T.subInterval (T.lca a b)).2).filter
      (fun j ↦ j ≠ T.lca a b ∧ T.isAnc j (T.lca a b)), extU T u j) = 1 := by
    have hempty : ((Finset.Ico (T.subInterval (T.lca a b)).1 (T.subInterval (T.lca a b)).2).filter
        (fun j ↦ j ≠ T.lca a b ∧ T.isAnc j (T.lca a b))) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
      intro hj hne hanc
      have hbm := T.subInterval_bounds (Nat.zero_le _) ((T.lca_mem (Nat.zero_le a) hab hbr).2.trans_le hbr)
      exact hne (T.isAnc_antisymm (by omega) (by omega) (Nat.zero_le _)
        ((T.lca_mem (Nat.zero_le a) hab hbr).2.trans_le hbr) hanc hj)
    rw [hempty, Finset.prod_empty]
  rw [hm_term]
  have hterm_ge : ∀ k ∈ (Finset.Ico a b).erase (T.lca a b),
      -(bstDelta n * (2 : ℝ) ^ n) ≤
        ∏ j ∈ (Finset.Ico (T.subInterval (T.lca a b)).1 (T.subInterval (T.lca a b)).2).filter
          (fun j ↦ j ≠ T.lca a b ∧ T.isAnc j k), extU T u j := by
    intro k hk
    set S := (Finset.Ico (T.subInterval (T.lca a b)).1 (T.subInterval (T.lca a b)).2).filter
      (fun j ↦ j ≠ T.lca a b ∧ T.isAnc j k)
    have hS_lt : ∀ j ∈ S, j < n + 1 := fun j hj ↦ by
      have hbm := T.subInterval_bounds (Nat.zero_le _) ((T.lca_mem (Nat.zero_le a) hab hbr).2.trans_le hbr)
      have hj' := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      omega
    have hS_card : S.card ≤ n := by
      have hsub : S ⊆ (Finset.Ico 0 (n + 1)).erase (T.lca a b) := fun j hj ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1,
          Finset.mem_Ico.mpr ⟨Nat.zero_le _, hS_lt j hj⟩⟩
      have hm_in : T.lca a b ∈ Finset.Ico 0 (n + 1) :=
        Finset.mem_Ico.mpr ⟨Nat.zero_le _, (T.lca_mem (Nat.zero_le a) hab hbr).2.trans_le hbr⟩
      calc S.card ≤ ((Finset.Ico 0 (n + 1)).erase (T.lca a b)).card := Finset.card_le_card hsub
        _ = (Finset.Ico 0 (n + 1)).card - 1 := Finset.card_erase_of_mem hm_in
        _ = n := by simp
    have hval_bnd : ∀ j ∈ S, -(bstDelta n) < extU T u j ∧ extU T u j < 1 + bstDelta n := fun j hj ↦ by
      unfold extU; rw [dif_pos (hS_lt j hj)]
      split_ifs with hne
      · exact hu _ trivial
      · exact ⟨by linarith [bstDelta_pos n], by linarith [bstDelta_pos n]⟩
    by_cases hall : ∀ j ∈ S, 0 ≤ extU T u j
    · have h0 : 0 ≤ ∏ j ∈ S, extU T u j := Finset.prod_nonneg hall
      have h1 : 0 ≤ bstDelta n * (2 : ℝ) ^ n := mul_nonneg (bstDelta_pos n).le (by positivity)
      linarith
    · push Not at hall
      obtain ⟨j₀, hj₀, hneg⟩ := hall
      have hj₀_abs : |extU T u j₀| ≤ bstDelta n := by
        rw [abs_of_neg hneg]; linarith [(hval_bnd j₀ hj₀).1]
      have hother : ∀ j ∈ S.erase j₀, |extU T u j| ≤ 2 := fun j hj ↦ by
        have hb := hval_bnd j (Finset.mem_of_mem_erase hj)
        rw [abs_le]
        constructor <;> linarith [bstDelta_le_one n]
      have habs : |∏ j ∈ S, extU T u j| ≤ bstDelta n * (2 : ℝ) ^ n := by
        rw [← Finset.mul_prod_erase _ _ hj₀, abs_mul, Finset.abs_prod]
        have hprod : ∏ j ∈ S.erase j₀, |extU T u j| ≤ (2 : ℝ) ^ (S.erase j₀).card := by
          have hgen : ∀ (A : Finset ℕ), (∀ j ∈ A, |extU T u j| ≤ 2) →
              ∏ j ∈ A, |extU T u j| ≤ (2 : ℝ) ^ A.card := by
            intro A
            refine Finset.induction_on A (by simp) fun a s ha ih hle ↦ ?_
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hle a (Finset.mem_insert_self a s))
              (ih fun j hj ↦ hle j (Finset.mem_insert_of_mem hj))
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
          exact hgen (S.erase j₀) hother
        have hpow : (2 : ℝ) ^ (S.erase j₀).card ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) ((Finset.card_erase_le).trans hS_card)
        exact mul_le_mul hj₀_abs (hprod.trans hpow) (by positivity) (bstDelta_pos n).le
      linarith [(abs_le.mp habs).1]
  have hsum_ge : -((n : ℝ) * (bstDelta n * (2 : ℝ) ^ n)) ≤
      ∑ k ∈ (Finset.Ico a b).erase (T.lca a b),
        ∏ j ∈ (Finset.Ico (T.subInterval (T.lca a b)).1 (T.subInterval (T.lca a b)).2).filter
          (fun j ↦ j ≠ T.lca a b ∧ T.isAnc j k), extU T u j := by
    have hcard : ((Finset.Ico a b).erase (T.lca a b)).card ≤ n := by
      have h1 : (Finset.Ico a b).card ≤ n + 1 := by simp; omega
      rw [Finset.card_erase_of_mem hm_mem]; omega
    calc -((n : ℝ) * (bstDelta n * (2 : ℝ) ^ n))
        ≤ -((((Finset.Ico a b).erase (T.lca a b)).card : ℝ) * (bstDelta n * (2 : ℝ) ^ n)) := by
          have : (((Finset.Ico a b).erase (T.lca a b)).card : ℝ) ≤ n := by exact_mod_cast hcard
          have hpos : 0 ≤ bstDelta n * (2 : ℝ) ^ n := mul_nonneg (bstDelta_pos n).le (by positivity)
          nlinarith
      _ = ∑ _k ∈ (Finset.Ico a b).erase (T.lca a b), -(bstDelta n * (2 : ℝ) ^ n) := by simp
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  have hsmall : (n : ℝ) * (bstDelta n * (2 : ℝ) ^ n) < 1 := by
    unfold bstDelta
    have hden_pos : 0 < (2 : ℝ) ^ (n + 1) * (n + 2 : ℝ) := by positivity
    rw [show (n : ℝ) * (((2 : ℝ) ^ (n + 1) * (n + 2 : ℝ))⁻¹ * (2 : ℝ) ^ n) =
        ((n : ℝ) * (2 : ℝ) ^ n) / ((2 : ℝ) ^ (n + 1) * (n + 2 : ℝ)) by ring]
    rw [div_lt_one hden_pos]
    rw [pow_succ]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  linarith

lemma contDiffOn_intervalRem {n : ℕ} (T : IntervalBST 0 (n + 1)) (a b : ℕ) :
    ContDiffOn ℝ ⊤ (intervalRem T a b) (mellinBox n (bstDelta n)) := by
  unfold intervalRem
  refine ContDiffOn.sum fun k _ ↦ ?_
  have hprod : ∀ s : Finset ℕ,
      ContDiffOn ℝ ⊤ (fun u ↦ ∏ j ∈ s, extU T u j) (mellinBox n (bstDelta n)) := fun s ↦ by
    refine Finset.induction_on s (by simpa using contDiffOn_const) fun j s hj ih ↦ ?_
    simp_rw [Finset.prod_insert hj]
    refine ContDiffOn.mul ?_ ih
    unfold extU
    split_ifs with hj' hne
    · exact (contDiff_pi.mp contDiff_id ((nonRootIndex T).symm ⟨⟨j, hj'⟩, hne⟩)).contDiffOn
    · exact contDiffOn_const
    · exact contDiffOn_const
  exact hprod _

lemma contDiffOn_log_intervalRem {n : ℕ} (T : IntervalBST 0 (n + 1)) {a b : ℕ}
    (hab : a < b) (hbr : b ≤ n + 1) :
    ContDiffOn ℝ ⊤ (fun u ↦ Real.log (intervalRem T a b u)) (mellinBox n (bstDelta n)) :=
  (contDiffOn_intervalRem T a b).log fun u hu ↦
    (intervalRem_pos_on_mellinBox T hab hbr hu).ne'

lemma weightSum_eq_intervalRem {n : ℕ} (T : IntervalBST 0 (n + 1)) (u : Fin n → ℝ) :
    weightSum n T u = intervalRem T 0 (n + 1) u := by
  unfold weightSum intervalRem
  rw [← Nat.Ico_zero_eq_range, T.sum_treeWeight_Ico_eq (Nat.zero_lt_succ n) (extU T u)
    le_rfl (Nat.zero_lt_succ n) le_rfl]
  have hlca : T.lca 0 (n + 1) = T.root (Nat.zero_lt_succ n) := by
    cases T with
    | node rt hl hr left right =>
      have h1 : ¬ n + 1 ≤ rt := by omega
      have h2 : ¬ rt < 0 := by omega
      simp [IntervalBST.lca, IntervalBST.root, h1, h2]
  rw [hlca, T.treeWeight_root (Nat.zero_lt_succ n), one_mul]

end MonomialSmoothness

/-! ### Part 3: Poset Wall Assignment `wallOfNode`, Injectivity & Exact Monomialized Kernel -/

section PosetWallAssignment

/-- Order-reversing linear extensions `e : Fin (Fintype.card P) ≃ P` compatible with `orderPolytope P`. -/
abbrev GoodPerm (P : Type*) [Fintype P] [PartialOrder P] :=
  {e : Fin (Fintype.card P) ≃ P // ∀ i j : Fin (Fintype.card P), e j < e i → i < j}

/-- Map each non-root node `i : Fin (Fintype.card P)` of `T` to its corresponding irreducible wall
`wallOfNode e T i : Wall P`. -/
noncomputable def wallOfNode {P : Type*} [Fintype P] [PartialOrder P]
    (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1)) (i : Fin (Fintype.card P)) : Wall P :=
  let n := Fintype.card P
  let l := (T.subInterval (nonRootNat T i)).1
  let r := (T.subInterval (nonRootNat T i)).2
  have hb := T.subInterval_bounds (Nat.zero_le _) (nonRootNat_lt T i)
  have hnotfull : ¬ (l = 0 ∧ r = n + 1) := by
    rintro ⟨hl0, hrn⟩
    have hpair : T.subInterval (nonRootNat T i) = (0, n + 1) := Prod.ext hl0 hrn
    exact nonRootNat_ne_root T i
      ((T.subInterval_eq_root_iff (Nat.zero_lt_succ n) (Nat.zero_le _) (nonRootNat_lt T i)).mp hpair)
  if hl0 : l = 0 then
    let U : Finset P := Finset.univ.filter fun x : P ↦ (e.1.symm x).1 < r
    Wall.upper U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨e.1 ⟨0, by omega⟩, by simp [U]; omega⟩,
      fun x y hxy hx ↦ by
        simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact hx
        · have hlt' := e.2 (e.1.symm y) (e.1.symm x) (by simpa using hlt)
          exact lt_trans hlt' hx⟩)
  else if hrn : r = n + 1 then
    let D : Finset P := Finset.univ.filter fun x : P ↦ l ≤ (e.1.symm x).1 + 1
    Wall.lower D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨e.1 ⟨n - 1, by omega⟩, by simp [D]; omega⟩,
      fun x y hxy hx ↦ by
        simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact hx
        · have hlt' := e.2 (e.1.symm x) (e.1.symm y) (by simpa using hlt)
          omega⟩)
  else
    let K : Finset P := Finset.univ.filter fun x : P ↦ l ≤ (e.1.symm x).1 + 1 ∧ (e.1.symm x).1 < r
    Wall.cvx K (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by
        have hbij : K = ((Finset.Ico (l - 1) r).attach.map
            ⟨fun k ↦ e.1 ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩,
             fun a b h ↦ Subtype.ext (by
               have := congrArg Fin.val (e.1.injective h); simpa using this)⟩) := by
          ext x
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Ico]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨(e.1.symm x).1, ⟨by omega, h2⟩, ?_⟩
            show e.1 ⟨(e.1.symm x).1, _⟩ = x
            rw [show (⟨(e.1.symm x).1, (e.1.symm x).2⟩ : Fin n) = e.1.symm x from Fin.ext rfl,
              Equiv.apply_symm_apply]
          · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
            change l ≤ (e.1.symm (e.1 ⟨k, _⟩)).1 + 1 ∧ (e.1.symm (e.1 ⟨k, _⟩)).1 < r
            simp only [Equiv.symm_apply_apply]; omega
        rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]; omega,
      ⟨fun x hx z hz y hy ↦ by
        simp only [Finset.mem_coe, K, Finset.mem_filter, Finset.mem_univ, true_and] at hx hz ⊢
        have h1 : (e.1.symm y).1 ≤ (e.1.symm x).1 := by
          rcases eq_or_lt_of_le hy.1 with rfl | hlt
          · exact le_rfl
          · exact (e.2 (e.1.symm y) (e.1.symm x) (by simpa using hlt)).le
        have h2 : (e.1.symm z).1 ≤ (e.1.symm y).1 := by
          rcases eq_or_lt_of_le hy.2 with rfl | hlt
          · exact le_rfl
          · exact (e.2 (e.1.symm z) (e.1.symm y) (by simpa using hlt)).le
        omega⟩⟩)

/-- `wallOfNode e T` is injective: distinct non-root nodes of `T` map to distinct irreducible walls. -/
lemma wallOfNode_injective {P : Type*} [Fintype P] [PartialOrder P]
    (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1)) :
    Function.Injective (wallOfNode e T) := by
  intro i₁ i₂ heq
  let n := Fintype.card P
  have hb₁ := T.subInterval_bounds (Nat.zero_le _) (nonRootNat_lt T i₁)
  have hb₂ := T.subInterval_bounds (Nat.zero_le _) (nonRootNat_lt T i₂)
  set l₁ := (T.subInterval (nonRootNat T i₁)).1
  set r₁ := (T.subInterval (nonRootNat T i₁)).2
  set l₂ := (T.subInterval (nonRootNat T i₂)).1
  set r₂ := (T.subInterval (nonRootNat T i₂)).2
  have hsub_eq : T.subInterval (nonRootNat T i₁) = T.subInterval (nonRootNat T i₂) := by
    unfold wallOfNode at heq
    dsimp only at heq
    split_ifs at heq with h1 h2 h3 h4 h5
    · -- both upper: l₁ = 0, l₂ = 0
      injection heq with hU
      have hcard : r₁ = r₂ := by
        have hU' : ∀ k : Fin n, k.1 < r₁ ↔ k.1 < r₂ := fun k ↦ by
          have := Finset.ext_iff.mp hU (e.1 k)
          simpa using this
        have h1' : r₁ ≤ n := by
          by_contra hgt
          have : r₁ = n + 1 := by omega
          have hpair : T.subInterval (nonRootNat T i₁) = (0, n + 1) := Prod.ext h1 this
          exact nonRootNat_ne_root T i₁
            ((T.subInterval_eq_root_iff (Nat.zero_lt_succ n) (Nat.zero_le _) (nonRootNat_lt T i₁)).mp hpair)
        have h2' : r₂ ≤ n := by
          by_contra hgt
          have : r₂ = n + 1 := by omega
          have hpair : T.subInterval (nonRootNat T i₂) = (0, n + 1) := Prod.ext h2 this
          exact nonRootNat_ne_root T i₂
            ((T.subInterval_eq_root_iff (Nat.zero_lt_succ n) (Nat.zero_le _) (nonRootNat_lt T i₂)).mp hpair)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (hU' ⟨r₁, by omega⟩).mpr hlt; simp only [Fin.val_mk] at this; omega
        · have := (hU' ⟨r₂, by omega⟩).mp hlt; simp only [Fin.val_mk] at this; omega
      exact Prod.ext (h1.trans h2.symm) hcard
    · -- both lower: r₁ = n + 1, r₂ = n + 1
      injection heq with hD
      have hD' : ∀ k : Fin n, l₁ ≤ k.1 + 1 ↔ l₂ ≤ k.1 + 1 := fun k ↦ by
        have := Finset.ext_iff.mp hD (e.1 k)
        simpa using this
      have hl_eq : l₁ = l₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (hD' ⟨l₁ - 1, by omega⟩).mp (by simp only [Fin.val_mk]; omega)
          simp only [Fin.val_mk] at this; omega
        · have := (hD' ⟨l₂ - 1, by omega⟩).mpr (by simp only [Fin.val_mk]; omega)
          simp only [Fin.val_mk] at this; omega
      exact Prod.ext hl_eq (by omega)
    · -- both cvx
      injection heq with hK
      have hK' : ∀ k : Fin n, (l₁ ≤ k.1 + 1 ∧ k.1 < r₁) ↔ (l₂ ≤ k.1 + 1 ∧ k.1 < r₂) := fun k ↦ by
        have := Finset.ext_iff.mp hK (e.1 k)
        simpa using this
      have hl_eq : l₁ = l₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (hK' ⟨l₁ - 1, by omega⟩).mp ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
          simp only [Fin.val_mk] at this; omega
        · have := (hK' ⟨l₂ - 1, by omega⟩).mpr ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
          simp only [Fin.val_mk] at this; omega
      have hr_eq : r₁ = r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (hK' ⟨r₁, by omega⟩).mpr ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
          simp only [Fin.val_mk] at this; omega
        · have := (hK' ⟨r₂, by omega⟩).mp ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
          simp only [Fin.val_mk] at this; omega
      exact Prod.ext hl_eq hr_eq
  exact nonRootNat_injective T
    (T.subInterval_injective ⟨Nat.zero_le _, nonRootNat_lt T i₁⟩ ⟨Nat.zero_le _, nonRootNat_lt T i₂⟩ hsub_eq)

/-- Smooth remainder factor `Φ_{e,T}(p, u)` in the monomialized complex Selberg–Beta kernel on
chart `(e, T)`. -/
noncomputable def chamberPhi {P : Type*} [Fintype P] [PartialOrder P]
    (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1))
    (p : ParamSpace P) (u : Fin (Fintype.card P) → ℝ) : ℂ :=
  let n := Fintype.card P
  Complex.exp (
    (∑ i : Fin n, (p.1 (e.1 i) - 1) * (Real.log (intervalRem T 0 (i.1 + 1) u) : ℂ)) +
    (∑ i : Fin n, (p.2.1 (e.1 i) - 1) * (Real.log (intervalRem T (i.1 + 1) (n + 1) u) : ℂ)) +
    (∑ pq ∈ (Finset.univ : Finset P).offDiag,
      p.2.2 pq.1 pq.2 *
        (Real.log (intervalRem T
          (min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1)
          (max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1) u) : ℂ)) +
    (-((∑ i : Fin n, (p.1 (e.1 i) - 1)) + (∑ i : Fin n, (p.2.1 (e.1 i) - 1)) +
       (∑ pq ∈ (Finset.univ : Finset P).offDiag, p.2.2 pq.1 pq.2) + (n + 1 : ℂ))) *
      (Real.log (intervalRem T 0 (n + 1) u) : ℂ))

set_option maxHeartbeats 800000 in
/-- Exact monomialized kernel identity on `(0, 1)^n` for every `(e, T)` chart! -/
theorem monomialized_kernel_eq {P : Type*} [Fintype P] [PartialOrder P]
    (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1))
    (p : ParamSpace P) {u : Fin (Fintype.card P) → ℝ}
    (hu : u ∈ Set.univ.pi (fun _ : Fin (Fintype.card P) ↦ Ioo (0 : ℝ) 1)) :
    posetSelbergKernelℂ P p (fun x ↦ toU (Fintype.card P) (treeChart (Fintype.card P) T u) (e.1.symm x)) *
      (treeChartJacReal (Fintype.card P) T u : ℂ) =
      (∏ i : Fin (Fintype.card P), (u i : ℂ) ^ (wallFunctional (wallOfNode e T i) p - 1)) *
        chamberPhi e T p u := by
  let n := Fintype.card P
  let Δ := treeChart n T u
  have hu_pos : ∀ k, 0 ≤ k → k < n + 1 → 0 < extU T u k := fun k _ hk ↦ by
    unfold extU; rw [dif_pos hk]; split_ifs with hne
    · exact (hu _ trivial).1
    · exact zero_lt_one
  have hu_box : u ∈ mellinBox n (bstDelta n) :=
    Icc_pi_subset_mellinBox n (bstDelta_pos n) fun i _ ↦ ⟨(hu i trivial).1.le, (hu i trivial).2.le⟩
  have hS_pos : 0 < weightSum n T u := by
    rw [weightSum_eq_intervalRem]
    exact intervalRem_pos_on_mellinBox T (Nat.zero_lt_succ n) le_rfl hu_box
  -- Helper: complex power of `(treeWeight T m * Q / S)`
  have hcpow_factor : ∀ {a b : ℕ} (hab : a < b) (hbr : b ≤ n + 1) (z : ℂ),
      ((∑ k ∈ Finset.Ico a b, T.treeWeight (Nat.zero_lt_succ n) (extU T u) k / weightSum n T u : ℝ) : ℂ) ^ z =
        (∏ i : Fin n, (u i : ℂ) ^
          (if (T.subInterval (nonRootNat T i)).1 ≤ a ∧ b ≤ (T.subInterval (nonRootNat T i)).2 then z else 0)) *
        Complex.exp (z * (Real.log (intervalRem T a b u) : ℂ)) *
        Complex.exp ((-z) * (Real.log (intervalRem T 0 (n + 1) u) : ℂ)) := by
    intro a b hab hbr z
    rw [← Finset.sum_div, T.sum_treeWeight_Ico_eq (Nat.zero_lt_succ n) (extU T u) (Nat.zero_le a) hab hbr]
    change ((T.treeWeight (Nat.zero_lt_succ n) (extU T u) (T.lca a b) * intervalRem T a b u /
      weightSum n T u : ℝ) : ℂ) ^ z = _
    have htw_pos : 0 < T.treeWeight (Nat.zero_lt_succ n) (extU T u) (T.lca a b) :=
      T.treeWeight_pos (Nat.zero_lt_succ n) (fun j h1 h2 _ ↦ hu_pos j h1 h2)
    have hQ_pos : 0 < intervalRem T a b u := intervalRem_pos_on_mellinBox T hab hbr hu_box
    have hfrac_pos : 0 < T.treeWeight (Nat.zero_lt_succ n) (extU T u) (T.lca a b) *
        intervalRem T a b u / weightSum n T u := by positivity
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hfrac_pos.ne'),
      ← Complex.ofReal_log hfrac_pos.le,
      Real.log_div (mul_pos htw_pos hQ_pos).ne' hS_pos.ne',
      Real.log_mul htw_pos.ne' hQ_pos.ne',
      weightSum_eq_intervalRem, Complex.ofReal_sub, Complex.ofReal_add]
    have htw_eq : (T.treeWeight (Nat.zero_lt_succ n) (extU T u) (T.lca a b) : ℂ) =
        ∏ i : Fin n, if (T.subInterval (nonRootNat T i)).1 ≤ a ∧ b ≤ (T.subInterval (nonRootNat T i)).2
          then (u i : ℂ) else 1 := by
      unfold IntervalBST.treeWeight
      rw [Complex.ofReal_prod, ← Finset.prod_filter]
      refine Finset.prod_bij (fun k hk ↦ (nonRootIndex T).symm
          ⟨⟨k, (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2⟩, (Finset.mem_filter.mp hk).2.1⟩)
        ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk' := Finset.mem_filter.mp hk
        have hki := Finset.mem_Ico.mp hk'.1
        have hnat : nonRootNat T ((nonRootIndex T).symm ⟨⟨k, hki.2⟩, hk'.2.1⟩) = k := by
          unfold nonRootNat; rw [Equiv.apply_symm_apply]
        rw [hnat]
        exact (T.isAnc_lca_iff (Nat.zero_le _) hki.2 (Nat.zero_le a) hab hbr).mp hk'.2.2
      · intro k₁ hk₁ k₂ hk₂ heq
        have := (nonRootIndex T).symm.injective heq
        exact congrArg (fun x : {k : Fin (n + 1) // k.1 ≠ _} ↦ x.1.1) this
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨nonRootNat T i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, nonRootNat_lt T i⟩,
          nonRootNat_ne_root T i,
          (T.isAnc_lca_iff (Nat.zero_le _) (nonRootNat_lt T i) (Nat.zero_le a) hab hbr).mpr hi⟩, ?_⟩
        have : (⟨⟨nonRootNat T i, nonRootNat_lt T i⟩, nonRootNat_ne_root T i⟩ :
            {k : Fin (n + 1) // k.1 ≠ _}) = nonRootIndex T i := by ext; rfl
        rw [this, Equiv.symm_apply_apply]
      · intro k hk
        have hk' := Finset.mem_filter.mp hk
        have hki := Finset.mem_Ico.mp hk'.1
        unfold extU; rw [dif_pos hki.2, dif_pos hk'.2.1]
    have hlog_tw : (Real.log (T.treeWeight (Nat.zero_lt_succ n) (extU T u) (T.lca a b)) : ℂ) * z =
        ∑ i : Fin n, (if (T.subInterval (nonRootNat T i)).1 ≤ a ∧ b ≤ (T.subInterval (nonRootNat T i)).2
          then z else 0) * (Real.log (u i) : ℂ) := by
      have hreal : Real.log (T.treeWeight (Nat.zero_lt_succ n) (extU T u) (T.lca a b)) =
          ∑ i : Fin n, if (T.subInterval (nonRootNat T i)).1 ≤ a ∧ b ≤ (T.subInterval (nonRootNat T i)).2
            then Real.log (u i) else 0 := by
        have htw_r : T.treeWeight (Nat.zero_lt_succ n) (extU T u) (T.lca a b) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦
              (T.subInterval (nonRootNat T i)).1 ≤ a ∧ b ≤ (T.subInterval (nonRootNat T i)).2), u i := by
          have h1 := congrArg Complex.re htw_eq
          simp only [Complex.ofReal_re] at h1
          rw [h1, ← Finset.prod_filter]
          have hre : ∀ (s : Finset (Fin n)), (∏ i ∈ s, (u i : ℂ)).re = ∏ i ∈ s, u i := fun s ↦ by
            rw [← Complex.ofReal_prod, Complex.ofReal_re]
          exact hre _
        rw [htw_r, Real.log_prod fun i _ ↦ (hu i trivial).1.ne', Finset.sum_filter]
      rw [hreal, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [mul_comm]
    rw [sub_mul, add_mul, hlog_tw, Complex.exp_sub, Complex.exp_add, Complex.exp_sum]
    have hprod_u : (∏ i : Fin n, Complex.exp
        ((if (T.subInterval (nonRootNat T i)).1 ≤ a ∧ b ≤ (T.subInterval (nonRootNat T i)).2 then z else 0) *
          (Real.log (u i) : ℂ))) =
        ∏ i : Fin n, (u i : ℂ) ^
          (if (T.subInterval (nonRootNat T i)).1 ≤ a ∧ b ≤ (T.subInterval (nonRootNat T i)).2 then z else 0) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hu i trivial).1.ne'),
        ← Complex.ofReal_log (hu i trivial).1.le, mul_comm]
    rw [hprod_u, div_eq_mul_inv, ← Complex.exp_neg]
    congr 1
    · congr 1; congr 1; ring
    · congr 1; ring
  -- Rewrite `toU`, `1 - toU`, `|toU x - toU y|` as `Ico` sums of `Δ_full`
  have htoU : ∀ i : Fin n,
      toU n Δ i = ∑ k ∈ Finset.Ico 0 (i.1 + 1),
        T.treeWeight (Nat.zero_lt_succ n) (extU T u) k / weightSum n T u := fun i ↦ by
    rw [toU_eq_sum_Δ_full]
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_Ico.mp hk; have := i.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_Ico.mp hk; simp only [Fin.val_mk]; omega⟩, rfl⟩)
      (fun k _ ↦ Δ_full_treeChart n T u hS_pos.ne' k)
  have h1sub : ∀ i : Fin n,
      1 - toU n Δ i = ∑ k ∈ Finset.Ico (i.1 + 1) (n + 1),
        T.treeWeight (Nat.zero_lt_succ n) (extU T u) k / weightSum n T u := fun i ↦ by
    rw [one_sub_toU_eq_sum_Δ_full]
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_Ico.mp hk; simp only [Fin.val_mk]; omega⟩, rfl⟩)
      (fun k _ ↦ Δ_full_treeChart n T u hS_pos.ne' k)
  have habs : ∀ pq ∈ (Finset.univ : Finset P).offDiag,
      |toU n Δ (e.1.symm pq.1) - toU n Δ (e.1.symm pq.2)| =
        ∑ k ∈ Finset.Ico (min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1)
          (max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1),
          T.treeWeight (Nat.zero_lt_succ n) (extU T u) k / weightSum n T u := fun pq hpq ↦ by
    have hne : e.1.symm pq.1 ≠ e.1.symm pq.2 := fun h ↦
      (Finset.mem_offDiag.mp hpq).2.2 (e.1.symm.injective h)
    have hΔ_mem : Δ ∈ gapSimplex n := by
      -- Every `Δ_full Δ k > 0`
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h1 : Δ i = Δ_full Δ i.castSucc := by unfold Δ_full; simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
        rw [h1, Δ_full_treeChart n T u hS_pos.ne']
        exact div_pos (T.treeWeight_pos (Nat.zero_lt_succ n) (fun j h1 h2 _ ↦ hu_pos j h1 h2)) hS_pos
      · have h1 : 1 - ∑ i : Fin n, Δ i = Δ_full Δ (Fin.last n) := by
          unfold Δ_full; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
        rw [Δ_full_treeChart n T u hS_pos.ne'] at h1
        have hpos := div_pos (T.treeWeight_pos (Nat.zero_lt_succ n) (k := (Fin.last n).1)
          (fun j h1 h2 _ ↦ hu_pos j h1 h2)) hS_pos
        linarith
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt_val : (e.1.symm pq.1).1 < (e.1.symm pq.2).1 := hlt
      have hto_lt : toU n Δ (e.1.symm pq.1) < toU n Δ (e.1.symm pq.2) :=
        (toU_mem_simplex_iff.mpr hΔ_mem).2 hlt
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hto_lt), toU_sub_toU_eq_sum_Δ_full Δ hlt,
        min_eq_left hlt_val.le, max_eq_right hlt_val.le]
      refine Finset.sum_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega,
          by have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_Ico.mp hk; have := (e.1.symm pq.2).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_Ico.mp hk; simp only [Fin.val_mk]; omega,
            by have := Finset.mem_Ico.mp hk; simp only [Fin.val_mk]; omega⟩, rfl⟩)
        (fun k _ ↦ Δ_full_treeChart n T u hS_pos.ne' k)
    · have hlt_val : (e.1.symm pq.2).1 < (e.1.symm pq.1).1 := hlt
      have hto_lt : toU n Δ (e.1.symm pq.2) < toU n Δ (e.1.symm pq.1) :=
        (toU_mem_simplex_iff.mpr hΔ_mem).2 hlt
      rw [abs_of_pos (sub_pos.mpr hto_lt), toU_sub_toU_eq_sum_Δ_full Δ hlt,
        min_eq_right hlt_val.le, max_eq_left hlt_val.le]
      refine Finset.sum_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega,
          by have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_Ico.mp hk; have := (e.1.symm pq.1).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_Ico.mp hk; simp only [Fin.val_mk]; omega,
            by have := Finset.mem_Ico.mp hk; simp only [Fin.val_mk]; omega⟩, rfl⟩)
        (fun k _ ↦ Δ_full_treeChart n T u hS_pos.ne' k)
  -- Assemble all factors and match exponents of each `u i`
  unfold posetSelbergKernelℂ
  rw [← e.1.prod_comp]
  simp only [Equiv.symm_apply_apply]
  have hprod_ab :
      (∏ i : Fin n, ((toU n Δ i : ℂ) ^ (p.1 (e.1 i) - 1) * ((1 - toU n Δ i : ℝ) : ℂ) ^ (p.2.1 (e.1 i) - 1))) =
      (∏ j : Fin n, (u j : ℂ) ^
        ((∑ i : Fin n, if (T.subInterval (nonRootNat T j)).1 ≤ 0 ∧ i.1 + 1 ≤ (T.subInterval (nonRootNat T j)).2
            then p.1 (e.1 i) - 1 else 0) +
         (∑ i : Fin n, if (T.subInterval (nonRootNat T j)).1 ≤ i.1 + 1 ∧ n + 1 ≤ (T.subInterval (nonRootNat T j)).2
            then p.2.1 (e.1 i) - 1 else 0))) *
      Complex.exp (
        (∑ i : Fin n, (p.1 (e.1 i) - 1) * (Real.log (intervalRem T 0 (i.1 + 1) u) : ℂ)) +
        (∑ i : Fin n, (p.2.1 (e.1 i) - 1) * (Real.log (intervalRem T (i.1 + 1) (n + 1) u) : ℂ)) +
        (-((∑ i : Fin n, (p.1 (e.1 i) - 1)) + (∑ i : Fin n, (p.2.1 (e.1 i) - 1)))) *
          (Real.log (intervalRem T 0 (n + 1) u) : ℂ)) := by
    have h1 : ∀ i : Fin n,
        ((toU n Δ i : ℂ) ^ (p.1 (e.1 i) - 1) * ((1 - toU n Δ i : ℝ) : ℂ) ^ (p.2.1 (e.1 i) - 1)) =
        ((∏ j : Fin n, (u j : ℂ) ^
          (if (T.subInterval (nonRootNat T j)).1 ≤ 0 ∧ i.1 + 1 ≤ (T.subInterval (nonRootNat T j)).2
            then p.1 (e.1 i) - 1 else 0)) *
         (∏ j : Fin n, (u j : ℂ) ^
          (if (T.subInterval (nonRootNat T j)).1 ≤ i.1 + 1 ∧ n + 1 ≤ (T.subInterval (nonRootNat T j)).2
            then p.2.1 (e.1 i) - 1 else 0))) *
        (Complex.exp ((p.1 (e.1 i) - 1) * (Real.log (intervalRem T 0 (i.1 + 1) u) : ℂ)) *
         Complex.exp ((p.2.1 (e.1 i) - 1) * (Real.log (intervalRem T (i.1 + 1) (n + 1) u) : ℂ)) *
         Complex.exp ((-(p.1 (e.1 i) - 1) + -(p.2.1 (e.1 i) - 1)) * (Real.log (intervalRem T 0 (n + 1) u) : ℂ))) := by
      intro i
      rw [h1sub i, htoU i, hcpow_factor (Nat.succ_pos i.1) (by omega),
        hcpow_factor (by omega : i.1 + 1 < n + 1) le_rfl]
      rw [add_mul, Complex.exp_add]; ring
    simp_rw [h1, Finset.prod_mul_distrib]
    have hcomm1 : ∏ i : Fin n, ∏ j : Fin n,
        (u j : ℂ) ^ (if (T.subInterval (nonRootNat T j)).1 ≤ 0 ∧ i.1 + 1 ≤ (T.subInterval (nonRootNat T j)).2
          then p.1 (e.1 i) - 1 else 0) =
        ∏ j : Fin n, ∏ i : Fin n,
        (u j : ℂ) ^ (if (T.subInterval (nonRootNat T j)).1 ≤ 0 ∧ i.1 + 1 ≤ (T.subInterval (nonRootNat T j)).2
          then p.1 (e.1 i) - 1 else 0) := Finset.prod_comm
    have hcomm2 : ∏ i : Fin n, ∏ j : Fin n,
        (u j : ℂ) ^ (if (T.subInterval (nonRootNat T j)).1 ≤ i.1 + 1 ∧ n + 1 ≤ (T.subInterval (nonRootNat T j)).2
          then p.2.1 (e.1 i) - 1 else 0) =
        ∏ j : Fin n, ∏ i : Fin n,
        (u j : ℂ) ^ (if (T.subInterval (nonRootNat T j)).1 ≤ i.1 + 1 ∧ n + 1 ≤ (T.subInterval (nonRootNat T j)).2
          then p.2.1 (e.1 i) - 1 else 0) := Finset.prod_comm
    rw [hcomm1, hcomm2]
    rw [← Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne0 : (u j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu j trivial).1.ne'
      have hcpow_sum : ∀ (f : Fin n → ℂ),
          ∏ a : Fin n, (u j : ℂ) ^ f a = (u j : ℂ) ^ ∑ a : Fin n, f a := fun f ↦ by
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp
        | cons a s has ih => rw [Finset.prod_cons, Finset.sum_cons, Complex.cpow_add _ _ hne0, ih]
      rw [hcpow_sum, hcpow_sum, ← Complex.cpow_add _ _ hne0]
    · congr 1
      rw [← Finset.sum_mul]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  have hprod_c :
      (∏ pq ∈ (Finset.univ : Finset P).offDiag,
        ((|toU n Δ (e.1.symm pq.1) - toU n Δ (e.1.symm pq.2)| : ℝ) : ℂ) ^ (p.2.2 pq.1 pq.2)) =
      (∏ j : Fin n, (u j : ℂ) ^
        (∑ pq ∈ (Finset.univ : Finset P).offDiag,
          if (T.subInterval (nonRootNat T j)).1 ≤ min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ∧
             max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ≤ (T.subInterval (nonRootNat T j)).2
          then p.2.2 pq.1 pq.2 else 0)) *
      Complex.exp (
        (∑ pq ∈ (Finset.univ : Finset P).offDiag,
          p.2.2 pq.1 pq.2 *
            (Real.log (intervalRem T
              (min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1)
              (max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1) u) : ℂ)) +
        (-(∑ pq ∈ (Finset.univ : Finset P).offDiag, p.2.2 pq.1 pq.2)) *
          (Real.log (intervalRem T 0 (n + 1) u) : ℂ)) := by
    have h1 : ∀ pq ∈ (Finset.univ : Finset P).offDiag,
        ((|toU n Δ (e.1.symm pq.1) - toU n Δ (e.1.symm pq.2)| : ℝ) : ℂ) ^ (p.2.2 pq.1 pq.2) =
        (∏ j : Fin n, (u j : ℂ) ^
          (if (T.subInterval (nonRootNat T j)).1 ≤ min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ∧
              max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ≤ (T.subInterval (nonRootNat T j)).2
           then p.2.2 pq.1 pq.2 else 0)) *
        (Complex.exp (p.2.2 pq.1 pq.2 *
            (Real.log (intervalRem T
              (min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1)
              (max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1) u) : ℂ)) *
         Complex.exp ((-(p.2.2 pq.1 pq.2)) * (Real.log (intervalRem T 0 (n + 1) u) : ℂ))) := by
      intro pq hpq
      have hne : (e.1.symm pq.1).1 ≠ (e.1.symm pq.2).1 := fun h ↦
        (Finset.mem_offDiag.mp hpq).2.2 (e.1.symm.injective (Fin.ext h))
      have hlt : min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 <
          max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 := by omega
      have hle : max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ≤ n + 1 := by
        have := (e.1.symm pq.1).2; have := (e.1.symm pq.2).2; omega
      rw [habs pq hpq, hcpow_factor hlt hle, mul_assoc]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_comm, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne0 : (u j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu j trivial).1.ne'
      induction (Finset.univ : Finset P).offDiag using Finset.cons_induction with
      | empty => simp
      | cons a s has ih => rw [Finset.prod_cons, Finset.sum_cons, Complex.cpow_add _ _ hne0, ih]
    · congr 1
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  have hjac : (treeChartJacReal n T u : ℂ) =
      (∏ j : Fin n, (u j : ℂ) ^
        ((((T.subInterval (nonRootNat T j)).2 - (T.subInterval (nonRootNat T j)).1 - 1 : ℕ) : ℂ))) *
      Complex.exp ((-(n + 1 : ℂ)) * (Real.log (intervalRem T 0 (n + 1) u) : ℂ)) := by
    unfold treeChartJacReal
    rw [Complex.ofReal_mul, Complex.ofReal_prod, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_pow, Complex.cpow_natCast]
    · rw [weightSum_eq_intervalRem, Real.rpow_def_of_pos (intervalRem_pos_on_mellinBox T (Nat.zero_lt_succ n) le_rfl hu_box),
        Complex.ofReal_exp, Complex.ofReal_mul]
      congr 1; push_cast; ring
  rw [hprod_ab, hprod_c, hjac]
  -- Combine the `∏ j` powers and the `Complex.exp` factors
  have hrearr :
      ∀ (A B C D E F : ℂ), (A * B) * (C * D) * (E * F) = (A * C * E) * (B * D * F) := fun _ _ _ _ _ _ ↦ by ring
  rw [hrearr]
  congr 1
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hne0 : (u j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu j trivial).1.ne'
    rw [← Complex.cpow_add _ _ hne0, ← Complex.cpow_add _ _ hne0]
    congr 1
    -- Verify the exact exponent equals `wallFunctional (wallOfNode e T j) p - 1`
    set l := (T.subInterval (nonRootNat T j)).1
    set r := (T.subInterval (nonRootNat T j)).2
    have hb := T.subInterval_bounds (Nat.zero_le _) (nonRootNat_lt T j)
    have hnotfull : ¬ (l = 0 ∧ r = n + 1) := by
      rintro ⟨hl0, hrn⟩
      exact nonRootNat_ne_root T j
        ((T.subInterval_eq_root_iff (Nat.zero_lt_succ n) (Nat.zero_le _) (nonRootNat_lt T j)).mp
          (Prod.ext hl0 hrn))
    unfold wallOfNode; dsimp only
    split_ifs with hl0 hrn
    · -- Case 1: upper wall `l = 0, r ≤ n`
      have hr_le : r ≤ n := by omega
      have h1 : (∑ i : Fin n, if l ≤ 0 ∧ i.1 + 1 ≤ r then p.1 (e.1 i) - 1 else 0) =
          (∑ x ∈ Finset.univ.filter (fun x : P ↦ (e.1.symm x).1 < r), p.1 x) - (r : ℂ) := by
        have hcond : ∀ i : Fin n, (l ≤ 0 ∧ i.1 + 1 ≤ r) ↔ i.1 < r := fun i ↦ by omega
        simp_rw [hcond, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        · refine Finset.sum_bij (fun i _ ↦ e.1 i) (fun i hi ↦ by simp at hi ⊢; exact hi)
            (fun _ _ _ _ h ↦ e.1.injective h)
            (fun x hx ↦ ⟨e.1.symm x, by simp at hx ⊢; exact hx, by simp⟩) (fun _ _ ↦ rfl)
        · have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card = r := by
            have hbij : Finset.univ.filter (fun i : Fin n ↦ i.1 < r) =
                (Finset.range r).attach.map
                  ⟨fun k ↦ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩,
                   fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_range]
              exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨k, hk, hki⟩ ↦ by subst hki; exact hk⟩
            rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
          rw [hcard]
      have h2 : (∑ i : Fin n, if l ≤ i.1 + 1 ∧ n + 1 ≤ r then p.2.1 (e.1 i) - 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ if_neg (by omega)
      have h3 : (∑ pq ∈ (Finset.univ : Finset P).offDiag,
          if l ≤ min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ∧
             max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ≤ r then p.2.2 pq.1 pq.2 else 0) =
          ∑ pq ∈ (Finset.univ.filter (fun x : P ↦ (e.1.symm x).1 < r)).offDiag, p.2.2 pq.1 pq.2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, min_def, max_def]
        constructor <;> intro h <;> split_ifs at h ⊢
        all_goals first | exact ⟨by omega, by omega, h.1⟩ | exact ⟨h.2.2, by omega⟩
      rw [h1, h2, h3]
      simp only [wallFunctional, upperFunctional]
      have hrl : r - l - 1 = r - 1 := by omega
      have hrc : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
        have : 1 ≤ r := by omega
        rw [Nat.cast_sub this, Nat.cast_one]
      rw [hrl, hrc]; dsimp only [r]; ring
    · -- Case 2: lower wall `0 < l, r = n + 1`
      have h1 : (∑ i : Fin n, if l ≤ 0 ∧ i.1 + 1 ≤ r then p.1 (e.1 i) - 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ if_neg (by omega)
      have h2 : (∑ i : Fin n, if l ≤ i.1 + 1 ∧ n + 1 ≤ r then p.2.1 (e.1 i) - 1 else 0) =
          (∑ x ∈ Finset.univ.filter (fun x : P ↦ l ≤ (e.1.symm x).1 + 1), p.2.1 x) - ((r - l : ℕ) : ℂ) := by
        have hcond : ∀ i : Fin n, (l ≤ i.1 + 1 ∧ n + 1 ≤ r) ↔ l ≤ i.1 + 1 := fun i ↦ by omega
        simp_rw [hcond, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        · refine Finset.sum_bij (fun i _ ↦ e.1 i) (fun i hi ↦ by simp at hi ⊢; exact hi)
            (fun _ _ _ _ h ↦ e.1.injective h)
            (fun x hx ↦ ⟨e.1.symm x, by simp at hx ⊢; exact hx, by simp⟩) (fun _ _ ↦ rfl)
        · have hcard : (Finset.univ.filter (fun i : Fin n ↦ l ≤ i.1 + 1)).card = r - l := by
            have hbij : Finset.univ.filter (fun i : Fin n ↦ l ≤ i.1 + 1) =
                (Finset.Ico (l - 1) n).attach.map
                  ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩,
                   fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Ico]
              exact ⟨fun h ↦ ⟨i.1, ⟨by omega, i.2⟩, Fin.ext rfl⟩,
                fun ⟨k, hk, hki⟩ ↦ by
                  have hki' : k = i.1 := congrArg Fin.val hki
                  have := hk.1; omega⟩
            rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]; omega
          rw [hcard]
      have h3 : (∑ pq ∈ (Finset.univ : Finset P).offDiag,
          if l ≤ min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ∧
             max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ≤ r then p.2.2 pq.1 pq.2 else 0) =
          ∑ pq ∈ (Finset.univ.filter (fun x : P ↦ l ≤ (e.1.symm x).1 + 1)).offDiag, p.2.2 pq.1 pq.2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, min_def, max_def]
        have := (e.1.symm x).2; have := (e.1.symm y).2
        constructor <;> intro h <;> split_ifs at h ⊢
        all_goals first | exact ⟨by omega, by omega, h.1⟩ | exact ⟨h.2.2, by omega⟩
      rw [h1, h2, h3]
      simp only [wallFunctional, lowerFunctional]
      have hrc : ((r - l - 1 : ℕ) : ℂ) = ((r - l : ℕ) : ℂ) - 1 := by
        have : 1 ≤ r - l := by omega
        rw [Nat.cast_sub this, Nat.cast_one]
      rw [hrc]; dsimp only [l, r]; ring
    · -- Case 3: order-convex wall `0 < l, r < n + 1`
      have h1 : (∑ i : Fin n, if l ≤ 0 ∧ i.1 + 1 ≤ r then p.1 (e.1 i) - 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ if_neg (by omega)
      have h2 : (∑ i : Fin n, if l ≤ i.1 + 1 ∧ n + 1 ≤ r then p.2.1 (e.1 i) - 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ if_neg (by omega)
      have h3 : (∑ pq ∈ (Finset.univ : Finset P).offDiag,
          if l ≤ min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ∧
             max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ≤ r then p.2.2 pq.1 pq.2 else 0) =
          ∑ pq ∈ (Finset.univ.filter (fun x : P ↦ l ≤ (e.1.symm x).1 + 1 ∧ (e.1.symm x).1 < r)).offDiag,
            p.2.2 pq.1 pq.2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, min_def, max_def]
        have := (e.1.symm x).2; have := (e.1.symm y).2
        constructor <;> intro h <;> split_ifs at h ⊢
        all_goals first | exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h.1⟩ | exact ⟨h.2.2, by omega⟩
      have hKcard : (Finset.univ.filter (fun x : P ↦ l ≤ (e.1.symm x).1 + 1 ∧ (e.1.symm x).1 < r)).card =
          r - l + 1 := by
        have hbij : Finset.univ.filter (fun x : P ↦ l ≤ (e.1.symm x).1 + 1 ∧ (e.1.symm x).1 < r) =
            (Finset.Ico (l - 1) r).attach.map
              ⟨fun k ↦ e.1 ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩,
               fun a b h ↦ Subtype.ext (by have := congrArg Fin.val (e.1.injective h); simpa using this)⟩ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Ico]
          constructor
          · rintro ⟨hx1, hx2⟩
            refine ⟨(e.1.symm x).1, ⟨by omega, hx2⟩, ?_⟩
            convert e.1.apply_symm_apply x
          · rintro ⟨k, ⟨hk1, hk2⟩, hkx⟩
            have : e.1.symm x = ⟨k, by omega⟩ := by
              rw [← hkx]; exact e.1.symm_apply_apply _
            rw [this]; dsimp only; omega
        rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]; omega
      rw [h1, h2, h3]
      simp only [wallFunctional, cvxFunctional]
      have hrc : ((r - l - 1 : ℕ) : ℂ) = ((r - l + 1 : ℕ) : ℂ) - 1 - 1 := by
        have h1' : 1 ≤ r - l := by omega
        push_cast [Nat.cast_sub h1']
        ring
      rw [hrc]; dsimp only [l, r] at hKcard ⊢; rw [hKcard]; ring
  · rw [← Complex.exp_add, ← Complex.exp_add]
    unfold chamberPhi
    congr 1; ring

end PosetWallAssignment

/-! ### Part 4: Theorem 2 — Zero-Spurious-Pole Global Entire Regularization & `posetSelbergExt` -/

section Theorem2

/-- Entire Mellin continuation of a single `(e, T)` chart, regularized by its `n` active walls. -/
noncomputable def chartEntire {P : Type*} [Fintype P] [PartialOrder P]
    (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1)) : ParamSpace P → ℂ :=
  entireMellin (Fintype.card P)
    (fun i p ↦ wallFunctional (wallOfNode e T i) p)
    (chamberPhi e T)

private lemma wallFunctional_affine {P : Type*} [Fintype P] [PartialOrder P] (w : Wall P) :
    ∃ (L : ParamSpace P →L[ℂ] ℂ) (c : ℂ), wallFunctional w = fun p ↦ L p + c := by
  cases w with
  | upper U _ =>
    let f : ParamSpace P →ₗ[ℂ] ℂ :=
      { toFun := fun p ↦ upperFunctional U p
        map_add' := fun p q ↦ by
          simp [upperFunctional, Finset.sum_add_distrib]; ring
        map_smul' := fun c p ↦ by
          simp [upperFunctional, mul_add, Finset.mul_sum] }
    exact ⟨f.toContinuousLinearMap, 0, by ext p; simp [wallFunctional, f]⟩
  | lower D _ =>
    let f : ParamSpace P →ₗ[ℂ] ℂ :=
      { toFun := fun p ↦ lowerFunctional D p
        map_add' := fun p q ↦ by
          simp [lowerFunctional, Finset.sum_add_distrib]; ring
        map_smul' := fun c p ↦ by
          simp [lowerFunctional, mul_add, Finset.mul_sum] }
    exact ⟨f.toContinuousLinearMap, 0, by ext p; simp [wallFunctional, f]⟩
  | cvx K _ =>
    let f : ParamSpace P →ₗ[ℂ] ℂ :=
      { toFun := fun p ↦ ∑ pq ∈ K.offDiag, p.2.2 pq.1 pq.2
        map_add' := fun p q ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c p ↦ by simp [Finset.mul_sum] }
    exact ⟨f.toContinuousLinearMap, (K.card : ℂ) - 1, by
      ext p; simp [wallFunctional, cvxFunctional, f, add_comm]⟩

private lemma chamberPhi_mellinGood {P : Type*} [Fintype P] [PartialOrder P]
    (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1)) :
    MellinGood Unit (ParamSpace P) (Fintype.card P) (fun _ ↦ chamberPhi e T) ∧
    ∀ p : ParamSpace P,
      ContDiffOn ℝ ⊤ (chamberPhi e T p) (mellinBox (Fintype.card P) (bstDelta (Fintype.card P))) := by
  let n := Fintype.card P
  let ι : Type := Fin n ⊕ Fin n ⊕ (Fin n × Fin n) ⊕ Unit
  let a : ι → ParamSpace P → ℂ := fun idx p ↦ match idx with
    | Sum.inl i => p.1 (e.1 i) - 1
    | Sum.inr (Sum.inl i) => p.2.1 (e.1 i) - 1
    | Sum.inr (Sum.inr (Sum.inl ij)) => if ij.1 ≠ ij.2 then p.2.2 (e.1 ij.1) (e.1 ij.2) else 0
    | Sum.inr (Sum.inr (Sum.inr ())) =>
      -((∑ i : Fin n, (p.1 (e.1 i) - 1)) + (∑ i : Fin n, (p.2.1 (e.1 i) - 1)) +
        (∑ pq ∈ (Finset.univ : Finset P).offDiag, p.2.2 pq.1 pq.2) + (n + 1 : ℂ))
  let f : ι → (Fin n → ℝ) → ℝ := fun idx u ↦ match idx with
    | Sum.inl i => Real.log (intervalRem T 0 (i.1 + 1) u)
    | Sum.inr (Sum.inl i) => Real.log (intervalRem T (i.1 + 1) (n + 1) u)
    | Sum.inr (Sum.inr (Sum.inl ij)) =>
      if ij.1 ≠ ij.2 then
        Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u)
      else 0
    | Sum.inr (Sum.inr (Sum.inr ())) => Real.log (intervalRem T 0 (n + 1) u)
  have hdiff_aff : ∀ (g : ParamSpace P → ℂ),
      (∃ (L : ParamSpace P →L[ℂ] ℂ) (c : ℂ), g = fun p ↦ L p + c) →
      Differentiable ℂ g ∧ Continuous (fderiv ℂ g) := fun g ⟨L, c, hg⟩ ↦ by
    subst hg
    refine ⟨L.differentiable.fun_add (differentiable_const c), ?_⟩
    have hfd : fderiv ℂ (fun p ↦ L p + c) = fun _ ↦ L := funext fun p ↦ by
      have hd : HasFDerivAt (fun x ↦ L x + c) (L + 0) p :=
        (ContinuousLinearMap.hasFDerivAt L).add (hasFDerivAt_const c p)
      rw [add_zero] at hd
      exact hd.fderiv
    rw [hfd]; exact continuous_const
  have ha : ∀ j : ι, Differentiable ℂ (a j) ∧ Continuous (fderiv ℂ (a j)) := fun j ↦ by
    rcases j with i | i | ij | ⟨⟩
    · refine hdiff_aff _ ⟨(LinearMap.toContinuousLinearMap
        { toFun := fun p : ParamSpace P ↦ p.1 (e.1 i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }), -1, by ext p; simp [a, sub_eq_add_neg]⟩
    · refine hdiff_aff _ ⟨(LinearMap.toContinuousLinearMap
        { toFun := fun p : ParamSpace P ↦ p.2.1 (e.1 i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }), -1, by ext p; simp [a, sub_eq_add_neg]⟩
    · by_cases hne : ij.1 ≠ ij.2
      · refine hdiff_aff _ ⟨(LinearMap.toContinuousLinearMap
          { toFun := fun p : ParamSpace P ↦ p.2.2 (e.1 ij.1) (e.1 ij.2)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }), 0, by ext p; simp [a, hne]⟩
      · refine hdiff_aff _ ⟨0, 0, by ext p; simp [a, hne]⟩
    · refine hdiff_aff _ ⟨(LinearMap.toContinuousLinearMap
        { toFun := fun p : ParamSpace P ↦
            -((∑ i : Fin n, p.1 (e.1 i)) + (∑ i : Fin n, p.2.1 (e.1 i)) +
              (∑ pq ∈ (Finset.univ : Finset P).offDiag, p.2.2 pq.1 pq.2))
          map_add' := fun p q ↦ by simp [Finset.sum_add_distrib]; ring
          map_smul' := fun c p ↦ by simp [Finset.mul_sum, mul_add] }),
        (n : ℂ) + (n : ℂ) - (n + 1 : ℂ), by
          ext p; dsimp only [a, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]; ring⟩
  have hf : ∀ j : ι, ContDiffOn ℝ ⊤ (f j) (mellinBox n (bstDelta n)) := fun j ↦ by
    rcases j with i | i | ij | ⟨⟩
    · exact contDiffOn_log_intervalRem T (Nat.succ_pos i.1) (by omega)
    · exact contDiffOn_log_intervalRem T (by omega) le_rfl
    · by_cases hne : ij.1 ≠ ij.2
      · change ContDiffOn ℝ ⊤ (fun u ↦ if ij.1 ≠ ij.2 then
            Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u) else 0) _
        simp_rw [if_pos hne]
        have hne' : ij.1.1 ≠ ij.2.1 := fun h ↦ hne (Fin.ext h)
        exact contDiffOn_log_intervalRem T
          (a := min ij.1.1 ij.2.1 + 1) (b := max ij.1.1 ij.2.1 + 1)
          (by omega) (by have := ij.1.2; have := ij.2.2; omega)
      · change ContDiffOn ℝ ⊤ (fun u ↦ if ij.1 ≠ ij.2 then
            Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u) else 0) _
        simp_rw [if_neg hne]
        exact contDiffOn_const
    · exact contDiffOn_log_intervalRem T (Nat.zero_lt_succ n) le_rfl
  have hgood := mellinGood_of_expAffine (bstDelta_pos n) a f (fun _ ↦ (1 : ℝ)) ha hf contDiffOn_const
  have hEq : (fun p u ↦ Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) * ((1 : ℝ) : ℂ)) =
      chamberPhi e T := by
    ext p u
    simp only [Complex.ofReal_one, mul_one, chamberPhi]
    congr 1
    dsimp only [ι]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    dsimp only [a, f]
    have hoff : ∑ ij : Fin n × Fin n,
        (if ij.1 ≠ ij.2 then p.2.2 (e.1 ij.1) (e.1 ij.2) else 0) *
          ((if ij.1 ≠ ij.2 then
            Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u)
            else 0 : ℝ) : ℂ) =
        ∑ pq ∈ (Finset.univ : Finset P).offDiag,
          p.2.2 pq.1 pq.2 *
            (Real.log (intervalRem T
              (min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1)
              (max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1) u) : ℂ) := by
      have hsub : ∑ ij : Fin n × Fin n,
          (if ij.1 ≠ ij.2 then p.2.2 (e.1 ij.1) (e.1 ij.2) else 0) *
            ((if ij.1 ≠ ij.2 then
              Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u)
              else 0 : ℝ) : ℂ) =
          ∑ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
            p.2.2 (e.1 ij.1) (e.1 ij.2) *
              (Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u) : ℂ) := by
        symm
        calc ∑ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
              p.2.2 (e.1 ij.1) (e.1 ij.2) *
                (Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u) : ℂ)
            = ∑ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
                (if ij.1 ≠ ij.2 then p.2.2 (e.1 ij.1) (e.1 ij.2) else 0) *
                  ((if ij.1 ≠ ij.2 then
                    Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u)
                    else 0 : ℝ) : ℂ) :=
              Finset.sum_congr rfl fun ij hij ↦ by simp [(Finset.mem_offDiag.mp hij).2.2]
          _ = ∑ ij : Fin n × Fin n,
                (if ij.1 ≠ ij.2 then p.2.2 (e.1 ij.1) (e.1 ij.2) else 0) *
                  ((if ij.1 ≠ ij.2 then
                    Real.log (intervalRem T (min ij.1.1 ij.2.1 + 1) (max ij.1.1 ij.2.1 + 1) u)
                    else 0 : ℝ) : ℂ) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun ij _ hij ↦ ?_
              have heq : ij.1 = ij.2 := by
                by_contra hne
                exact hij (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
              simp [heq]
      rw [hsub]
      refine Finset.sum_bij (fun ij _ ↦ (e.1 ij.1, e.1 ij.2))
        (fun ij hij ↦ Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun h ↦ (Finset.mem_offDiag.mp hij).2.2 (e.1.injective h)⟩)
        (fun ij₁ _ ij₂ _ h ↦ Prod.ext (e.1.injective (congrArg Prod.fst h)) (e.1.injective (congrArg Prod.snd h)))
        (fun pq hpq ↦ ⟨(e.1.symm pq.1, e.1.symm pq.2),
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            fun h ↦ (Finset.mem_offDiag.mp hpq).2.2 (e.1.symm.injective h)⟩, by simp⟩)
        (fun ij hij ↦ by simp)
    rw [← add_assoc, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hoff) rfl
  have hEq' : (fun (_ : Unit) p u ↦ Complex.exp (∑ j : ι, a j p * (f j u : ℂ)) * ((1 : ℝ) : ℂ)) =
      fun _ ↦ chamberPhi e T := funext fun _ ↦ hEq
  exact ⟨hEq' ▸ hgood.1, fun p ↦ (congrFun hEq p) ▸ hgood.2 p⟩

lemma differentiable_chartEntire {P : Type*} [Fintype P] [PartialOrder P]
    (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1)) :
    Differentiable ℂ (chartEntire e T) :=
  differentiable_entireMellin (Fintype.card P) (bstDelta_pos (Fintype.card P))
    (fun i p ↦ wallFunctional (wallOfNode e T i) p)
    (fun i ↦ wallFunctional_affine (wallOfNode e T i))
    ⟨basePoint P, fun i ↦ mem_posetSelbergTube_iff_wall.mp (basePoint_mem_tube P) _⟩
    (chamberPhi e T)
    (chamberPhi_mellinGood e T).1
    (chamberPhi_mellinGood e T).2

/-- Global zero-spurious-pole entire regularization `Ĩ_P : ParamSpace P → ℂ`. -/
noncomputable def posetSelbergEntire (P : Type*) [Fintype P] [PartialOrder P]
    (p : ParamSpace P) : ℂ :=
  ∑ e : GoodPerm P, ∑ T : IntervalBST 0 (Fintype.card P + 1),
    chartEntire e T p *
      ∏ w ∈ Finset.univ.filter (fun w : Wall P ↦ w ∉ Set.range (wallOfNode e T)),
        (Complex.Gamma (wallFunctional w p))⁻¹

/-- Global meromorphic continuation `I_P^{ext}(p) = Ĩ_P(p) * G_P(p)` on `ParamSpace P`. -/
noncomputable def posetSelbergExt (P : Type*) [Fintype P] [PartialOrder P]
    (p : ParamSpace P) : ℂ :=
  posetSelbergEntire P p * posetSelbergGammaProd P p

/-- `posetSelbergEntire P` is an entire function on `ParamSpace P`. -/
theorem differentiable_posetSelbergEntire (P : Type*) [Fintype P] [PartialOrder P] :
    Differentiable ℂ (posetSelbergEntire P) := by
  unfold posetSelbergEntire
  refine Differentiable.fun_sum fun e _ ↦ Differentiable.fun_sum fun T _ ↦ ?_
  refine (differentiable_chartEntire e T).mul ?_
  have hprod : ∀ s : Finset (Wall P),
      Differentiable ℂ (fun p ↦ ∏ w ∈ s, (Complex.Gamma (wallFunctional w p))⁻¹) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using differentiable_const (1 : ℂ)
    | cons w s hws ih =>
      simp only [Finset.prod_cons]
      exact (Complex.differentiable_one_div_Gamma.comp (differentiable_wallFunctional w)).mul ih
  exact hprod _

/-- On the convergence tube `Ω_P^ℂ`, `I_P^ℂ(p) = Ĩ_P(p) * G_P(p)`. -/
theorem posetSelbergIntegralℂ_eq_entire_mul_gammaProd (P : Type*) [Fintype P] [PartialOrder P]
    {p : ParamSpace P} (hp : p ∈ posetSelbergTube P) :
    posetSelbergIntegralℂ P p = posetSelbergEntire P p * posetSelbergGammaProd P p := by
  let n := Fintype.card P
  have hint_top : IntegrableOn (posetSelbergKernelℂ P p) (MultipleZeta.orderPolytope P) :=
    (integrableOn_orderPolytope_selbergℂ_iff p).mpr hp
  -- Step 1: Decompose `orderPolytope P` into pairwise disjoint linear-extension chambers
  let DiagP : Set (P → ℝ) :=
    ⋃ x : P, ⋃ y : P, ⋃ (_ : x ≠ y), {t : P → ℝ | t x = t y}
  have hDiagP : volume DiagP = 0 :=
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hxy ↦
      MultipleZeta.measure_diag_eq_zero hxy
  let chamberP : GoodPerm P → Set (P → ℝ) := fun e ↦
    {t : P → ℝ | (∀ x, t x ∈ Ioo (0 : ℝ) 1) ∧ ∀ i j : Fin n, i < j → t (e.1 i) < t (e.1 j)}
  have hch_meas : ∀ e : GoodPerm P, MeasurableSet (chamberP e) := fun e ↦ by
    have hEq : chamberP e =
        (⋂ x : P, (fun t : P → ℝ ↦ t x) ⁻¹' Ioo (0 : ℝ) 1) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {t : P → ℝ | t (e.1 i) < t (e.1 j)}) := by
      ext t; simp [chamberP]
    rw [hEq]
    refine (MeasurableSet.iInter fun x ↦ (measurable_pi_apply x) measurableSet_Ioo).inter ?_
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hch_sub : ∀ e : GoodPerm P, chamberP e ⊆ MultipleZeta.orderPolytope P := fun e t ⟨hIoo, hlt⟩ ↦
    ⟨hIoo, fun x y hxy ↦ by
      have := hlt (e.1.symm x) (e.1.symm y) (e.2 _ _ (by simpa using hxy))
      simpa using this⟩
  have hch_disj : Pairwise (Disjoint on chamberP) := by
    intro e₁ e₂ hne
    change Disjoint (chamberP e₁) (chamberP e₂)
    rw [Set.disjoint_left]
    intro t h1 h2
    have hneq_fn : ∃ i : Fin n, e₁.1 i ≠ e₂.1 i := by
      by_contra hall; push Not at hall
      exact hne (Subtype.ext (Equiv.ext hall))
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ e₁.1 i ≠ e₂.1 i
    have hSne : S.Nonempty := let ⟨i, hi⟩ := hneq_fn; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀_ne : e₁.1 i₀ ≠ e₂.1 i₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    let j₁ := e₁.1.symm (e₂.1 i₀)
    let j₂ := e₂.1.symm (e₁.1 i₀)
    have hj₁_gt : i₀ < j₁ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hi₀_ne (by simpa [j₁] using (congrArg e₁.1 heq).symm)
      · have hnot : j₁ ∉ S := fun h ↦ absurd (S.min'_le j₁ h) (not_le.mpr hlt)
        have heq : e₁.1 j₁ = e₂.1 j₁ := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot; exact hnot
        have : e₂.1 i₀ = e₂.1 j₁ := by simpa [j₁] using heq
        exact absurd (e₂.1.injective this) hlt.ne'
    have hj₂_gt : i₀ < j₂ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hi₀_ne (by simpa [j₂] using congrArg e₂.1 heq)
      · have hnot : j₂ ∉ S := fun h ↦ absurd (S.min'_le j₂ h) (not_le.mpr hlt)
        have heq : e₁.1 j₂ = e₂.1 j₂ := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot; exact hnot
        have : e₁.1 i₀ = e₁.1 j₂ := by simpa [j₂] using heq.symm
        exact absurd (e₁.1.injective this) hlt.ne'
    have hlt1 : t (e₁.1 i₀) < t (e₂.1 i₀) := by simpa [j₁] using h1.2 i₀ j₁ hj₁_gt
    have hlt2 : t (e₂.1 i₀) < t (e₁.1 i₀) := by simpa [j₂] using h2.2 i₀ j₂ hj₂_gt
    linarith
  have hop_ae : (MultipleZeta.orderPolytope P : Set (P → ℝ)) =ᵐ[volume]
      ⋃ e : GoodPerm P, chamberP e := by
    have hsub1 : (⋃ e : GoodPerm P, chamberP e) ⊆ MultipleZeta.orderPolytope P :=
      Set.iUnion_subset hch_sub
    have hsub2 : MultipleZeta.orderPolytope P \ (⋃ e : GoodPerm P, chamberP e) ⊆ DiagP := by
      intro t ⟨ht, hnot⟩
      by_contra hnotD
      have hinj : ∀ x y : P, x ≠ y → t x ≠ t y := fun x y hxy heq ↦
        hnotD (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hxy, heq⟩⟩⟩)
      let e₀ := Fintype.equivFin P
      let π := Tuple.sort (t ∘ e₀.symm)
      let e' : Fin n ≃ P := π.trans e₀.symm
      have he' : ∀ i j : Fin n, e' j < e' i → i < j := fun i j hij ↦ by
        have ht_lt : t (e' i) < t (e' j) := ht.2 (e' i) (e' j) hij
        have ht_mono : Monotone (t ∘ e₀.symm ∘ π) := Tuple.monotone_sort (t ∘ e₀.symm)
        by_contra hji; push Not at hji
        exact absurd (ht_mono hji) (not_le.mpr ht_lt)
      refine hnot (Set.mem_iUnion.mpr ⟨⟨e', he'⟩, ht.1, fun i j hij ↦ ?_⟩)
      have ht_mono : Monotone (t ∘ e₀.symm ∘ π) := Tuple.monotone_sort (t ∘ e₀.symm)
      exact lt_of_le_of_ne (ht_mono hij.le) (hinj (e' i) (e' j) (e'.injective.ne hij.ne))
    exact ae_eq_set.mpr
      ⟨measure_mono_null hsub2 hDiagP, by rw [Set.diff_eq_empty.mpr hsub1]; simp⟩
  unfold posetSelbergIntegralℂ posetSelbergEntire
  rw [setIntegral_congr_set hop_ae,
    show (⋃ e : GoodPerm P, chamberP e) = ⋃ e ∈ (Finset.univ : Finset (GoodPerm P)), chamberP e by simp,
    integral_biUnion_finset Finset.univ (fun e _ ↦ hch_meas e)
      (fun e₁ _ e₂ _ hne ↦ hch_disj hne)
      (fun e _ ↦ hint_top.mono_set (hch_sub e))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  -- Step 2: Pull back `chamberP e` to `gapSimplex n` along `(piCongrLeft e) ∘ toU n`
  let Ψ : (Fin n → ℝ) ≃ᵐ (P → ℝ) := (toU n).trans (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.1)
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e.1).comp (toU_measurePreserving n)
  have hΨ_apply : ∀ (Δ : Fin n → ℝ) (x : P), Ψ Δ x = toU n Δ (e.1.symm x) := fun Δ x ↦ by
    have h := Equiv.piCongrLeft_apply (fun _ ↦ ℝ) e.1 (toU n Δ) x
    simpa [Ψ, MeasurableEquiv.coe_piCongrLeft] using h
  have hΨ_pre : Ψ ⁻¹' chamberP e = gapSimplex n := by
    ext Δ
    simp only [Set.mem_preimage, chamberP, Set.mem_setOf_eq, hΨ_apply]
    rw [← toU_mem_simplex_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ by simpa using h1 (e.1 i), fun {i j} hij ↦ by simpa using h2 i j hij⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun x ↦ h1 (e.1.symm x), fun i j hij ↦ by simpa using h2 hij⟩
  have hint_ch : IntegrableOn (posetSelbergKernelℂ P p) (chamberP e) :=
    hint_top.mono_set (hch_sub e)
  have hpull_simp :
      ∫ t in chamberP e, posetSelbergKernelℂ P p t =
        ∫ Δ in gapSimplex n, posetSelbergKernelℂ P p (fun x ↦ toU n Δ (e.1.symm x)) := by
    rw [← hΨ_mp.setIntegral_preimage_emb Ψ.measurableEmbedding, hΨ_pre]
    refine setIntegral_congr_fun (measurableSet_gapSimplex n) fun Δ _ ↦ ?_
    congr 1; ext x; exact hΨ_apply Δ x
  rw [hpull_simp, setIntegral_congr_set (gapSimplex_ae_eq_iUnion_regions n),
    show (⋃ T : IntervalBST 0 (n + 1), gapSimplexRegion n T) =
      ⋃ T ∈ (Finset.univ : Finset (IntervalBST 0 (n + 1))), gapSimplexRegion n T by simp]
  have hint_simp : IntegrableOn (fun Δ ↦ posetSelbergKernelℂ P p (fun x ↦ toU n Δ (e.1.symm x)))
      (gapSimplex n) := by
    have h1 : IntegrableOn (posetSelbergKernelℂ P p ∘ Ψ) (gapSimplex n) := by
      rw [← hΨ_pre]
      exact (hΨ_mp.integrableOn_comp_preimage Ψ.measurableEmbedding).mpr hint_ch
    refine h1.congr_fun (fun Δ _ ↦ ?_) (measurableSet_gapSimplex n)
    change posetSelbergKernelℂ P p (Ψ Δ) = _
    congr 1; ext x; exact hΨ_apply Δ x
  rw [integral_biUnion_finset Finset.univ (fun T _ ↦ measurableSet_gapSimplexRegion n T)
    (fun T₁ _ T₂ _ hne ↦ pairwise_disjoint_gapSimplexRegion n hne)
    (fun T _ ↦ hint_simp.mono_set fun _ h ↦ h.1)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  -- Step 3: Pull back `gapSimplexRegion n T` to `(0, 1)^n` along `treeChart n T`
  have hint_reg : Integrable (fun Δ ↦ posetSelbergKernelℂ P p (fun x ↦ toU n Δ (e.1.symm x)))
      (volume.restrict (gapSimplexRegion n T)) :=
    hint_simp.mono_set fun _ h ↦ h.1
  rw [← map_treeChart_eq_restrict_gapSimplexRegion n T] at hint_reg ⊢
  rw [integral_map (measurable_treeChart n T).aemeasurable hint_reg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun u ↦ ENNReal.ofReal (treeChartJacReal n T u)) from
        ENNReal.measurable_ofReal.comp (measurable_treeChartJacReal n T))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr_u :
      ∫ u in Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1),
        (ENNReal.ofReal (treeChartJacReal n T u)).toReal •
          posetSelbergKernelℂ P p (fun x ↦ toU n (treeChart n T u) (e.1.symm x)) =
      ∫ u in Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1),
        (∏ i : Fin n, (u i : ℂ) ^ (wallFunctional (wallOfNode e T i) p - 1)) * chamberPhi e T p u := by
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun u hu ↦ ?_
    rw [ENNReal.toReal_ofReal (treeChartJacReal_pos T hu).le, Complex.real_smul, mul_comm]
    exact monomialized_kernel_eq e T p hu
  rw [hcongr_u]
  -- Step 4: Identify with `chartEntire e T p * ∏_{w ∉ range} Γ(L_w)⁻¹ * G_P(p)`
  have hchart_eq := entireMellin_eq_integral n (bstDelta_pos n)
    (fun i p ↦ wallFunctional (wallOfNode e T i) p)
    (fun i ↦ wallFunctional_affine (wallOfNode e T i))
    ⟨basePoint P, fun i ↦ mem_posetSelbergTube_iff_wall.mp (basePoint_mem_tube P) _⟩
    (chamberPhi e T)
    (chamberPhi_mellinGood e T).1
    (chamberPhi_mellinGood e T).2
    (fun i ↦ mem_posetSelbergTube_iff_wall.mp hp (wallOfNode e T i))
  change _ = chartEntire e T p *
    (∏ w ∈ Finset.univ.filter (fun w : Wall P ↦ w ∉ Set.range (wallOfNode e T)),
      (Complex.Gamma (wallFunctional w p))⁻¹) * posetSelbergGammaProd P p
  unfold chartEntire
  rw [hchart_eq, posetSelbergGammaProd_eq_prod_wall]
  have hGamma_ne : ∀ w : Wall P, Complex.Gamma (wallFunctional w p) ≠ 0 := fun w ↦
    Complex.Gamma_ne_zero_of_re_pos (mem_posetSelbergTube_iff_wall.mp hp w)
  have hsplit : (∏ w : Wall P, Complex.Gamma (wallFunctional w p)) =
      (∏ i : Fin n, Complex.Gamma (wallFunctional (wallOfNode e T i) p)) *
      (∏ w ∈ Finset.univ.filter (fun w : Wall P ↦ w ∉ Set.range (wallOfNode e T)),
        Complex.Gamma (wallFunctional w p)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun w : Wall P ↦ w ∈ Set.range (wallOfNode e T))]
    congr 1
    symm
    refine Finset.prod_bij (fun i _ ↦ wallOfNode e T i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩)
      (fun _ _ _ _ h ↦ wallOfNode_injective e T h)
      (fun w hw ↦ by
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hw).2
        exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit]
  have hinv1 : (∏ i : Fin n, (Complex.Gamma (wallFunctional (wallOfNode e T i) p))⁻¹) *
      (∏ i : Fin n, Complex.Gamma (wallFunctional (wallOfNode e T i) p)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hGamma_ne _)
  have hinv2 : (∏ w ∈ Finset.univ.filter (fun w : Wall P ↦ w ∉ Set.range (wallOfNode e T)),
        (Complex.Gamma (wallFunctional w p))⁻¹) *
      (∏ w ∈ Finset.univ.filter (fun w : Wall P ↦ w ∉ Set.range (wallOfNode e T)),
        Complex.Gamma (wallFunctional w p)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ ↦ inv_mul_cancel₀ (hGamma_ne w)
  set A := ∏ i : Fin n, (Complex.Gamma (wallFunctional (wallOfNode e T i) p))⁻¹
  set B := ∏ i : Fin n, Complex.Gamma (wallFunctional (wallOfNode e T i) p)
  set C := ∏ w ∈ Finset.univ.filter (fun w : Wall P ↦ w ∉ Set.range (wallOfNode e T)),
      (Complex.Gamma (wallFunctional w p))⁻¹
  set D := ∏ w ∈ Finset.univ.filter (fun w : Wall P ↦ w ∉ Set.range (wallOfNode e T)),
      Complex.Gamma (wallFunctional w p)
  set I := ∫ u in Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1),
      (∏ i : Fin n, (u i : ℂ) ^ (wallFunctional (wallOfNode e T i) p - 1)) * chamberPhi e T p u
  calc I = (A * B) * (C * D) * I := by rw [hinv1, hinv2]; ring
    _ = A * I * C * (B * D) := by ring

/-- **Theorem 2 (Zero-Spurious-Pole Global Entire Regularization & Meromorphic Continuation)**:
There exists a unique entire function `Ĩ_P : ParamSpace P → ℂ` (`Differentiable ℂ Ĩ_P`) such that
for every `p ∈ posetSelbergTube P`, `posetSelbergIntegralℂ P p = Ĩ_P p * posetSelbergGammaProd P p`. -/
theorem existsUnique_entire_posetSelberg_regularization
    (P : Type*) [Fintype P] [PartialOrder P] :
    ∃! F : ParamSpace P → ℂ,
      Differentiable ℂ F ∧
      ∀ p ∈ posetSelbergTube P, posetSelbergIntegralℂ P p = F p * posetSelbergGammaProd P p := by
  refine ⟨posetSelbergEntire P,
    ⟨differentiable_posetSelbergEntire P, fun p hp ↦ posetSelbergIntegralℂ_eq_entire_mul_gammaProd P hp⟩,
    fun F ⟨hF_diff, hF_eq⟩ ↦ ?_⟩
  have hEqOn : Set.EqOn F (posetSelbergEntire P) (posetSelbergTube P) := fun p hp ↦ by
    have h1 := hF_eq p hp
    have h2 := posetSelbergIntegralℂ_eq_entire_mul_gammaProd P hp
    have hG_ne : posetSelbergGammaProd P p ≠ 0 := by
      rw [posetSelbergGammaProd_eq_prod_wall]
      exact Finset.prod_ne_zero_iff.mpr fun w _ ↦
        Complex.Gamma_ne_zero_of_re_pos (mem_posetSelbergTube_iff_wall.mp hp w)
    exact mul_right_cancel₀ hG_ne (h1.symm.trans h2)
  have hDiff_sub : Differentiable ℂ (fun p ↦ F p - posetSelbergEntire P p) :=
    hF_diff.sub (differentiable_posetSelbergEntire P)
  ext p
  let line : ℂ → ParamSpace P := fun z ↦ basePoint P + z • (p - basePoint P)
  have hline_diff : Differentiable ℂ line :=
    (differentiable_const (basePoint P)).add (differentiable_id.smul_const (p - basePoint P))
  let g : ℂ → ℂ := fun z ↦ F (line z) - posetSelbergEntire P (line z)
  have hg_diff : Differentiable ℂ g := hDiff_sub.comp hline_diff
  have hg_anal : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ hg_diff.analyticAt z
  have hU_nhds : line ⁻¹' posetSelbergTube P ∈ 𝓝 (0 : ℂ) := by
    refine hline_diff.continuous.continuousAt.preimage_mem_nhds ?_
    simpa [line] using (isOpen_posetSelbergTube P).mem_nhds (basePoint_mem_tube P)
  have hg_zero : ∀ z ∈ Set.univ, g z = 0 :=
    hg_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ (0 : ℂ))
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨line ⁻¹' posetSelbergTube P, hU_nhds,
        fun z hz ↦ sub_eq_zero.mpr (hEqOn hz)⟩)
  have h1 := hg_zero 1 (Set.mem_univ 1)
  simpa [g, line, sub_eq_zero] using h1

lemma posetSelbergExt_eq_integral (P : Type*) [Fintype P] [PartialOrder P]
    {p : ParamSpace P} (hp : p ∈ posetSelbergTube P) :
    posetSelbergExt P p = posetSelbergIntegralℂ P p :=
  (posetSelbergIntegralℂ_eq_entire_mul_gammaProd P hp).symm

end Theorem2

end PosetSelbergMeromorphic


