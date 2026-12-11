import Helper
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Interval Binary Search Trees (Cartesian Trees) & Zero-Determinant Jacobians

Provides:
1. `IntervalBST l r`: binary search trees covering the half-open integer interval `[l, r)`,
   with `Fintype`, subtree intervals, LCA monomialization, and unique partition of
   injective vectors `v : ℕ → ℝ`.
2. Projective change of variables on `gapSimplex n` (by induction on `n`, zero determinants):
   `Measure.map (projMap n) ((volume.restrict (0, ∞)^n).withDensity (1 + ∑ w)^{-(n+1)}) =
      volume.restrict (gapSimplex n)`.
3. Tree-scaling change of variables on `IntervalBST l r` (by structural induction on `T`,
   using only `Measure.addHaar_smul` and Tonelli).
-/

open MeasureTheory Set BigOperators Filter Topology PosetSelbergHelper
open scoped Classical ENNReal Pointwise

namespace PosetSelbergCartesian

/-! ### Part 1: Half-open Interval Binary Search Trees `IntervalBST l r` -/

/-- Binary search tree covering the half-open integer interval `[l, r)`. -/
inductive IntervalBST : ℕ → ℕ → Type
  | empty (l : ℕ) : IntervalBST l l
  | node {l r : ℕ} (root : ℕ) (hl : l ≤ root) (hr : root < r)
      (left : IntervalBST l root) (right : IntervalBST (root + 1) r) : IntervalBST l r

namespace IntervalBST

lemma le_of_tree {l r : ℕ} (T : IntervalBST l r) : l ≤ r := by
  cases T with
  | empty _ => exact le_rfl
  | node root hl hr _ _ => omega

/-- Equivalence splitting `IntervalBST l r` for `l < r` at the root. -/
def splitEquiv {l r : ℕ} (h : l < r) :
    IntervalBST l r ≃
      Σ root : {k : ℕ // k ∈ Finset.Ico l r}, IntervalBST l root.1 × IntervalBST (root.1 + 1) r where
  toFun
    | .node rt hl hr left right => ⟨⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩, left, right⟩
    | .empty _ => absurd h (lt_irrefl _)
  invFun := fun ⟨⟨rt, hrt⟩, left, right⟩ ↦
    .node rt (Finset.mem_Ico.mp hrt).1 (Finset.mem_Ico.mp hrt).2 left right
  left_inv T := by
    cases T with
    | empty _ => exact absurd h (lt_irrefl _)
    | node _ _ _ _ _ => rfl
  right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl

/-- `IntervalBST l l` is a subsingleton (only `empty l`). -/
def emptyEquiv (l : ℕ) : IntervalBST l l ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := .empty l
  left_inv T := by
    cases T with
    | empty _ => rfl
    | node _ hl hr _ _ => omega
  right_inv _ := rfl

/-- `Fintype` instance on `IntervalBST l r` by strong induction on `r - l`. -/
noncomputable def fintypeAux : ∀ (d : ℕ) (l r : ℕ), r - l = d → Fintype (IntervalBST l r)
  | 0, l, r, hd =>
    if h : l = r then
      h ▸ Fintype.ofEquiv PUnit.{1} (emptyEquiv l).symm
    else
      ⟨∅, fun T ↦ absurd (le_antisymm T.le_of_tree (by omega)) h⟩
  | d + 1, l, r, hd =>
    if h : l < r then
      letI : ∀ rt : {k : ℕ // k ∈ Finset.Ico l r}, Fintype (IntervalBST l rt.1) := fun rt ↦
        have hlt : rt.1 - l < d + 1 := by
          have := Finset.mem_Ico.mp rt.2; omega
        fintypeAux (rt.1 - l) l rt.1 rfl
      letI : ∀ rt : {k : ℕ // k ∈ Finset.Ico l r}, Fintype (IntervalBST (rt.1 + 1) r) := fun rt ↦
        have hlt : r - (rt.1 + 1) < d + 1 := by
          have := Finset.mem_Ico.mp rt.2; omega
        fintypeAux (r - (rt.1 + 1)) (rt.1 + 1) r rfl
      Fintype.ofEquiv
        (Σ rt : {k : ℕ // k ∈ Finset.Ico l r}, IntervalBST l rt.1 × IntervalBST (rt.1 + 1) r)
        (splitEquiv h).symm
    else
      ⟨∅, fun T ↦ absurd T.le_of_tree (by omega)⟩

noncomputable instance instFintype (l r : ℕ) : Fintype (IntervalBST l r) :=
  fintypeAux (r - l) l r rfl

/-- The root of a non-empty `IntervalBST l r` (`l < r`). -/
def root {l r : ℕ} : IntervalBST l r → l < r → ℕ
  | .node rt _ _ _ _, _ => rt
  | .empty _, h => absurd h (lt_irrefl _)

lemma root_ge {l r : ℕ} (T : IntervalBST l r) (h : l < r) : l ≤ T.root h := by
  cases T with
  | empty _ => exact absurd h (lt_irrefl _)
  | node _ hl _ _ _ => exact hl

lemma root_lt {l r : ℕ} (T : IntervalBST l r) (h : l < r) : T.root h < r := by
  cases T with
  | empty _ => exact absurd h (lt_irrefl _)
  | node _ _ hr _ _ => exact hr

/-- Subtree half-open interval `(l_j, r_j)` of node `j ∈ [l, r)` in `T`. -/
def subInterval {l r : ℕ} : IntervalBST l r → ℕ → ℕ × ℕ
  | .empty _, _ => (0, 0)
  | .node rt _ _ left right, j =>
    if j < rt then left.subInterval j
    else if j = rt then (l, r)
    else right.subInterval j

lemma subInterval_bounds {l r : ℕ} (T : IntervalBST l r) {j : ℕ} (hlj : l ≤ j) (hjr : j < r) :
    l ≤ (T.subInterval j).1 ∧ (T.subInterval j).1 ≤ j ∧
    j < (T.subInterval j).2 ∧ (T.subInterval j).2 ≤ r := by
  induction T with
  | empty _ => omega
  | @node l r rt hl hr left right ihl ihr =>
    unfold subInterval
    split_ifs with h1 h2
    · obtain ⟨a, b, c, d⟩ := ihl hlj h1
      exact ⟨a, b, c, by omega⟩
    · subst h2
      exact ⟨le_rfl, hl, hr, le_rfl⟩
    · obtain ⟨a, b, c, d⟩ := ihr (by omega) hjr
      exact ⟨by omega, b, c, d⟩

lemma subInterval_root {l r : ℕ} (T : IntervalBST l r) (h : l < r) :
    T.subInterval (T.root h) = (l, r) := by
  cases T with
  | empty _ => exact absurd h (lt_irrefl _)
  | node rt _ _ _ _ => simp [root, subInterval]

lemma subInterval_eq_root_iff {l r : ℕ} (T : IntervalBST l r) (h : l < r)
    {j : ℕ} (hlj : l ≤ j) (hjr : j < r) :
    T.subInterval j = (l, r) ↔ j = T.root h := by
  cases T with
  | empty _ => exact absurd h (lt_irrefl _)
  | @node l r rt hl hr left right =>
    simp only [root, subInterval]
    split_ifs with h1 h2
    · constructor
      · intro heq
        have hb := left.subInterval_bounds hlj h1
        rw [heq] at hb; omega
      · intro hj; omega
    · simp [h2]
    · constructor
      · intro heq
        have hb := right.subInterval_bounds (by omega) hjr
        rw [heq] at hb; omega
      · intro hj; omega

/-- Two distinct nodes in `T` have distinct subtree intervals. -/
lemma subInterval_injective {l r : ℕ} (T : IntervalBST l r)
    {j₁ j₂ : ℕ} (h₁ : l ≤ j₁ ∧ j₁ < r) (h₂ : l ≤ j₂ ∧ j₂ < r)
    (heq : T.subInterval j₁ = T.subInterval j₂) : j₁ = j₂ := by
  induction T with
  | empty _ => omega
  | @node l r rt hl hr left right ihl ihr =>
    unfold subInterval at heq
    by_cases h1lt : j₁ < rt
    · simp only [h1lt, ↓reduceIte] at heq
      have hb1 := left.subInterval_bounds h₁.1 h1lt
      by_cases h2lt : j₂ < rt
      · simp only [h2lt, ↓reduceIte] at heq
        exact ihl ⟨h₁.1, h1lt⟩ ⟨h₂.1, h2lt⟩ heq
      · by_cases h2eq : j₂ = rt
        · subst h2eq; simp only [lt_irrefl, ↓reduceIte] at heq; rw [heq] at hb1; omega
        · simp only [h2lt, h2eq, ↓reduceIte] at heq
          have hb2 := right.subInterval_bounds (by omega) h₂.2
          rw [heq] at hb1; omega
    · by_cases h1eq : j₁ = rt
      · subst h1eq; simp only [lt_irrefl, ↓reduceIte] at heq
        by_cases h2lt : j₂ < j₁
        · simp only [h2lt, ↓reduceIte] at heq
          have hb2 := left.subInterval_bounds h₂.1 h2lt
          rw [← heq] at hb2; omega
        · by_cases h2eq : j₂ = j₁
          · omega
          · simp only [h2lt, h2eq, ↓reduceIte] at heq
            have hb2 := right.subInterval_bounds (by omega) h₂.2
            rw [← heq] at hb2; omega
      · simp only [h1lt, h1eq, ↓reduceIte] at heq
        have hb1 := right.subInterval_bounds (by omega) h₁.2
        by_cases h2lt : j₂ < rt
        · simp only [h2lt, ↓reduceIte] at heq
          have hb2 := left.subInterval_bounds h₂.1 h2lt
          rw [heq] at hb1; omega
        · by_cases h2eq : j₂ = rt
          · subst h2eq; simp only [lt_irrefl, ↓reduceIte] at heq; rw [heq] at hb1; omega
          · simp only [h2lt, h2eq, ↓reduceIte] at heq
            exact ihr ⟨by omega, h₁.2⟩ ⟨by omega, h₂.2⟩ heq

/-- `j` is an ancestor of `k` in `T` iff `k ∈ I_T(j)`. -/
def isAnc {l r : ℕ} (T : IntervalBST l r) (j k : ℕ) : Prop :=
  (T.subInterval j).1 ≤ k ∧ k < (T.subInterval j).2

lemma isAnc_self {l r : ℕ} (T : IntervalBST l r) {j : ℕ} (hlj : l ≤ j) (hjr : j < r) :
    T.isAnc j j := by
  have hb := T.subInterval_bounds hlj hjr
  exact ⟨hb.2.1, hb.2.2.1⟩

lemma isAnc_antisymm {l r : ℕ} (T : IntervalBST l r) {j m : ℕ}
    (hlj : l ≤ j) (hjr : j < r) (hlm : l ≤ m) (hmr : m < r)
    (hjm : T.isAnc j m) (hmj : T.isAnc m j) : j = m := by
  induction T with
  | empty _ => omega
  | @node l r rt hl hr left right ihl ihr =>
    unfold isAnc subInterval at hjm hmj
    by_cases hj1 : j < rt
    · simp only [hj1, ↓reduceIte] at hjm
      have hbj := left.subInterval_bounds hlj hj1
      have hm1 : m < rt := by omega
      simp only [hm1, ↓reduceIte] at hmj
      exact ihl hlj hj1 hlm hm1 hjm hmj
    · by_cases hj2 : j = rt
      · subst hj2
        by_cases hm1 : m < j
        · simp only [hm1, ↓reduceIte] at hmj
          have hbm := left.subInterval_bounds hlm hm1; omega
        · by_cases hm2 : m = j
          · exact hm2.symm
          · simp only [hm1, hm2, ↓reduceIte] at hmj
            have hbm := right.subInterval_bounds (by omega) hmr; omega
      · simp only [hj1, hj2, ↓reduceIte] at hjm
        have hbj := right.subInterval_bounds (by omega) hjr
        have hm1 : ¬ m < rt := by omega
        have hm2 : m ≠ rt := by omega
        simp only [hm1, hm2, ↓reduceIte] at hmj
        exact ihr (by omega) hjr (by omega) hmr hjm hmj

/-- Lowest common ancestor of a non-empty half-open interval `[a, b)` (`l ≤ a < b ≤ r`). -/
def lca {l r : ℕ} : IntervalBST l r → ℕ → ℕ → ℕ
  | .empty _, a, _ => a
  | .node rt _ _ left right, a, b =>
    if b ≤ rt then left.lca a b
    else if rt < a then right.lca a b
    else rt

lemma lca_mem {l r : ℕ} (T : IntervalBST l r) {a b : ℕ} (hla : l ≤ a) (hab : a < b) (hbr : b ≤ r) :
    a ≤ T.lca a b ∧ T.lca a b < b := by
  induction T with
  | empty _ => omega
  | @node l r rt hl hr left right ihl ihr =>
    unfold lca
    split_ifs with h1 h2
    · exact ihl hla h1
    · exact ihr (by omega) hbr
    · omega

/-- Key LCA monomialization lemma: for any node `j ∈ [l, r)` and any interval `[a, b) ⊆ [l, r)`
with `a < b`, `j` is an ancestor of `lca T a b` iff `[a, b) ⊆ I_T(j)`. -/
lemma isAnc_lca_iff {l r : ℕ} (T : IntervalBST l r) {j a b : ℕ}
    (hlj : l ≤ j) (hjr : j < r) (hla : l ≤ a) (hab : a < b) (hbr : b ≤ r) :
    T.isAnc j (T.lca a b) ↔ ((T.subInterval j).1 ≤ a ∧ b ≤ (T.subInterval j).2) := by
  induction T with
  | empty _ => omega
  | @node l r rt hl hr left right ihl ihr =>
    unfold isAnc subInterval lca
    by_cases hj1 : j < rt
    · simp only [hj1, ↓reduceIte]
      split_ifs with h1 h2
      · exact ihl hlj hj1 hla h1
      · have hbm := right.lca_mem (by omega) hab hbr
        have hbj := left.subInterval_bounds hlj hj1
        constructor <;> intro h <;> omega
      · have hbj := left.subInterval_bounds hlj hj1
        constructor <;> intro h <;> omega
    · by_cases hj2 : j = rt
      · subst hj2
        simp only [lt_irrefl, ↓reduceIte]
        have hlm := (IntervalBST.node j hl hr left right).lca_mem hla hab hbr
        unfold lca at hlm
        constructor
        · intro _; exact ⟨hla, hbr⟩
        · intro _; exact ⟨by omega, by omega⟩
      · simp only [hj1, hj2, ↓reduceIte]
        split_ifs with h1 h2
        · have hbm := left.lca_mem hla hab h1
          have hbj := right.subInterval_bounds (by omega) hjr
          constructor <;> intro h <;> omega
        · exact ihr (by omega) hjr (by omega) hbr
        · have hbj := right.subInterval_bounds (by omega) hjr
          constructor <;> intro h <;> omega

/-- Region of vectors `v : ℕ → ℝ` whose Cartesian tree on `[l, r)` is `T`:
every node `j ∈ [l, r)` is strictly larger than all its strict descendants. -/
def inRegion {l r : ℕ} : IntervalBST l r → (ℕ → ℝ) → Prop
  | .empty _, _ => True
  | .node rt _ _ left right, v =>
    (∀ k, l ≤ k → k < r → k ≠ rt → v k < v rt) ∧ left.inRegion v ∧ right.inRegion v

lemma existsUnique_inRegion {l r : ℕ} (hlr : l ≤ r) {v : ℕ → ℝ}
    (hinj : ∀ a b, l ≤ a → a < r → l ≤ b → b < r → v a = v b → a = b) :
    ∃! T : IntervalBST l r, T.inRegion v := by
  suffices h : ∀ d l r, r - l = d → l ≤ r →
      (∀ a b, l ≤ a → a < r → l ≤ b → b < r → v a = v b → a = b) →
      ∃! T : IntervalBST l r, T.inRegion v from
    h (r - l) l r rfl hlr hinj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro l r hd hlr hinj
    cases d with
    | zero =>
      have heq : l = r := by omega
      subst heq
      refine ⟨.empty l, trivial, fun T _ ↦ ?_⟩
      cases T with
      | empty _ => rfl
      | node _ hl hr _ _ => omega
    | succ d =>
      have hlt : l < r := by omega
      let S : Finset ℕ := Finset.Ico l r
      have hS : S.Nonempty := ⟨l, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
      obtain ⟨rt, hrt_mem, hrt_max⟩ := S.exists_max_image v hS
      obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hrt_mem
      obtain ⟨Tl, hTl, hTl_uniq⟩ := ih (rt - l) (by omega) l rt rfl hl
        (fun a b ha1 ha2 hb1 hb2 heq ↦ hinj a b ha1 (by omega) hb1 (by omega) heq)
      obtain ⟨Tr, hTr, hTr_uniq⟩ := ih (r - (rt + 1)) (by omega) (rt + 1) r rfl (by omega)
        (fun a b ha1 ha2 hb1 hb2 heq ↦ hinj a b (by omega) ha2 (by omega) hb2 heq)
      refine ⟨.node rt hl hr Tl Tr, ⟨fun k hk1 hk2 hkne ↦ ?_, hTl, hTr⟩, fun T hT ↦ ?_⟩
      · have hle : v k ≤ v rt := hrt_max k (Finset.mem_Ico.mpr ⟨hk1, hk2⟩)
        exact lt_of_le_of_ne hle fun heq ↦ hkne (hinj k rt hk1 hk2 hl hr heq)
      · cases T with
        | empty _ => omega
        | node rt' hl' hr' Tl' Tr' =>
          obtain ⟨hmax', hTl', hTr'⟩ := hT
          have hrt_eq : rt' = rt := by
            by_contra hne
            have h1 : v rt < v rt' := hmax' rt hl hr (Ne.symm hne)
            have h2 : v rt' ≤ v rt := hrt_max rt' (Finset.mem_Ico.mpr ⟨hl', hr'⟩)
            linarith
          subst hrt_eq
          have h1 := hTl_uniq Tl' hTl'
          have h2 := hTr_uniq Tr' hTr'
          subst h1; subst h2; rfl

/-- Tree weight `w_T(u)` of node `k ∈ [l, r)` for ratio parameters `u : ℕ → ℝ`:
product of `u j` over all non-root ancestors `j` of `k` in `T`. -/
noncomputable def treeWeight {l r : ℕ} (T : IntervalBST l r) (h : l < r) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ (Finset.Ico l r).filter (fun j ↦ j ≠ T.root h ∧ T.isAnc j k), u j

lemma treeWeight_root {l r : ℕ} (T : IntervalBST l r) (h : l < r) (u : ℕ → ℝ) :
    T.treeWeight h u (T.root h) = 1 := by
  unfold treeWeight
  have hfilt : (Finset.Ico l r).filter (fun j ↦ j ≠ T.root h ∧ T.isAnc j (T.root h)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hj1, hj2⟩ hjne hanc
    have hrt_anc : T.isAnc (T.root h) j := by
      unfold isAnc; rw [T.subInterval_root h]; exact ⟨hj1, hj2⟩
    exact hjne (T.isAnc_antisymm hj1 hj2 (T.root_ge h) (T.root_lt h) hanc hrt_anc)
  rw [hfilt, Finset.prod_empty]

lemma treeWeight_pos {l r : ℕ} (T : IntervalBST l r) (h : l < r) {u : ℕ → ℝ}
    (hu : ∀ j, l ≤ j → j < r → j ≠ T.root h → 0 < u j)
    {k : ℕ} : 0 < T.treeWeight h u k := by
  unfold treeWeight
  refine Finset.prod_pos fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
  exact hu j hj.1.1 hj.1.2 hj.2.1

/-- Recursive relation for `treeWeight` on left child. -/
lemma treeWeight_node_left {l r rt : ℕ} (hl : l ≤ rt) (hr : rt < r)
    (left : IntervalBST l rt) (right : IntervalBST (rt + 1) r)
    (u : ℕ → ℝ) {k : ℕ} (hlk : l ≤ k) (hkrt : k < rt) :
    (IntervalBST.node rt hl hr left right).treeWeight (by omega) u k =
      u (left.root (by omega)) * left.treeWeight (by omega) u k := by
  unfold treeWeight
  have hlt_l : l < rt := by omega
  have hrl_ge := left.root_ge hlt_l
  have hrl_lt := left.root_lt hlt_l
  have hfilt : (Finset.Ico l r).filter
        (fun j ↦ j ≠ (IntervalBST.node rt hl hr left right).root (by omega) ∧
          (IntervalBST.node rt hl hr left right).isAnc j k) =
      insert (left.root hlt_l) ((Finset.Ico l rt).filter
        (fun j ↦ j ≠ left.root hlt_l ∧ left.isAnc j k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    change (l ≤ j ∧ j < r) ∧ j ≠ rt ∧
        ((if j < rt then left.subInterval j else if j = rt then (l, r) else right.subInterval j).1 ≤ k ∧
          k < (if j < rt then left.subInterval j else if j = rt then (l, r) else right.subInterval j).2) ↔
      j = left.root hlt_l ∨ (l ≤ j ∧ j < rt) ∧ j ≠ left.root hlt_l ∧ left.isAnc j k
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hjne, hanc⟩
      by_cases hjlt : j < rt
      · simp only [hjlt, ↓reduceIte] at hanc
        by_cases hjrl : j = left.root hlt_l
        · exact Or.inl hjrl
        · exact Or.inr ⟨⟨hj1, hjlt⟩, hjrl, hanc⟩
      · simp only [hjlt, hjne, ↓reduceIte] at hanc
        have hb := right.subInterval_bounds (by omega) hj2; omega
    · rintro (rfl | ⟨⟨hj1, hj2⟩, hjne, hanc⟩)
      · refine ⟨⟨hrl_ge, by omega⟩, by omega, ?_⟩
        simp only [hrl_lt, ↓reduceIte, left.subInterval_root hlt_l]
        exact ⟨hlk, hkrt⟩
      · refine ⟨⟨hj1, by omega⟩, by omega, ?_⟩
        simp only [hj2, ↓reduceIte]
        exact hanc
  rw [hfilt, Finset.prod_insert]
  simp

/-- Recursive relation for `treeWeight` on right child. -/
lemma treeWeight_node_right {l r rt : ℕ} (hl : l ≤ rt) (hr : rt < r)
    (left : IntervalBST l rt) (right : IntervalBST (rt + 1) r)
    (u : ℕ → ℝ) {k : ℕ} (hrtk : rt < k) (hkr : k < r) :
    (IntervalBST.node rt hl hr left right).treeWeight (by omega) u k =
      u (right.root (by omega)) * right.treeWeight (by omega) u k := by
  unfold treeWeight
  have hlt_r : rt + 1 < r := by omega
  have hrr_ge := right.root_ge hlt_r
  have hrr_lt := right.root_lt hlt_r
  have hfilt : (Finset.Ico l r).filter
        (fun j ↦ j ≠ (IntervalBST.node rt hl hr left right).root (by omega) ∧
          (IntervalBST.node rt hl hr left right).isAnc j k) =
      insert (right.root hlt_r) ((Finset.Ico (rt + 1) r).filter
        (fun j ↦ j ≠ right.root hlt_r ∧ right.isAnc j k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    change (l ≤ j ∧ j < r) ∧ j ≠ rt ∧
        ((if j < rt then left.subInterval j else if j = rt then (l, r) else right.subInterval j).1 ≤ k ∧
          k < (if j < rt then left.subInterval j else if j = rt then (l, r) else right.subInterval j).2) ↔
      j = right.root hlt_r ∨ (rt + 1 ≤ j ∧ j < r) ∧ j ≠ right.root hlt_r ∧ right.isAnc j k
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hjne, hanc⟩
      by_cases hjlt : j < rt
      · simp only [hjlt, ↓reduceIte] at hanc
        have hb := left.subInterval_bounds hj1 hjlt; omega
      · simp only [hjlt, hjne, ↓reduceIte] at hanc
        by_cases hjrr : j = right.root hlt_r
        · exact Or.inl hjrr
        · exact Or.inr ⟨⟨by omega, hj2⟩, hjrr, hanc⟩
    · rintro (rfl | ⟨⟨hj1, hj2⟩, hjne, hanc⟩)
      · refine ⟨⟨by omega, hrr_lt⟩, by omega, ?_⟩
        have hnotlt : ¬ right.root hlt_r < rt := by omega
        have hne : right.root hlt_r ≠ rt := by omega
        simp only [hnotlt, hne, ↓reduceIte, right.subInterval_root hlt_r]
        exact ⟨by omega, hkr⟩
      · refine ⟨⟨by omega, hj2⟩, by omega, ?_⟩
        have hnotlt : ¬ j < rt := by omega
        have hne : j ≠ rt := by omega
        simp only [hnotlt, hne, ↓reduceIte]
        exact hanc
  rw [hfilt, Finset.prod_insert]
  simp

/-- Factoring `treeWeight T u k` at any ancestor `m` of `k`:
`treeWeight T u k = treeWeight T u m * ∏_{j ∈ I_T(m) \ {m}, k ∈ I_T(j)} u j`. -/
lemma treeWeight_factor_anc {l r : ℕ} (T : IntervalBST l r) (h : l < r) (u : ℕ → ℝ)
    {m k : ℕ} (hlm : l ≤ m) (hmr : m < r) (hmk : T.isAnc m k) :
    T.treeWeight h u k =
      T.treeWeight h u m *
        ∏ j ∈ (Finset.Ico (T.subInterval m).1 (T.subInterval m).2).filter
          (fun j ↦ j ≠ m ∧ T.isAnc j k), u j := by
  have hbm := T.subInterval_bounds hlm hmr
  unfold treeWeight
  have hpart : ∀ j, l ≤ j → j < r →
      (T.isAnc j k ↔ (T.isAnc j m ∨ (T.isAnc m j ∧ j ≠ m ∧ T.isAnc j k))) := by
    intro j hlj hjr
    suffices hnest : ∀ {l' r' : ℕ} (T' : IntervalBST l' r') {j' m' k' : ℕ},
        l' ≤ j' → j' < r' → l' ≤ m' → m' < r' → T'.isAnc m' k' →
        (T'.isAnc j' k' ↔ (T'.isAnc j' m' ∨ (T'.isAnc m' j' ∧ j' ≠ m' ∧ T'.isAnc j' k'))) from
      hnest T hlj hjr hlm hmr hmk
    intro l' r' T'
    induction T' with
    | empty _ => intro _ _ _ _ _ _ _ _; omega
    | @node l' r' rt hl hr left right ihl ihr =>
      intro j' m' k' hlj' hjr' hlm' hmr' hmk'
      unfold isAnc subInterval at hmk' ⊢
      by_cases hm1 : m' < rt
      · simp only [hm1, ↓reduceIte] at hmk'
        have hbm' := left.subInterval_bounds hlm' hm1
        by_cases hj1 : j' < rt
        · simp only [hj1, hm1, ↓reduceIte]
          exact ihl hlj' hj1 hlm' hm1 hmk'
        · by_cases hj2 : j' = rt
          · subst hj2
            simp only [lt_irrefl, hm1, ↓reduceIte]
            constructor
            · intro _; exact Or.inl ⟨hlm', by omega⟩
            · intro _; exact ⟨by omega, by omega⟩
          · simp only [hj1, hj2, hm1, ↓reduceIte]
            have hbj' := right.subInterval_bounds (by omega) hjr'
            constructor <;> intro h'
            · omega
            · rcases h' with h' | ⟨h1, _, _⟩ <;> omega
      · by_cases hm2 : m' = rt
        · subst hm2
          simp only [lt_irrefl, ↓reduceIte] at hmk' ⊢
          by_cases hj1 : j' < m'
          · simp only [hj1, ↓reduceIte]
            have hbj' := left.subInterval_bounds hlj' hj1
            constructor
            · intro h'; exact Or.inr ⟨⟨hlj', by omega⟩, by omega, h'⟩
            · rintro (h' | ⟨_, _, h'⟩)
              · omega
              · exact h'
          · by_cases hj2 : j' = m'
            · subst hj2; simp only [lt_irrefl, ↓reduceIte]
              constructor
              · intro _; exact Or.inl ⟨hl, hr⟩
              · intro _; exact hmk'
            · simp only [hj1, hj2, ↓reduceIte]
              have hbj' := right.subInterval_bounds (by omega) hjr'
              constructor
              · intro h'; exact Or.inr ⟨⟨by omega, hjr'⟩, hj2, h'⟩
              · rintro (h' | ⟨_, _, h'⟩)
                · omega
                · exact h'
        · simp only [hm1, hm2, ↓reduceIte] at hmk'
          have hbm' := right.subInterval_bounds (by omega) hmr'
          by_cases hj1 : j' < rt
          · simp only [hj1, hm1, hm2, ↓reduceIte]
            have hbj' := left.subInterval_bounds hlj' hj1
            constructor <;> intro h'
            · omega
            · rcases h' with h' | ⟨h1, _, _⟩ <;> omega
          · by_cases hj2 : j' = rt
            · subst hj2
              simp only [lt_irrefl, hm1, hm2, ↓reduceIte]
              constructor
              · intro _; exact Or.inl ⟨by omega, hmr'⟩
              · intro _; exact ⟨by omega, by omega⟩
            · simp only [hj1, hj2, hm1, hm2, ↓reduceIte]
              exact ihr (by omega) hjr' (by omega) hmr' hmk'
  have hdisj : Disjoint
      ((Finset.Ico l r).filter (fun j ↦ j ≠ T.root h ∧ T.isAnc j m))
      ((Finset.Ico (T.subInterval m).1 (T.subInterval m).2).filter (fun j ↦ j ≠ m ∧ T.isAnc j k)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj1 hj2
    exact hj2.2.1 (T.isAnc_antisymm hj1.1.1 hj1.1.2 hlm hmr hj1.2.2 hj2.1)
  rw [← Finset.prod_union hdisj]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
  constructor
  · rintro ⟨⟨hj1, hj2⟩, hjne, hjk⟩
    rcases (hpart j hj1 hj2).mp hjk with hjm | ⟨hmj, hjmne, _⟩
    · exact Or.inl ⟨⟨hj1, hj2⟩, hjne, hjm⟩
    · exact Or.inr ⟨hmj, hjmne, hjk⟩
  · rintro (⟨⟨hj1, hj2⟩, hjne, hjm⟩ | ⟨hmj, hjmne, hjk⟩)
    · exact ⟨⟨hj1, hj2⟩, hjne, (hpart j hj1 hj2).mpr (Or.inl hjm)⟩
    · have hj1 : l ≤ j := by omega
      have hj2 : j < r := by omega
      have hjne : j ≠ T.root h := by
        intro hrt
        have hroot_anc : T.isAnc (T.root h) m := by
          unfold isAnc; rw [T.subInterval_root h]; exact ⟨hlm, hmr⟩
        exact hjmne (T.isAnc_antisymm hj1 hj2 hlm hmr (hrt ▸ hroot_anc) hmj)
      exact ⟨⟨hj1, hj2⟩, hjne, hjk⟩

/-- Sum of `treeWeight T u k` over an interval `[a, b)` factors as
`treeWeight T u (lca T a b) * Q` where `Q ≥ 1` on `[0, ∞)^n`. -/
lemma sum_treeWeight_Ico_eq {l r : ℕ} (T : IntervalBST l r) (h : l < r) (u : ℕ → ℝ)
    {a b : ℕ} (hla : l ≤ a) (hab : a < b) (hbr : b ≤ r) :
    ∑ k ∈ Finset.Ico a b, T.treeWeight h u k =
      T.treeWeight h u (T.lca a b) *
        ∑ k ∈ Finset.Ico a b,
          ∏ j ∈ (Finset.Ico (T.subInterval (T.lca a b)).1 (T.subInterval (T.lca a b)).2).filter
            (fun j ↦ j ≠ T.lca a b ∧ T.isAnc j k), u j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk
  have hm := T.lca_mem hla hab hbr
  have hlm : l ≤ T.lca a b := by omega
  have hmr : T.lca a b < r := by omega
  have hmk : T.isAnc (T.lca a b) k := by
    have hsub := (T.isAnc_lca_iff hlm hmr hla hab hbr).mp (T.isAnc_self hlm hmr)
    exact ⟨by omega, by omega⟩
  exact T.treeWeight_factor_anc h u hlm hmr hmk

end IntervalBST

/-! ### Part 2: Zero-determinant Jacobians via `Measure.map` + `withDensity` -/

/-- Scaling formula for Lebesgue measure on `ι → ℝ`: for `r > 0`,
`∫⁻ y in r • s, f y = ENNReal.ofReal (r ^ Fintype.card ι) * ∫⁻ x in s, f (r • x)`. -/
lemma setLIntegral_smul_pi {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    {s : Set (ι → ℝ)} (_hs : MeasurableSet s) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in r • s, f y = ENNReal.ofReal (r ^ Fintype.card ι) * ∫⁻ x in s, f (r • x) := by
  have hmap : Measure.map (fun x : ι → ℝ ↦ r • x) (volume.restrict s) =
      (ENNReal.ofReal (r ^ Fintype.card ι))⁻¹ • volume.restrict (r • s) := by
    ext t ht
    rw [Measure.map_apply (measurable_const_smul r) ht, smul_apply, smul_eq_mul,
        Measure.restrict_apply ((measurable_const_smul r) ht), Measure.restrict_apply ht]
    have hpre : (fun x : ι → ℝ ↦ r • x) ⁻¹' t ∩ s = r⁻¹ • (t ∩ r • s) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set]
      constructor
      · rintro ⟨hxt, hxs⟩
        exact ⟨r • x, ⟨hxt, ⟨x, hxs, rfl⟩⟩, by simp [hr.ne']⟩
      · rintro ⟨y, ⟨hyt, x', hx's, rfl⟩, hyx⟩
        have hx : x = x' := by rw [← hyx]; simp [hr.ne']
        subst hx
        exact ⟨hyt, hx's⟩
    rw [hpre, Measure.addHaar_smul, Module.finrank_pi, Fintype.card_eq_nat_card,
        Nat.card_eq_fintype_card, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hr _)),
        ENNReal.ofReal_inv_of_pos (pow_pos hr _)]
  have hlint := lintegral_map hf (measurable_const_smul r) (μ := volume.restrict s)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hlint
  have hpos : ENNReal.ofReal (r ^ Fintype.card ι) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have htop : ENNReal.ofReal (r ^ Fintype.card ι) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ y in r • s, f y
      = ENNReal.ofReal (r ^ Fintype.card ι) *
          ((ENNReal.ofReal (r ^ Fintype.card ι))⁻¹ * ∫⁻ y in r • s, f y) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul]
    _ = ENNReal.ofReal (r ^ Fintype.card ι) * ∫⁻ x in s, f (r • x) := by rw [← hlint]

/-- Projective map `(0, ∞)^n → gapSimplex n`: `w ↦ (1 + ∑ w)⁻¹ • w`. -/
noncomputable def projMap (n : ℕ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ w i / (1 + ∑ j : Fin n, w j)

lemma measurable_projMap (n : ℕ) : Measurable (projMap n) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply i).div
      (measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j))

lemma projMap_mem_gapSimplex {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    projMap n w ∈ gapSimplex n := by
  have hS : 0 < 1 + ∑ j : Fin n, w j := by
    have : 0 ≤ ∑ j : Fin n, w j := Finset.sum_nonneg fun j _ ↦ (hw j).le
    linarith
  refine ⟨fun i ↦ div_pos (hw i) hS, ?_⟩
  simp only [projMap, ← Finset.sum_div]
  rw [div_lt_one hS]
  linarith

/-- Projective change-of-variables `Measure.map` identity on `gapSimplex n` (by induction on `n`,
zero matrix determinants). -/
theorem map_projMap_eq_restrict_gapSimplex (n : ℕ) :
    Measure.map (projMap n)
      ((volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ))).withDensity
        (fun w ↦ ENNReal.ofReal ((1 + ∑ i : Fin n, w i)⁻¹ ^ (n + 1)))) =
      volume.restrict (gapSimplex n) := by
  induction n with
  | zero =>
    ext s hs
    have hbox : (Set.univ.pi fun _ : Fin 0 ↦ Ioi (0 : ℝ)) = Set.univ := by ext; simp
    have hgap : gapSimplex 0 = Set.univ := by ext; simp [gapSimplex]
    rw [Measure.map_apply (measurable_projMap 0) hs, withDensity_apply _ ((measurable_projMap 0) hs),
        hbox, hgap, Measure.restrict_univ]
    have hpre : projMap 0 ⁻¹' s = s := by
      ext u; simp only [Set.mem_preimage]; rw [Subsingleton.elim (projMap 0 u) u]
    rw [hpre]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, inv_one, one_pow,
      ENNReal.ofReal_one, setLIntegral_one]
  | succ n ih =>
    refine Measure.ext fun s hs ↦ ?_
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    have hdens_meas : Measurable (fun w : Fin (n + 1) → ℝ ↦
        ENNReal.ofReal ((1 + ∑ i : Fin (n + 1), w i)⁻¹ ^ (n + 2))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.add
          (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).inv).pow_const _)
    rw [lintegral_map (measurable_one.indicator hs) (measurable_projMap (n + 1)),
        lintegral_withDensity_eq_lintegral_mul _ hdens_meas
          (g := fun w ↦ s.indicator 1 (projMap (n + 1) w))
          ((measurable_one.indicator hs).comp (measurable_projMap (n + 1)))]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (0 : Fin (n + 1))
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hbox_pre : e ⁻¹' (Ioi (0 : ℝ) ×ˢ Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) =
        Set.univ.pi fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      exact ⟨fun ⟨h0, ht⟩ i ↦ Fin.cases h0 ht i, fun hw ↦ ⟨hw 0, fun j ↦ hw j.succ⟩⟩
    let G : ℝ → (Fin n → ℝ) → ℝ≥0∞ := fun x Δ' ↦ s.indicator 1 (e.symm (x, Δ'))
    have hG_meas : Measurable (Function.uncurry G) :=
      (measurable_one.indicator hs).comp e.symm.measurable
    have hgap_eq : e ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ (1 - p.1) • gapSimplex n} =
        gapSimplex (n + 1) := by
      ext Δ
      change Δ 0 ∈ Ioo (0 : ℝ) 1 ∧ Fin.tail Δ ∈ (1 - Δ 0) • gapSimplex n ↔ Δ ∈ gapSimplex (n + 1)
      simp only [gapSimplex, Set.mem_smul_set, Set.mem_Ioo, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, η, ⟨hηpos, hηsum⟩, hηeq⟩
        have h1x : 0 < 1 - Δ 0 := by linarith
        refine ⟨fun i ↦ ?_, ?_⟩
        · refine Fin.cases hx0 (fun j ↦ ?_) i
          have hj : Δ j.succ = (1 - Δ 0) * η j := congr_fun hηeq.symm j
          rw [hj]; exact mul_pos h1x (hηpos j)
        · rw [Fin.sum_univ_succ]
          have hsum : ∑ j : Fin n, Δ j.succ = (1 - Δ 0) * ∑ j : Fin n, η j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ congr_fun hηeq.symm j
          rw [hsum]
          nlinarith
      · rintro ⟨hpos, hsum⟩
        rw [Fin.sum_univ_succ] at hsum
        have htail_nn : 0 ≤ ∑ j : Fin n, Δ j.succ := Finset.sum_nonneg fun j _ ↦ (hpos j.succ).le
        have hx1 : Δ 0 < 1 := by linarith
        have h1x : 0 < 1 - Δ 0 := by linarith
        refine ⟨⟨hpos 0, hx1⟩, (1 - Δ 0)⁻¹ • Fin.tail Δ, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
        · exact mul_pos (inv_pos.mpr h1x) (hpos j.succ)
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [inv_mul_lt_iff₀ h1x]
          have htail_eq : ∑ i : Fin n, Fin.tail Δ i = ∑ i : Fin n, Δ i.succ := rfl
          linarith
        · ext j; simp [h1x.ne']
    have hRHS : ∫⁻ Δ in gapSimplex (n + 1), s.indicator 1 Δ =
        ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - x) ^ n) *
            ∫⁻ v in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
              ENNReal.ofReal ((1 + ∑ j : Fin n, v j)⁻¹ ^ (n + 1)) *
                G x ((1 - x) • projMap n v) := by
      have h1 : ∫⁻ Δ in gapSimplex (n + 1), s.indicator 1 Δ =
          ∫⁻ p : ℝ × (Fin n → ℝ),
            (if p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ (1 - p.1) • gapSimplex n then G p.1 p.2 else 0) := by
        rw [← lintegral_indicator (measurableSet_gapSimplex (n + 1))]
        rw [← he.symm.lintegral_comp
          ((measurable_one.indicator hs).indicator (measurableSet_gapSimplex (n + 1)))]
        refine lintegral_congr fun p ↦ ?_
        have hp_mem : e.symm p ∈ gapSimplex (n + 1) ↔
            p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ (1 - p.1) • gapSimplex n := by
          rw [← hgap_eq, Set.mem_preimage, e.apply_symm_apply]; rfl
        by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ (1 - p.1) • gapSimplex n
        · rw [Set.indicator_of_mem (hp_mem.mpr hp)]; simp only [hp, ↓reduceIte]; rfl
        · rw [Set.indicator_of_notMem (mt hp_mem.mp hp)]; simp only [hp, ↓reduceIte]
      rw [h1]
      have hmeas_if : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          if p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ (1 - p.1) • gapSimplex n then G p.1 p.2 else 0) := by
        have hset : MeasurableSet {p : ℝ × (Fin n → ℝ) |
            p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ (1 - p.1) • gapSimplex n} := by
          have : {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ (1 - p.1) • gapSimplex n} =
              e.symm ⁻¹' gapSimplex (n + 1) := by
            rw [← hgap_eq]; ext p; simp
          rw [this]
          exact e.symm.measurable (measurableSet_gapSimplex (n + 1))
        exact hG_meas.ite hset measurable_const
      rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_if.aemeasurable]
      rw [← lintegral_indicator isOpen_Ioo.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have h1x : 0 < 1 - x := by linarith [hx.2]
        have hsmul_meas : MeasurableSet ((1 - x) • gapSimplex n) := by
          have hpre : (1 - x) • gapSimplex n = (fun v : Fin n → ℝ ↦ (1 - x)⁻¹ • v) ⁻¹' gapSimplex n := by
            ext v
            simp only [Set.mem_smul_set, Set.mem_preimage]
            constructor
            · rintro ⟨w, hw, rfl⟩; simpa [smul_smul, h1x.ne'] using hw
            · intro hv; exact ⟨(1 - x)⁻¹ • v, hv, by simp [smul_smul, h1x.ne']⟩
          rw [hpre]
          exact measurable_const_smul (1 - x)⁻¹ (measurableSet_gapSimplex n)
        have h_in : (∫⁻ Δ' : Fin n → ℝ,
            if x ∈ Ioo (0 : ℝ) 1 ∧ Δ' ∈ (1 - x) • gapSimplex n then G x Δ' else 0) =
            ∫⁻ Δ' in (1 - x) • gapSimplex n, G x Δ' := by
          rw [← lintegral_indicator hsmul_meas]
          refine lintegral_congr fun Δ' ↦ ?_
          by_cases hΔ' : Δ' ∈ (1 - x) • gapSimplex n
          · simp [hx, hΔ']
          · simp [hΔ']
        rw [h_in]
        have hGx_meas : Measurable (G x) := hG_meas.comp (measurable_const.prodMk measurable_id)
        rw [setLIntegral_smul_pi h1x (measurableSet_gapSimplex n) hGx_meas, Fintype.card_fin]
        congr 1
        rw [← ih]
        change ∫⁻ Δ', (G x ∘ fun v ↦ (1 - x) • v) Δ' ∂_ = _
        rw [lintegral_map (hGx_meas.comp (measurable_const_smul (1 - x))) (measurable_projMap n)]
        have hdens_n : Measurable (fun v : Fin n → ℝ ↦
            ENNReal.ofReal ((1 + ∑ j : Fin n, v j)⁻¹ ^ (n + 1))) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_const.add
              (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)).inv).pow_const _)
        change ∫⁻ a, G x ((1 - x) • projMap n a) ∂_ = _
        rw [lintegral_withDensity_eq_lintegral_mul _ hdens_n
          (g := fun v ↦ G x ((1 - x) • projMap n v))
          ((hGx_meas.comp (measurable_const_smul (1 - x))).comp (measurable_projMap n))]
        rfl
      · rw [Set.indicator_of_notMem hx]
        simp [hx]
    have hRHS_swap : ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - x) ^ n) *
            ∫⁻ v in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
              ENNReal.ofReal ((1 + ∑ j : Fin n, v j)⁻¹ ^ (n + 1)) *
                G x ((1 - x) • projMap n v) =
        ∫⁻ v in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
          ∫⁻ w₀ in Ioi (0 : ℝ),
            ENNReal.ofReal ((1 + w₀ + ∑ j : Fin n, v j)⁻¹ ^ (n + 2)) *
              G (w₀ / (1 + w₀ + ∑ j : Fin n, v j))
                (fun j ↦ v j / (1 + w₀ + ∑ k : Fin n, v k)) := by
      have h1 : ∀ x : ℝ,
          ENNReal.ofReal ((1 - x) ^ n) *
            ∫⁻ v in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
              ENNReal.ofReal ((1 + ∑ j : Fin n, v j)⁻¹ ^ (n + 1)) *
                G x ((1 - x) • projMap n v) =
          ∫⁻ v in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
            ENNReal.ofReal ((1 - x) ^ n) *
              (ENNReal.ofReal ((1 + ∑ j : Fin n, v j)⁻¹ ^ (n + 1)) *
                G x ((1 - x) • projMap n v)) := fun x ↦ by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [h1]
      have hmeas_2d : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          ENNReal.ofReal ((1 - p.1) ^ n) *
            (ENNReal.ofReal ((1 + ∑ j : Fin n, p.2 j)⁻¹ ^ (n + 1)) *
              G p.1 ((1 - p.1) • projMap n p.2))) := by
        refine (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_fst).pow_const n)).mul ?_
        refine (ENNReal.measurable_ofReal.comp (((measurable_const.add
          (Finset.measurable_sum Finset.univ fun j _ ↦
            (measurable_pi_apply j).comp measurable_snd)).inv).pow_const _)).mul ?_
        exact hG_meas.comp (measurable_fst.prodMk
          ((measurable_const.sub measurable_fst).smul ((measurable_projMap n).comp measurable_snd)))
      rw [lintegral_lintegral_swap hmeas_2d.aemeasurable]
      refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ isOpen_Ioi.measurableSet)
        fun v hv ↦ ?_
      set S : ℝ := 1 + ∑ j : Fin n, v j
      have hS_pos : 0 < S := by
        have : 0 ≤ ∑ j : Fin n, v j := Finset.sum_nonneg fun j _ ↦ (hv j trivial).le
        linarith
      let φ : ℝ → ℝ := fun w₀ ↦ w₀ / (S + w₀)
      let φ' : ℝ → ℝ := fun w₀ ↦ S / (S + w₀) ^ 2
      have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
        ext x
        simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, φ]
        constructor
        · rintro ⟨w₀, hw₀, rfl⟩
          exact ⟨div_pos hw₀ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        · rintro ⟨hx0, hx1⟩
          refine ⟨S * x / (1 - x), div_pos (mul_pos hS_pos hx0) (by linarith), ?_⟩
          have h1x : (1 - x : ℝ) ≠ 0 := by linarith
          field_simp [h1x]
          ring
      have hφ_deriv : ∀ w₀ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' w₀) (Ioi (0 : ℝ)) w₀ := fun w₀ hw₀ ↦ by
        have hden : S + w₀ ≠ 0 := by linarith [Set.mem_Ioi.mp hw₀]
        have hd : HasDerivAt φ (φ' w₀) w₀ := by
          have h := (hasDerivAt_id w₀).div ((hasDerivAt_id w₀).const_add S) hden
          convert h using 1
          · funext x; rfl
          · dsimp [φ']; ring
        exact hd.hasDerivWithinAt
      have hφ_inj : Set.InjOn φ (Ioi (0 : ℝ)) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have h1 : S + w₁ ≠ 0 := by linarith [Set.mem_Ioi.mp hw₁]
        have h2 : S + w₂ ≠ 0 := by linarith [Set.mem_Ioi.mp hw₂]
        dsimp [φ] at heq
        rw [div_eq_div_iff h1 h2] at heq
        nlinarith
      rw [← hφ_img, lintegral_image_eq_lintegral_abs_deriv_mul isOpen_Ioi.measurableSet hφ_deriv hφ_inj]
      refine setLIntegral_congr_fun isOpen_Ioi.measurableSet fun w₀ hw₀ ↦ ?_
      have hSw : 0 < S + w₀ := by linarith [Set.mem_Ioi.mp hw₀]
      have hSw_eq : 1 + w₀ + ∑ j : Fin n, v j = S + w₀ := by dsimp [S]; ring
      have h1_sub : 1 - φ w₀ = S / (S + w₀) := by
        dsimp [φ]; field_simp [hSw.ne']; ring
      have hsmul_eq : (1 - φ w₀) • projMap n v = fun j ↦ v j / (1 + w₀ + ∑ k : Fin n, v k) := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, projMap, h1_sub, hSw_eq]
        change S / (S + w₀) * (v j / S) = v j / (S + w₀)
        field_simp [hS_pos.ne', hSw.ne']
      rw [hsmul_eq, hSw_eq, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [h1_sub, abs_of_pos (div_pos hS_pos (pow_pos hSw 2)),
          ← ENNReal.ofReal_mul (div_nonneg hS_pos.le (sq_nonneg _)),
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change S / (S + w₀) ^ 2 * (S / (S + w₀)) ^ n * S⁻¹ ^ (n + 1) = (S + w₀)⁻¹ ^ (n + 2)
      rw [div_pow, inv_pow, inv_pow]
      field_simp [hS_pos.ne', hSw.ne']
      ring
    rw [hRHS, hRHS_swap]
    have hLHS : ∫⁻ w in Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)),
          ENNReal.ofReal ((1 + ∑ i : Fin (n + 1), w i)⁻¹ ^ (n + 2)) *
            s.indicator 1 (projMap (n + 1) w) =
        ∫⁻ v in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
          ∫⁻ w₀ in Ioi (0 : ℝ),
            ENNReal.ofReal ((1 + w₀ + ∑ j : Fin n, v j)⁻¹ ^ (n + 2)) *
              G (w₀ / (1 + w₀ + ∑ j : Fin n, v j))
                (fun j ↦ v j / (1 + w₀ + ∑ k : Fin n, v k)) := by
      have hmeas_box : MeasurableSet (Set.univ.pi fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)) :=
        MeasurableSet.univ_pi fun _ ↦ isOpen_Ioi.measurableSet
      rw [← lintegral_indicator hmeas_box]
      let Fw : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
        (Set.univ.pi fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)).indicator
          (fun w ↦ ENNReal.ofReal ((1 + ∑ i : Fin (n + 1), w i)⁻¹ ^ (n + 2)) *
            s.indicator 1 (projMap (n + 1) w))
      have hFw_meas : Measurable Fw :=
        (hdens_meas.mul ((measurable_one.indicator hs).comp (measurable_projMap (n + 1)))).indicator hmeas_box
      change ∫⁻ w, Fw w = _
      rw [← he.symm.lintegral_comp hFw_meas]
      have hmeas_p : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ Fw (e.symm p)) :=
        hFw_meas.comp e.symm.measurable
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_p.aemeasurable]
      rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ isOpen_Ioi.measurableSet)]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hv, ← lintegral_indicator isOpen_Ioi.measurableSet]
        refine lintegral_congr fun w₀ ↦ ?_
        have hmem : e.symm (w₀, v) ∈ Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)) ↔
            w₀ ∈ Ioi (0 : ℝ) := by
          rw [← hbox_pre, Set.mem_preimage, e.apply_symm_apply]
          simp [hv]
        by_cases hw₀ : w₀ ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hw₀]
          dsimp [Fw]
          rw [Set.indicator_of_mem (hmem.mpr hw₀)]
          have he_eq : e.symm (w₀, v) = Fin.cons w₀ v := by
            change Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (n + 1)) w₀ v = Fin.cons w₀ v
            exact Fin.insertNth_zero (α := fun _ ↦ ℝ) w₀ v
          rw [he_eq]
          have hsum_cons : 1 + ∑ i : Fin (n + 1), Fin.cons (α := fun _ ↦ ℝ) w₀ v i =
              1 + w₀ + ∑ j : Fin n, v j := by
            rw [Fin.sum_univ_succ]; simp [add_assoc]
          have hproj_cons : projMap (n + 1) (Fin.cons w₀ v) =
              Fin.cons (w₀ / (1 + w₀ + ∑ j : Fin n, v j))
                (fun j ↦ v j / (1 + w₀ + ∑ k : Fin n, v k)) := by
            ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i <;>
              (simp [projMap]; ring)
          rw [hsum_cons, hproj_cons]
          congr 1
          dsimp [G]
          rw [show e.symm (w₀ / (1 + w₀ + ∑ j : Fin n, v j), fun j ↦ v j / (1 + w₀ + ∑ k : Fin n, v k)) =
            Fin.cons (w₀ / (1 + w₀ + ∑ j : Fin n, v j)) (fun j ↦ v j / (1 + w₀ + ∑ k : Fin n, v k)) from
              Fin.insertNth_zero (α := fun _ ↦ ℝ) _ _]
        · rw [Set.indicator_of_notMem hw₀]
          dsimp [Fw]
          rw [Set.indicator_of_notMem (mt hmem.mp hw₀)]
      · rw [Set.indicator_of_notMem hv]
        have hzero : ∀ w₀ : ℝ, Fw (e.symm (w₀, v)) = 0 := by
          intro w₀
          dsimp [Fw]
          apply Set.indicator_of_notMem
          intro hm
          rw [← hbox_pre, Set.mem_preimage, e.apply_symm_apply] at hm
          exact hv hm.2
        simp [hzero]
    exact hLHS

/-! ### Part 3: Tree-scaling Jacobian on `IntervalBST l r` and `gapSimplexRegion` -/

/-- Nodes in the half-open interval `[l, r)`. -/
abbrev SubNodes (l r : ℕ) := {j : ℕ // j ∈ Finset.Ico l r}

/-- Extend a function on `SubNodes l r` to `ℕ → ℝ` by `1` outside `[l, r)`. -/
def extendSub {l r : ℕ} (u : SubNodes l r → ℝ) (j : ℕ) : ℝ :=
  if hj : j ∈ Finset.Ico l r then u ⟨j, hj⟩ else 1

/-- Open unit cube `(0, 1)^{[l, r)}`. -/
def subBox (l r : ℕ) : Set (SubNodes l r → ℝ) :=
  Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1

lemma measurableSet_subBox (l r : ℕ) : MeasurableSet (subBox l r) :=
  MeasurableSet.univ_pi fun _ ↦ isOpen_Ioo.measurableSet

/-- Scaled tree-weight map on `SubNodes l r`: if `l < r`, multiplies `T.treeWeight` by `u (T.root)`. -/
noncomputable def subTreeMap {l r : ℕ} (T : IntervalBST l r) (u : SubNodes l r → ℝ) :
    SubNodes l r → ℝ :=
  if h : l < r then
    fun k ↦ u ⟨T.root h, Finset.mem_Ico.mpr ⟨T.root_ge h, T.root_lt h⟩⟩ *
      T.treeWeight h (extendSub u) k.1
  else u

lemma measurable_subTreeMap {l r : ℕ} (T : IntervalBST l r) : Measurable (subTreeMap T) := by
  unfold subTreeMap
  split_ifs with h
  · refine measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply _).mul ?_
    change Measurable (fun x : SubNodes l r → ℝ ↦
      ∏ j ∈ (Finset.Ico l r).filter (fun j ↦ j ≠ T.root h ∧ T.isAnc j k.1), extendSub x j)
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    unfold extendSub
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  · exact measurable_id

/-- Image region of `subTreeMap T` inside `(0, 1)^{[l, r)}`. -/
def subTreeRegion {l r : ℕ} (T : IntervalBST l r) : Set (SubNodes l r → ℝ) :=
  {w | (∀ k, w k ∈ Ioo (0 : ℝ) 1) ∧ T.inRegion (extendSub w)}

lemma measurableSet_subTreeRegion {l r : ℕ} (T : IntervalBST l r) :
    MeasurableSet (subTreeRegion T) := by
  have h1 : MeasurableSet {w : SubNodes l r → ℝ | ∀ k, w k ∈ Ioo (0 : ℝ) 1} := by
    have : {w : SubNodes l r → ℝ | ∀ k, w k ∈ Ioo (0 : ℝ) 1} = subBox l r := by
      ext w; simp [subBox]
    rw [this]; exact measurableSet_subBox l r
  have h2 : ∀ {a b : ℕ} (S : IntervalBST a b) (ha : l ≤ a) (hb : b ≤ r),
      MeasurableSet {w : SubNodes l r → ℝ | S.inRegion (extendSub w)} := by
    intro a b S
    induction S with
    | empty _ => intro _ _; simp [IntervalBST.inRegion]
    | @node a b rt hl hr left right ihl ihr =>
      intro ha hb
      have hset : {w : SubNodes l r → ℝ | (IntervalBST.node rt hl hr left right).inRegion (extendSub w)} =
          (⋂ k ∈ (Finset.Ico a b).erase rt,
            {w : SubNodes l r → ℝ | extendSub w k < extendSub w rt}) ∩
          {w : SubNodes l r → ℝ | left.inRegion (extendSub w)} ∩
          {w : SubNodes l r → ℝ | right.inRegion (extendSub w)} := by
        ext w
        simp only [IntervalBST.inRegion, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase,
          Finset.mem_Ico, Set.mem_ofPred_eq, and_assoc]
        constructor
        · rintro ⟨hmax, hL, hR⟩
          exact ⟨fun k ⟨hne, hk1, hk2⟩ ↦ hmax k hk1 hk2 hne, hL, hR⟩
        · rintro ⟨hmax, hL, hR⟩
          exact ⟨fun k hk1 hk2 hne ↦ hmax k ⟨hne, hk1, hk2⟩, hL, hR⟩
      rw [hset]
      refine ((MeasurableSet.biInter ((Finset.Ico a b).erase rt).countable_toSet fun k _ ↦ ?_).inter
        (ihl ha (by omega))).inter (ihr (by omega) hb)
      have hm : ∀ j, Measurable (fun w : SubNodes l r → ℝ ↦ extendSub w j) := fun j ↦ by
        unfold extendSub
        split_ifs
        · exact measurable_pi_apply _
        · exact measurable_const
      exact measurableSet_lt (hm k) (hm rt)
  exact h1.inter (h2 T le_rfl le_rfl)

/-- Jacobian density of `subTreeMap T`: `∏_{j ∈ [l, r)} u_j^{|I_T(j)| - 1}`. -/
noncomputable def subTreeJac {l r : ℕ} (T : IntervalBST l r) (u : SubNodes l r → ℝ) : ℝ≥0∞ :=
  ∏ j : SubNodes l r, ENNReal.ofReal ((u j) ^ ((T.subInterval j.1).2 - (T.subInterval j.1).1 - 1))

lemma measurable_subTreeJac {l r : ℕ} (T : IntervalBST l r) : Measurable (subTreeJac T) :=
  Finset.measurable_prod _ fun j _ ↦
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).pow_const _)

/-- Helper: `prod` of two `withDensity` measures equals `withDensity` of the pointwise product. -/
lemma prod_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity f).prod (ν.withDensity g) =
      (μ.prod ν).withDensity (fun p ↦ f p.1 * g p.2) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.prod_apply hs, withDensity_apply _ hs]
  have h1 : ∀ a, (ν.withDensity g) (Prod.mk a ⁻¹' s) = ∫⁻ b, s.indicator (fun p ↦ g p.2) (a, b) ∂ν := by
    intro a
    rw [withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
    refine lintegral_congr fun b ↦ ?_
    by_cases h : (a, b) ∈ s
    · simp [Set.indicator_of_mem h, show b ∈ Prod.mk a ⁻¹' s from h]
    · simp [Set.indicator_of_notMem h, show b ∉ Prod.mk a ⁻¹' s from h]
  simp_rw [h1]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf]
  · rw [← lintegral_indicator hs,
        lintegral_prod (f := s.indicator (fun p : α × β ↦ f p.1 * g p.2))
          (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).indicator hs).aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    change f a * ∫⁻ b, s.indicator (fun p ↦ g p.2) (a, b) ∂ν = _
    rw [← lintegral_const_mul (f := fun b ↦ s.indicator (fun p ↦ g p.2) (a, b)) _
      (((hg.comp measurable_snd).indicator hs).comp measurable_prodMk_left)]
    refine lintegral_congr fun b ↦ ?_
    by_cases h : (a, b) ∈ s <;> simp [h]
  · have hm : Measurable (fun p : α × β ↦ s.indicator (fun q ↦ g q.2) p) :=
      (hg.comp measurable_snd).indicator hs
    exact hm.lintegral_prod_right'

/-- Helper: `Measure.map` commutes with `withDensity` along a `MeasurePreserving` `MeasurableEquiv`. -/
lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    Measure.map e (μ.withDensity (f ∘ e)) = ν.withDensity f := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  rw [← he.lintegral_comp (hf.indicator hs)]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : e a ∈ s <;> simp [ha]

/-- Measurable equivalence `(α ⊕ β → γ) ≃ᵐ (α → γ) × (β → γ)`. -/
def sumArrowEquivProdArrow (α β γ : Type*) [MeasurableSpace γ] :
    (α ⊕ β → γ) ≃ᵐ (α → γ) × (β → γ) where
  toEquiv := Equiv.sumArrowEquivProdArrow α β γ
  measurable_toFun :=
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (Sum.inr b))
  measurable_invFun := measurable_pi_iff.mpr fun s ↦ by
    cases s with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd

@[simp] lemma sumArrowEquivProdArrow_apply {α β γ : Type*} [MeasurableSpace γ] (f : α ⊕ β → γ) :
    sumArrowEquivProdArrow α β γ f = (fun a ↦ f (Sum.inl a), fun b ↦ f (Sum.inr b)) := rfl

@[simp] lemma sumArrowEquivProdArrow_symm_apply {α β γ : Type*} [MeasurableSpace γ]
    (p : (α → γ) × (β → γ)) (x : α ⊕ β) :
    (sumArrowEquivProdArrow α β γ).symm p x = Sum.elim p.1 p.2 x := rfl

set_option maxHeartbeats 800000 in
/-- Structural-induction tree-scaling Jacobian on `SubNodes l r` (`subTreeMap T`). -/
theorem map_subTreeMap_eq_restrict_subTreeRegion {l r : ℕ} (T : IntervalBST l r) :
    Measure.map (subTreeMap T) ((volume.restrict (subBox l r)).withDensity (subTreeJac T)) =
      volume.restrict (subTreeRegion T) := by
  induction T with
  | empty l =>
    have : IsEmpty (SubNodes l l) := ⟨fun ⟨j, hj⟩ ↦ by simp at hj⟩
    have hbox : subBox l l = Set.univ := by ext u; simp [subBox]
    have hreg : subTreeRegion (.empty l) = Set.univ := by
      ext w; simp [subTreeRegion, IntervalBST.inRegion]
    have hmap : subTreeMap (.empty l) = id := by
      funext u; simp [subTreeMap]
    have hjac : subTreeJac (.empty l) = 1 := by
      funext u; simp [subTreeJac]
    rw [hbox, hreg, hmap, hjac, Measure.map_id, withDensity_one]
  | @node l r rt hl hr left right ihl ihr =>
    set T := IntervalBST.node rt hl hr left right
    have hlt : l < r := by omega
    -- Split `SubNodes l r` into `rt` and `SubNodes l rt ⊕ SubNodes (rt + 1) r`.
    let eRoot : SubNodes l r ≃ Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r) :=
      { toFun := fun ⟨j, hj⟩ ↦
          if h1 : j = rt then Sum.inl ()
          else if h2 : j < rt then Sum.inr (Sum.inl ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, h2⟩⟩)
          else Sum.inr (Sum.inr ⟨j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hj; omega, (Finset.mem_Ico.mp hj).2⟩⟩)
        invFun := fun
          | Sum.inl () => ⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩
          | Sum.inr (Sum.inl ⟨j, hj⟩) => ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := Finset.mem_Ico.mp hj; omega⟩⟩
          | Sum.inr (Sum.inr ⟨j, hj⟩) => ⟨j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hj; omega, (Finset.mem_Ico.mp hj).2⟩⟩
        left_inv := fun ⟨j, hj⟩ ↦ by
          dsimp; split_ifs <;> simp [*]
        right_inv := fun s ↦ by
          rcases s with ⟨⟩ | (⟨j, hj⟩ | ⟨j, hj⟩)
          · simp
          · have := Finset.mem_Ico.mp hj
            have hne : j ≠ rt := by omega
            have hlt' : j < rt := this.2
            simp [hne, hlt']
          · have := Finset.mem_Ico.mp hj
            have hne : j ≠ rt := by omega
            have hlt' : ¬ j < rt := by omega
            simp [hne, hlt'] }
    -- Measure-preserving equivalence `(SubNodes l r → ℝ) ≃ᵐ ℝ × ((SubNodes l rt → ℝ) × (SubNodes (rt + 1) r → ℝ))`.
    let Φ_aux : (SubNodes l r → ℝ) ≃ᵐ ℝ × ((SubNodes l rt → ℝ) × (SubNodes (rt + 1) r → ℝ)) :=
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eRoot).trans
        ((sumArrowEquivProdArrow Unit (SubNodes l rt ⊕ SubNodes (rt + 1) r) ℝ).trans
          (MeasurableEquiv.prodCongr
            (MeasurableEquiv.funUnique Unit ℝ)
            (sumArrowEquivProdArrow (SubNodes l rt) (SubNodes (rt + 1) r) ℝ)))
    let Φ : (SubNodes l r → ℝ) ≃ᵐ ℝ × ((SubNodes l rt → ℝ) × (SubNodes (rt + 1) r → ℝ)) :=
      { toFun := fun f ↦
          (f ⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩,
            (fun k ↦ f ⟨k.1, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp k.2).1, by have := Finset.mem_Ico.mp k.2; omega⟩⟩,
             fun k ↦ f ⟨k.1, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp k.2; omega, (Finset.mem_Ico.mp k.2).2⟩⟩))
        invFun := fun p ⟨j, hj⟩ ↦
          if h1 : j = rt then p.1
          else if h2 : j < rt then p.2.1 ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, h2⟩⟩
          else p.2.2 ⟨j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hj; omega, (Finset.mem_Ico.mp hj).2⟩⟩
        left_inv := fun f ↦ by
          ext ⟨j, hj⟩
          dsimp
          split_ifs with h1 h2
          · subst h1; rfl
          · rfl
          · rfl
        right_inv := fun ⟨x, uL, uR⟩ ↦ by
          refine Prod.ext (by simp) (Prod.ext ?_ ?_)
          · ext ⟨j, hj⟩
            have h1 := Finset.mem_Ico.mp hj
            have hne : j ≠ rt := by omega
            simp [hne, h1.2]
          · ext ⟨j, hj⟩
            have h1 := Finset.mem_Ico.mp hj
            have hne : j ≠ rt := by omega
            have hnl : ¬ j < rt := by omega
            simp [hne, hnl]
        measurable_toFun :=
          (measurable_pi_apply _).prodMk
            ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
              (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
        measurable_invFun := measurable_pi_iff.mpr fun ⟨j, hj⟩ ↦ by
          dsimp
          split_ifs
          · exact measurable_fst
          · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
          · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd) }
    have hΦ_eq_aux : (Φ : (SubNodes l r → ℝ) → _) = Φ_aux := by
      funext f
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change f ⟨rt, _⟩ = (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eRoot f) (Sum.inl ())
        rw [show (Sum.inl () : Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r)) =
            eRoot ⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩ by simp [eRoot]]
        exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) eRoot f _).symm
      · ext ⟨j, hj⟩
        have h1 := Finset.mem_Ico.mp hj
        have hne : j ≠ rt := by omega
        change f ⟨j, _⟩ = (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eRoot f) (Sum.inr (Sum.inl ⟨j, hj⟩))
        rw [show (Sum.inr (Sum.inl ⟨j, hj⟩) : Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r)) =
            eRoot ⟨j, Finset.mem_Ico.mpr ⟨h1.1, by omega⟩⟩ by simp [eRoot, hne, h1.2]]
        exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) eRoot f _).symm
      · ext ⟨j, hj⟩
        have h1 := Finset.mem_Ico.mp hj
        have hne : j ≠ rt := by omega
        have hnl : ¬ j < rt := by omega
        change f ⟨j, _⟩ = (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eRoot f) (Sum.inr (Sum.inr ⟨j, hj⟩))
        rw [show (Sum.inr (Sum.inr ⟨j, hj⟩) : Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r)) =
            eRoot ⟨j, Finset.mem_Ico.mpr ⟨by omega, h1.2⟩⟩ by simp [eRoot, hne, hnl]]
        exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) eRoot f _).symm
    have hΦ : MeasurePreserving Φ volume volume := by
      rw [hΦ_eq_aux]
      -- Prove via `piEquivPiSubtypeProd` or directly: all three pieces preserve `Measure.pi (fun _ ↦ volume)`.
      have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eRoot) volume volume :=
        measurePreserving_piCongrLeft
          (fun _ : Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r) ↦ (volume : Measure ℝ)) eRoot
      have h2 : MeasurePreserving
          (sumArrowEquivProdArrow Unit (SubNodes l rt ⊕ SubNodes (rt + 1) r) ℝ)
          volume volume := by
        -- `volume_preserving_sumArrowEquivProdArrow` via `piEquivPiSubtypeProd` on `Sum.isLeft`
        let p : Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r) → Prop := fun x ↦ x.isLeft = true
        have hp := volume_preserving_piEquivPiSubtypeProd
          (fun _ : Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r) ↦ ℝ) p
        let eL : {x : Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r) // p x} ≃ Unit :=
          { toFun := fun _ ↦ ()
            invFun := fun _ ↦ ⟨Sum.inl (), rfl⟩
            left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl u => cases u; rfl | inr _ => simp [p, Sum.isLeft] at hx
            right_inv := fun u ↦ by cases u; rfl }
        let eR : {x : Unit ⊕ (SubNodes l rt ⊕ SubNodes (rt + 1) r) // ¬ p x} ≃
            (SubNodes l rt ⊕ SubNodes (rt + 1) r) :=
          { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inr y, _ => y | Sum.inl _, hx => absurd rfl hx
            invFun := fun y ↦ ⟨Sum.inr y, by simp [p, Sum.isLeft]⟩
            left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => exact absurd rfl hx | inr _ => rfl
            right_inv := fun _ ↦ rfl }
        have hL := measurePreserving_piCongrLeft (fun _ : Unit ↦ (volume : Measure ℝ)) eL
        have hR := measurePreserving_piCongrLeft
          (fun _ : SubNodes l rt ⊕ SubNodes (rt + 1) r ↦ (volume : Measure ℝ)) eR
        have hcomp := (hL.prod hR).comp hp
        convert hcomp using 1
        ext f <;> rfl
      have h3 : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ) volume volume :=
        volume_preserving_funUnique Unit ℝ
      have h4 : MeasurePreserving
          (sumArrowEquivProdArrow (SubNodes l rt) (SubNodes (rt + 1) r) ℝ)
          volume volume := by
        let p : SubNodes l rt ⊕ SubNodes (rt + 1) r → Prop := fun x ↦ x.isLeft = true
        have hp := volume_preserving_piEquivPiSubtypeProd
          (fun _ : SubNodes l rt ⊕ SubNodes (rt + 1) r ↦ ℝ) p
        let eL : {x : SubNodes l rt ⊕ SubNodes (rt + 1) r // p x} ≃ SubNodes l rt :=
          { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inl y, _ => y | Sum.inr _, hx => absurd hx (by simp [p, Sum.isLeft])
            invFun := fun y ↦ ⟨Sum.inl y, rfl⟩
            left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => simp [p, Sum.isLeft] at hx
            right_inv := fun _ ↦ rfl }
        let eR : {x : SubNodes l rt ⊕ SubNodes (rt + 1) r // ¬ p x} ≃ SubNodes (rt + 1) r :=
          { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inr y, _ => y | Sum.inl _, hx => absurd rfl hx
            invFun := fun y ↦ ⟨Sum.inr y, by simp [p, Sum.isLeft]⟩
            left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => exact absurd rfl hx | inr _ => rfl
            right_inv := fun _ ↦ rfl }
        have hL := measurePreserving_piCongrLeft (fun _ : SubNodes l rt ↦ (volume : Measure ℝ)) eL
        have hR := measurePreserving_piCongrLeft (fun _ : SubNodes (rt + 1) r ↦ (volume : Measure ℝ)) eR
        have hcomp := (hL.prod hR).comp hp
        convert hcomp using 1
        ext f <;> rfl
      exact (h3.prod h4).comp (h2.comp h1)
    -- Now prove the `Measure.map` equality by checking `lintegral` of `s.indicator 1` for measurable `s`.
    refine Measure.ext fun s hs ↦ ?_
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    rw [lintegral_map (measurable_one.indicator hs) (measurable_subTreeMap T),
        lintegral_withDensity_eq_lintegral_mul _ (measurable_subTreeJac T)
          (g := fun u ↦ s.indicator 1 (subTreeMap T u))
          ((measurable_one.indicator hs).comp (measurable_subTreeMap T))]
    -- Transport both sides along `Φ`!
    let G : ℝ → (SubNodes l rt → ℝ) → (SubNodes (rt + 1) r → ℝ) → ℝ≥0∞ :=
      fun x wL wR ↦ s.indicator 1 (Φ.symm (x, (wL, wR)))
    have hG_meas : Measurable (fun p : ℝ × ((SubNodes l rt → ℝ) × (SubNodes (rt + 1) r → ℝ)) ↦
        G p.1 p.2.1 p.2.2) :=
      (measurable_one.indicator hs).comp Φ.symm.measurable
    -- Helper projection equations for `Φ` and `Φ.symm`:
    have hΦ_1 : ∀ f : SubNodes l r → ℝ, (Φ f).1 = f ⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩ := fun _ ↦ rfl
    have hΦ_21 : ∀ (f : SubNodes l r → ℝ) (k : SubNodes l rt),
        (Φ f).2.1 k = f ⟨k.1, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp k.2).1, by have := Finset.mem_Ico.mp k.2; omega⟩⟩ :=
      fun _ _ ↦ rfl
    have hΦ_22 : ∀ (f : SubNodes l r → ℝ) (k : SubNodes (rt + 1) r),
        (Φ f).2.2 k = f ⟨k.1, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp k.2; omega, (Finset.mem_Ico.mp k.2).2⟩⟩ :=
      fun _ _ ↦ rfl
    have hΦ_symm_rt : ∀ (x : ℝ) (uL : SubNodes l rt → ℝ) (uR : SubNodes (rt + 1) r → ℝ),
        Φ.symm (x, (uL, uR)) ⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩ = x := fun x uL uR ↦ by
      rw [← hΦ_1 (Φ.symm (x, (uL, uR))), Φ.apply_symm_apply]
    have hΦ_symm_L : ∀ (x : ℝ) (uL : SubNodes l rt → ℝ) (uR : SubNodes (rt + 1) r → ℝ) (k : SubNodes l rt),
        Φ.symm (x, (uL, uR)) ⟨k.1, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp k.2).1, by have := Finset.mem_Ico.mp k.2; omega⟩⟩ = uL k :=
      fun x uL uR k ↦ by rw [← hΦ_21 (Φ.symm (x, (uL, uR))) k, Φ.apply_symm_apply]
    have hΦ_symm_R : ∀ (x : ℝ) (uL : SubNodes l rt → ℝ) (uR : SubNodes (rt + 1) r → ℝ) (k : SubNodes (rt + 1) r),
        Φ.symm (x, (uL, uR)) ⟨k.1, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp k.2; omega, (Finset.mem_Ico.mp k.2).2⟩⟩ = uR k :=
      fun x uL uR k ↦ by rw [← hΦ_22 (Φ.symm (x, (uL, uR))) k, Φ.apply_symm_apply]
    -- Characterize `Φ (subTreeMap T u)` in terms of `Φ u = (x, (uL, uR))`:
    have hΦ_map : ∀ (x : ℝ) (uL : SubNodes l rt → ℝ) (uR : SubNodes (rt + 1) r → ℝ),
        Φ (subTreeMap T (Φ.symm (x, (uL, uR)))) =
          (x, (x • subTreeMap left uL, x • subTreeMap right uR)) := by
      intro x uL uR
      have hroot := hΦ_symm_rt x uL uR
      have hleft_val := hΦ_symm_L x uL uR
      have hright_val := hΦ_symm_R x uL uR
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [hΦ_1]
        have hrt_eq : T.root hlt = rt := rfl
        simp only [subTreeMap, hlt, ↓reduceDIte, hrt_eq, hroot]
        rw [show T.treeWeight hlt (extendSub (Φ.symm (x, (uL, uR)))) rt = 1 from T.treeWeight_root hlt _]
        ring
      · ext ⟨j, hj⟩
        rw [hΦ_21]
        have h1 := Finset.mem_Ico.mp hj
        have hlt_l : l < rt := by omega
        have hrt_eq : T.root hlt = rt := rfl
        simp only [Pi.smul_apply, smul_eq_mul, subTreeMap, hlt, hlt_l, ↓reduceDIte, hrt_eq, hroot]
        rw [IntervalBST.treeWeight_node_left hl hr left right _ h1.1 h1.2]
        congr 1
        congr 1
        · have hrl_ge := left.root_ge hlt_l
          have hrl_lt := left.root_lt hlt_l
          rw [extendSub, dif_pos (Finset.mem_Ico.mpr ⟨hrl_ge, by omega⟩)]
          exact hleft_val ⟨left.root hlt_l, Finset.mem_Ico.mpr ⟨hrl_ge, hrl_lt⟩⟩
        · unfold IntervalBST.treeWeight
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hm' := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
          rw [extendSub, dif_pos (Finset.mem_Ico.mpr ⟨hm'.1, by omega⟩),
              extendSub, dif_pos (Finset.mem_Ico.mpr hm')]
          exact hleft_val ⟨m, Finset.mem_Ico.mpr hm'⟩
      · ext ⟨j, hj⟩
        rw [hΦ_22]
        have h1 := Finset.mem_Ico.mp hj
        have hlt_r : rt + 1 < r := by omega
        have hrt_eq : T.root hlt = rt := rfl
        simp only [Pi.smul_apply, smul_eq_mul, subTreeMap, hlt, hlt_r, ↓reduceDIte, hrt_eq, hroot]
        rw [IntervalBST.treeWeight_node_right hl hr left right _ (by omega) h1.2]
        congr 1
        congr 1
        · have hrr_ge := right.root_ge hlt_r
          have hrr_lt := right.root_lt hlt_r
          rw [extendSub, dif_pos (Finset.mem_Ico.mpr ⟨by omega, hrr_lt⟩)]
          exact hright_val ⟨right.root hlt_r, Finset.mem_Ico.mpr ⟨hrr_ge, hrr_lt⟩⟩
        · unfold IntervalBST.treeWeight
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hm' := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
          rw [extendSub, dif_pos (Finset.mem_Ico.mpr ⟨by omega, hm'.2⟩),
              extendSub, dif_pos (Finset.mem_Ico.mpr hm')]
          exact hright_val ⟨m, Finset.mem_Ico.mpr hm'⟩
    -- Characterize `subTreeJac T (Φ.symm (x, (uL, uR)))`:
    have hΦ_jac : ∀ (x : ℝ) (uL : SubNodes l rt → ℝ) (uR : SubNodes (rt + 1) r → ℝ),
        subTreeJac T (Φ.symm (x, (uL, uR))) =
          ENNReal.ofReal (x ^ (r - l - 1)) * (subTreeJac left uL * subTreeJac right uR) := by
      intro x uL uR
      unfold subTreeJac
      rw [Fintype.prod_equiv eRoot _ (fun z ↦
        ENNReal.ofReal (((Φ.symm (x, (uL, uR))) (eRoot.symm z)) ^
          ((T.subInterval (eRoot.symm z).1).2 - (T.subInterval (eRoot.symm z).1).1 - 1))) (fun j ↦ by simp)]
      rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type]
      congr 1
      · have hrt_eq : eRoot.symm (Sum.inl ()) = ⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩ := rfl
        have hval := hΦ_symm_rt x uL uR
        have hsub : T.subInterval rt = (l, r) := by simp [T, IntervalBST.subInterval]
        rw [hrt_eq, hval, hsub]
      · congr 1
        · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
          have h1 := Finset.mem_Ico.mp hj
          have hval := hΦ_symm_L x uL uR ⟨j, hj⟩
          have hsub : T.subInterval j = left.subInterval j := by simp [T, IntervalBST.subInterval, h1.2]
          change ENNReal.ofReal ((Φ.symm (x, (uL, uR))) ⟨j, _⟩ ^ ((T.subInterval j).2 - (T.subInterval j).1 - 1)) = _
          rw [hval, hsub]
        · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
          have h1 := Finset.mem_Ico.mp hj
          have hne : j ≠ rt := by omega
          have hnl : ¬ j < rt := by omega
          have hval := hΦ_symm_R x uL uR ⟨j, hj⟩
          have hsub : T.subInterval j = right.subInterval j := by
            simp [T, IntervalBST.subInterval, hnl, hne]
          change ENNReal.ofReal ((Φ.symm (x, (uL, uR))) ⟨j, _⟩ ^ ((T.subInterval j).2 - (T.subInterval j).1 - 1)) = _
          rw [hval, hsub]
    -- Characterize `Φ ⁻¹' ... = subBox l r` and `Φ ⁻¹' ... = subTreeRegion T`:
    have hΦ_box : ∀ (x : ℝ) (uL : SubNodes l rt → ℝ) (uR : SubNodes (rt + 1) r → ℝ),
        Φ.symm (x, (uL, uR)) ∈ subBox l r ↔ x ∈ Ioo (0 : ℝ) 1 ∧ uL ∈ subBox l rt ∧ uR ∈ subBox (rt + 1) r := by
      intro x uL uR
      simp only [subBox, Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · intro h
        refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_⟩
        · simpa [hΦ_symm_rt] using h ⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩
        · have h1 := Finset.mem_Ico.mp k.2
          simpa [hΦ_symm_L] using h ⟨k.1, Finset.mem_Ico.mpr ⟨h1.1, by omega⟩⟩
        · have h1 := Finset.mem_Ico.mp k.2
          simpa [hΦ_symm_R] using h ⟨k.1, Finset.mem_Ico.mpr ⟨by omega, h1.2⟩⟩
      · rintro ⟨hx, hL, hR⟩ ⟨j, hj⟩
        have h1 := Finset.mem_Ico.mp hj
        by_cases hjeq : j = rt
        · subst hjeq; rw [hΦ_symm_rt]; exact hx
        · by_cases hjlt : j < rt
          · rw [hΦ_symm_L x uL uR ⟨j, Finset.mem_Ico.mpr ⟨h1.1, hjlt⟩⟩]
            exact hL ⟨j, Finset.mem_Ico.mpr ⟨h1.1, hjlt⟩⟩
          · rw [hΦ_symm_R x uL uR ⟨j, Finset.mem_Ico.mpr ⟨by omega, h1.2⟩⟩]
            exact hR ⟨j, Finset.mem_Ico.mpr ⟨by omega, h1.2⟩⟩
    have hΦ_reg : ∀ (x : ℝ) (wL : SubNodes l rt → ℝ) (wR : SubNodes (rt + 1) r → ℝ),
        Φ.symm (x, (wL, wR)) ∈ subTreeRegion T ↔
          x ∈ Ioo (0 : ℝ) 1 ∧ wL ∈ x • subTreeRegion left ∧ wR ∈ x • subTreeRegion right := by
      intro x wL wR
      have hroot := hΦ_symm_rt x wL wR
      have hL_ext : ∀ j, l ≤ j → j < rt → extendSub (Φ.symm (x, (wL, wR))) j = extendSub wL j := fun j h1 h2 ↦ by
        rw [extendSub, dif_pos (Finset.mem_Ico.mpr ⟨h1, by omega⟩),
            extendSub, dif_pos (Finset.mem_Ico.mpr ⟨h1, h2⟩)]
        exact hΦ_symm_L x wL wR ⟨j, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩
      have hR_ext : ∀ j, rt + 1 ≤ j → j < r → extendSub (Φ.symm (x, (wL, wR))) j = extendSub wR j := fun j h1 h2 ↦ by
        rw [extendSub, dif_pos (Finset.mem_Ico.mpr ⟨by omega, h2⟩),
            extendSub, dif_pos (Finset.mem_Ico.mpr ⟨h1, h2⟩)]
        exact hΦ_symm_R x wL wR ⟨j, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩
      have hinReg_congr : ∀ {a b : ℕ} (S : IntervalBST a b) (v₁ v₂ : ℕ → ℝ),
          (∀ j, a ≤ j → j < b → v₁ j = v₂ j) → (S.inRegion v₁ ↔ S.inRegion v₂) := by
        intro a b S
        induction S with
        | empty _ => intro _ _ _; rfl
        | @node a b rt' hl' hr' L' R' ihL ihR =>
          intro v₁ v₂ hcongr
          simp only [IntervalBST.inRegion]
          have h1 : (∀ k, a ≤ k → k < b → k ≠ rt' → v₁ k < v₁ rt') ↔
              (∀ k, a ≤ k → k < b → k ≠ rt' → v₂ k < v₂ rt') := by
            constructor <;> intro h k hk1 hk2 hne
            · rw [← hcongr k hk1 hk2, ← hcongr rt' hl' hr']; exact h k hk1 hk2 hne
            · rw [hcongr k hk1 hk2, hcongr rt' hl' hr']; exact h k hk1 hk2 hne
          rw [h1, ihL v₁ v₂ (fun j h1 h2 ↦ hcongr j h1 (by omega)),
              ihR v₁ v₂ (fun j h1 h2 ↦ hcongr j (by omega) h2)]
      have hinReg_mul : ∀ {a b : ℕ} (S : IntervalBST a b) {c : ℝ} (_hc : 0 < c) (v : ℕ → ℝ),
          S.inRegion (fun j ↦ c * v j) ↔ S.inRegion v := by
        intro a b S c hc v
        induction S with
        | empty _ => rfl
        | @node a b rt' hl' hr' L' R' ihL ihR =>
          simp only [IntervalBST.inRegion, mul_lt_mul_iff_right₀ hc, ihL, ihR]
      have hsmul_mem : ∀ {a b : ℕ} (S : IntervalBST a b) {c : ℝ} (hc : 0 < c) (v : SubNodes a b → ℝ),
          v ∈ c • subTreeRegion S ↔
            (∀ k, 0 < v k ∧ v k < c) ∧ S.inRegion (extendSub v) := by
        intro a b S c hc v
        simp only [Set.mem_smul_set, subTreeRegion, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨w, ⟨hw, hreg⟩, rfl⟩
          refine ⟨fun k ↦ ⟨mul_pos hc (hw k).1, by show c * w k < c; nlinarith [(hw k).2]⟩, ?_⟩
          have hcongr : S.inRegion (extendSub (c • w)) ↔ S.inRegion (fun j ↦ c * extendSub w j) :=
            hinReg_congr S _ _ fun j h1 h2 ↦ by simp [extendSub, Finset.mem_Ico.mpr ⟨h1, h2⟩]
          exact hcongr.mpr ((hinReg_mul S hc _).mpr hreg)
        · rintro ⟨hv, hreg⟩
          refine ⟨c⁻¹ • v, ⟨fun k ↦ ⟨mul_pos (inv_pos.mpr hc) (hv k).1, ?_⟩, ?_⟩, by ext k; simp [hc.ne']⟩
          · change c⁻¹ * v k < 1; rw [inv_mul_lt_iff₀ hc]; simpa using (hv k).2
          · have hcongr : S.inRegion (extendSub (c⁻¹ • v)) ↔ S.inRegion (fun j ↦ c⁻¹ * extendSub v j) :=
              hinReg_congr S _ _ fun j h1 h2 ↦ by simp [extendSub, Finset.mem_Ico.mpr ⟨h1, h2⟩]
            exact hcongr.mpr ((hinReg_mul S (inv_pos.mpr hc) _).mpr hreg)
      constructor
      · rintro ⟨hmem, hmax, hLreg, hRreg⟩
        have hx : x ∈ Ioo (0 : ℝ) 1 := by simpa [hroot] using hmem ⟨rt, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩
        refine ⟨hx, (hsmul_mem left hx.1 wL).mpr ⟨fun k ↦ ?_, ?_⟩,
                    (hsmul_mem right hx.1 wR).mpr ⟨fun k ↦ ?_, ?_⟩⟩
        · have hk := Finset.mem_Ico.mp k.2
          have h1 := hmem ⟨k.1, Finset.mem_Ico.mpr ⟨hk.1, by omega⟩⟩
          have hne : k.1 ≠ rt := by omega
          have hval := hΦ_symm_L x wL wR k
          have hlt' := hmax k.1 hk.1 (by omega) hne
          rw [hL_ext k.1 hk.1 hk.2, show extendSub wL k.1 = wL k by simp [extendSub, k.2],
              show extendSub (Φ.symm (x, (wL, wR))) rt = x by simp [extendSub, Finset.mem_Ico.mpr ⟨hl, hr⟩, hroot]] at hlt'
          rw [hval] at h1
          exact ⟨h1.1, hlt'⟩
        · exact (hinReg_congr left _ _ hL_ext).mp hLreg
        · have hk := Finset.mem_Ico.mp k.2
          have h1 := hmem ⟨k.1, Finset.mem_Ico.mpr ⟨by omega, hk.2⟩⟩
          have hne : k.1 ≠ rt := by omega
          have hval := hΦ_symm_R x wL wR k
          have hlt' := hmax k.1 (by omega) hk.2 hne
          rw [hR_ext k.1 hk.1 hk.2, show extendSub wR k.1 = wR k by simp [extendSub, k.2],
              show extendSub (Φ.symm (x, (wL, wR))) rt = x by simp [extendSub, Finset.mem_Ico.mpr ⟨hl, hr⟩, hroot]] at hlt'
          rw [hval] at h1
          exact ⟨h1.1, hlt'⟩
        · exact (hinReg_congr right _ _ hR_ext).mp hRreg
      · rintro ⟨hx, hL, hR⟩
        obtain ⟨hwL, hLreg⟩ := (hsmul_mem left hx.1 wL).mp hL
        obtain ⟨hwR, hRreg⟩ := (hsmul_mem right hx.1 wR).mp hR
        refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun k hk1 hk2 hne ↦ ?_,
                (hinReg_congr left _ _ hL_ext).mpr hLreg, (hinReg_congr right _ _ hR_ext).mpr hRreg⟩
        · have hj' := Finset.mem_Ico.mp hj
          by_cases hjeq : j = rt
          · subst hjeq; simpa [hroot] using hx
          · by_cases hjlt : j < rt
            · have hval := hΦ_symm_L x wL wR ⟨j, Finset.mem_Ico.mpr ⟨hj'.1, hjlt⟩⟩
              rw [hval]
              have hk := hwL ⟨j, Finset.mem_Ico.mpr ⟨hj'.1, hjlt⟩⟩
              exact ⟨hk.1, hk.2.trans hx.2⟩
            · have hval := hΦ_symm_R x wL wR ⟨j, Finset.mem_Ico.mpr ⟨by omega, hj'.2⟩⟩
              rw [hval]
              have hk := hwR ⟨j, Finset.mem_Ico.mpr ⟨by omega, hj'.2⟩⟩
              exact ⟨hk.1, hk.2.trans hx.2⟩
        · rw [show extendSub (Φ.symm (x, (wL, wR))) rt = x by simp [extendSub, Finset.mem_Ico.mpr ⟨hl, hr⟩, hroot]]
          by_cases hklt : k < rt
          · rw [hL_ext k hk1 hklt, show extendSub wL k = wL ⟨k, Finset.mem_Ico.mpr ⟨hk1, hklt⟩⟩ by
              simp [extendSub, Finset.mem_Ico.mpr ⟨hk1, hklt⟩]]
            exact (hwL ⟨k, Finset.mem_Ico.mpr ⟨hk1, hklt⟩⟩).2
          · rw [hR_ext k (by omega) hk2, show extendSub wR k = wR ⟨k, Finset.mem_Ico.mpr ⟨by omega, hk2⟩⟩ by
              rw [extendSub, dif_pos (Finset.mem_Ico.mpr ⟨by omega, hk2⟩)]]
            exact (hwR ⟨k, Finset.mem_Ico.mpr ⟨by omega, hk2⟩⟩).2
    -- Now evaluate LHS and RHS via `hΦ.symm.lintegral_comp` and Tonelli!
    have hLHS : ∫⁻ u in subBox l r, subTreeJac T u * s.indicator 1 (subTreeMap T u) =
        ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ (r - l - 1)) *
            ∫⁻ uL in subBox l rt,
              subTreeJac left uL *
                ∫⁻ uR in subBox (rt + 1) r,
                  subTreeJac right uR * G x (x • subTreeMap left uL) (x • subTreeMap right uR) := by
      let Fu : (SubNodes l r → ℝ) → ℝ≥0∞ :=
        (subBox l r).indicator (fun u ↦ subTreeJac T u * s.indicator 1 (subTreeMap T u))
      have hFu_meas : Measurable Fu :=
        ((measurable_subTreeJac T).mul ((measurable_one.indicator hs).comp (measurable_subTreeMap T))).indicator
          (measurableSet_subBox l r)
      rw [← lintegral_indicator (measurableSet_subBox l r)]
      change ∫⁻ u, Fu u = _
      rw [← hΦ.symm.lintegral_comp hFu_meas, Measure.volume_eq_prod,
          lintegral_prod (f := fun p ↦ Fu (Φ.symm p)) (hFu_meas.comp Φ.symm.measurable).aemeasurable]
      rw [← lintegral_indicator isOpen_Ioo.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, Measure.volume_eq_prod,
            lintegral_prod (f := fun y ↦ Fu (Φ.symm (x, y)))
              ((hFu_meas.comp Φ.symm.measurable).comp measurable_prodMk_left).aemeasurable]
        rw [← lintegral_const_mul _ (by
          refine (measurable_subTreeJac left).mul ?_
          have hR_m : Measurable (fun p : (SubNodes l rt → ℝ) × (SubNodes (rt + 1) r → ℝ) ↦
              (subBox (rt + 1) r).indicator
                (fun uR ↦ subTreeJac right uR * G x (x • subTreeMap left p.1) (x • subTreeMap right uR)) p.2) := by
            refine ((measurable_subTreeJac right).comp measurable_snd).mul ?_ |>.indicator
              (measurable_snd (measurableSet_subBox (rt + 1) r))
            exact hG_meas.comp (measurable_const.prodMk
              (((measurable_const_smul x).comp ((measurable_subTreeMap left).comp measurable_fst)).prodMk
                ((measurable_const_smul x).comp ((measurable_subTreeMap right).comp measurable_snd))))
          simpa [lintegral_indicator (measurableSet_subBox (rt + 1) r)] using hR_m.lintegral_prod_right')]
        rw [← lintegral_indicator (measurableSet_subBox l rt)]
        refine lintegral_congr fun uL ↦ ?_
        by_cases huL : uL ∈ subBox l rt
        · rw [Set.indicator_of_mem huL, ← lintegral_const_mul _ (by
            refine (measurable_subTreeJac right).mul ?_
            exact hG_meas.comp (measurable_const.prodMk
              (measurable_const.prodMk ((measurable_const_smul x).comp (measurable_subTreeMap right)))))]
          rw [← lintegral_const_mul _ (by
            refine measurable_const.mul ((measurable_subTreeJac right).mul ?_)
            exact hG_meas.comp (measurable_const.prodMk
              (measurable_const.prodMk ((measurable_const_smul x).comp (measurable_subTreeMap right)))))]
          rw [← lintegral_indicator (measurableSet_subBox (rt + 1) r)]
          refine lintegral_congr fun uR ↦ ?_
          by_cases huR : uR ∈ subBox (rt + 1) r
          · rw [Set.indicator_of_mem huR]
            dsimp only [Fu]
            rw [Set.indicator_of_mem ((hΦ_box x uL uR).mpr ⟨hx, huL, huR⟩), hΦ_jac]
            have hGeq : s.indicator 1 (subTreeMap T (Φ.symm (x, (uL, uR)))) =
                G x (x • subTreeMap left uL) (x • subTreeMap right uR) := by
              change s.indicator 1 (subTreeMap T (Φ.symm (x, (uL, uR)))) =
                s.indicator 1 (Φ.symm (x, (x • subTreeMap left uL, x • subTreeMap right uR)))
              rw [← hΦ_map x uL uR, Φ.symm_apply_apply]
            rw [hGeq, mul_assoc, mul_assoc]
          · rw [Set.indicator_of_notMem huR]
            dsimp [Fu]
            rw [Set.indicator_of_notMem (mt (hΦ_box x uL uR).mp (by tauto))]
        · rw [Set.indicator_of_notMem huL]
          have hzero : ∀ uR, Fu (Φ.symm (x, (uL, uR))) = 0 := fun uR ↦ by
            dsimp [Fu]; rw [Set.indicator_of_notMem (mt (hΦ_box x uL uR).mp (by tauto))]
          simp [hzero]
      · rw [Set.indicator_of_notMem hx]
        have hzero : ∀ p, Fu (Φ.symm (x, p)) = 0 := fun ⟨uL, uR⟩ ↦ by
          dsimp [Fu]; rw [Set.indicator_of_notMem (mt (hΦ_box x uL uR).mp (by tauto))]
        simp [hzero]
    have hRHS : ∫⁻ w in subTreeRegion T, s.indicator 1 w =
        ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ (r - l - 1)) *
            ∫⁻ uL in subBox l rt,
              subTreeJac left uL *
                ∫⁻ uR in subBox (rt + 1) r,
                  subTreeJac right uR * G x (x • subTreeMap left uL) (x • subTreeMap right uR) := by
      let Fw : (SubNodes l r → ℝ) → ℝ≥0∞ := (subTreeRegion T).indicator (s.indicator 1)
      have hFw_meas : Measurable Fw := (measurable_one.indicator hs).indicator (measurableSet_subTreeRegion T)
      rw [← lintegral_indicator (measurableSet_subTreeRegion T)]
      change ∫⁻ w, Fw w = _
      rw [← hΦ.symm.lintegral_comp hFw_meas, Measure.volume_eq_prod,
          lintegral_prod (f := fun p ↦ Fw (Φ.symm p)) (hFw_meas.comp Φ.symm.measurable).aemeasurable]
      rw [← lintegral_indicator isOpen_Ioo.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, Measure.volume_eq_prod,
            lintegral_prod (f := fun y ↦ Fw (Φ.symm (x, y)))
              ((hFw_meas.comp Φ.symm.measurable).comp measurable_prodMk_left).aemeasurable]
        have hinner : ∀ wL : SubNodes l rt → ℝ,
            (∫⁻ wR : SubNodes (rt + 1) r → ℝ, Fw (Φ.symm (x, (wL, wR)))) =
              (x • subTreeRegion left).indicator
                (fun wL ↦ ENNReal.ofReal (x ^ (r - (rt + 1))) *
                  ∫⁻ uR in subBox (rt + 1) r, subTreeJac right uR * G x wL (x • subTreeMap right uR)) wL := by
          intro wL
          by_cases hwL : wL ∈ x • subTreeRegion left
          · rw [Set.indicator_of_mem hwL]
            have hmeas_xR : MeasurableSet (x • subTreeRegion right) := by
              have hpre : x • subTreeRegion right = (fun v : SubNodes (rt + 1) r → ℝ ↦ x⁻¹ • v) ⁻¹' subTreeRegion right := by
                ext v; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hx.1.ne']
              rw [hpre]; exact (measurable_const_smul x⁻¹) (measurableSet_subTreeRegion right)
            have hcongrR : (∫⁻ wR : SubNodes (rt + 1) r → ℝ, Fw (Φ.symm (x, (wL, wR)))) =
                ∫⁻ wR in x • subTreeRegion right, G x wL wR := by
              rw [← lintegral_indicator hmeas_xR]
              refine lintegral_congr fun wR ↦ ?_
              by_cases hwR : wR ∈ x • subTreeRegion right
              · rw [Set.indicator_of_mem hwR]
                dsimp [Fw, G]
                rw [Set.indicator_of_mem ((hΦ_reg x wL wR).mpr ⟨hx, hwL, hwR⟩)]
              · rw [Set.indicator_of_notMem hwR]
                dsimp [Fw]
                rw [Set.indicator_of_notMem (mt (hΦ_reg x wL wR).mp (by tauto))]
            rw [hcongrR]
            have hG_wR : Measurable (fun wR ↦ G x wL wR) :=
              hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            rw [setLIntegral_smul_pi hx.1 (measurableSet_subTreeRegion right) hG_wR]
            have hcardR : Fintype.card (SubNodes (rt + 1) r) = r - (rt + 1) := by
              simp [SubNodes]
            rw [hcardR]
            congr 1
            rw [← ihr,
                lintegral_map (f := fun wR ↦ G x wL (x • wR))
                  (hG_wR.comp (measurable_const_smul x)) (measurable_subTreeMap right),
                lintegral_withDensity_eq_lintegral_mul _ (measurable_subTreeJac right)
                  (g := fun uR ↦ G x wL (x • subTreeMap right uR))
                  ((hG_wR.comp (measurable_const_smul x)).comp (measurable_subTreeMap right))]
            rfl
          · rw [Set.indicator_of_notMem hwL]
            have hzero : ∀ wR, Fw (Φ.symm (x, (wL, wR))) = 0 := fun wR ↦ by
              dsimp [Fw]; rw [Set.indicator_of_notMem (mt (hΦ_reg x wL wR).mp (by tauto))]
            simp [hzero]
        simp_rw [hinner]
        have hmeas_xL : MeasurableSet (x • subTreeRegion left) := by
          have hpre : x • subTreeRegion left = (fun v : SubNodes l rt → ℝ ↦ x⁻¹ • v) ⁻¹' subTreeRegion left := by
            ext v; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hx.1.ne']
          rw [hpre]; exact (measurable_const_smul x⁻¹) (measurableSet_subTreeRegion left)
        rw [lintegral_indicator hmeas_xL]
        have houter_meas : Measurable (fun wL : SubNodes l rt → ℝ ↦
            ENNReal.ofReal (x ^ (r - (rt + 1))) *
              ∫⁻ uR in subBox (rt + 1) r, subTreeJac right uR * G x wL (x • subTreeMap right uR)) := by
          refine measurable_const.mul ?_
          have hm : Measurable (fun p : (SubNodes l rt → ℝ) × (SubNodes (rt + 1) r → ℝ) ↦
              (subBox (rt + 1) r).indicator
                (fun uR ↦ subTreeJac right uR * G x p.1 (x • subTreeMap right uR)) p.2) :=
            (((measurable_subTreeJac right).comp measurable_snd).mul
              (hG_meas.comp (measurable_const.prodMk
                (measurable_fst.prodMk ((measurable_const_smul x).comp ((measurable_subTreeMap right).comp measurable_snd)))))).indicator
              (measurable_snd (measurableSet_subBox (rt + 1) r))
          simpa [lintegral_indicator (measurableSet_subBox (rt + 1) r)] using hm.lintegral_prod_right'
        rw [setLIntegral_smul_pi hx.1 (measurableSet_subTreeRegion left) houter_meas]
        have hcardL : Fintype.card (SubNodes l rt) = rt - l := by simp [SubNodes]
        rw [hcardL, ← ihl,
            lintegral_map
              (f := fun wL ↦ ENNReal.ofReal (x ^ (r - (rt + 1))) *
                ∫⁻ uR in subBox (rt + 1) r, subTreeJac right uR * G x (x • wL) (x • subTreeMap right uR))
              (houter_meas.comp (measurable_const_smul x)) (measurable_subTreeMap left),
            lintegral_withDensity_eq_lintegral_mul _ (measurable_subTreeJac left)
              (g := fun uL ↦ ENNReal.ofReal (x ^ (r - (rt + 1))) *
                ∫⁻ uR in subBox (rt + 1) r, subTreeJac right uR * G x (x • subTreeMap left uL) (x • subTreeMap right uR))
              ((houter_meas.comp (measurable_const_smul x)).comp (measurable_subTreeMap left))]
        have hpull : ∀ uL,
            subTreeJac left uL * (ENNReal.ofReal (x ^ (r - (rt + 1))) *
              ∫⁻ uR in subBox (rt + 1) r, subTreeJac right uR * G x (x • subTreeMap left uL) (x • subTreeMap right uR)) =
            ENNReal.ofReal (x ^ (r - (rt + 1))) *
              (subTreeJac left uL *
                ∫⁻ uR in subBox (rt + 1) r, subTreeJac right uR * G x (x • subTreeMap left uL) (x • subTreeMap right uR)) :=
          fun uL ↦ by ring
        simp only [Pi.mul_apply]
        simp_rw [hpull]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (pow_nonneg hx.1.le _), ← pow_add,
            show (rt - l) + (r - (rt + 1)) = r - l - 1 by omega]
      · rw [Set.indicator_of_notMem hx]
        have hzero : ∀ p, Fw (Φ.symm (x, p)) = 0 := fun ⟨wL, wR⟩ ↦ by
          dsimp [Fw]; rw [Set.indicator_of_notMem (mt (hΦ_reg x wL wR).mp (by tauto))]
        simp [hzero]
    exact hLHS.trans hRHS.symm

end PosetSelbergCartesian

