import IncidenceInvolution.BipartiteBottleneck
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Characteristic-2 Unique-Intermediate Obstruction, Recursive Zykov Poset Tower,
# Exact Extremal Involution Width Functions in Both Characteristics,
# Universal Commutative-Ring Unboundedness, and Tight `log₂ h + O(1)` Bipartite Lower Bound

Pure-Mathlib formalization building incrementally on `HelperD005_1` (`D-005.1`):
1. **Characteristic-2 unique-intermediate covering-path chromatic obstruction**
   (`uniqLineGraph_colorable_of_isProdInvolutions_char_two`) and **Harner–Entringer subset
   coloring lift** (`hasse_colorable_two_pow_of_uniqLineGraph_colorable`): over any nontrivial
   characteristic-2 ring `R` without zero divisors, `U = ∏_{i < k} A_i` (`A_i^2 = 1`) induces a
   proper `k`-coloring of `uniqLineGraph P`; when `HasUniqueTwoPathIntermediate P` holds,
   `χ(H(P)) ≤ 2^k`.
2. **Explicit recursive Zykov poset tower `ZykovPoset n`** (height `n + 1`):
   simultaneously achieves exact height `n + 1` (explicit strict rank `ZykovPoset n → Fin (n + 1)`),
   exact Hasse chromatic number `n + 1` (`Colorable (n + 1) ∧ ¬ Colorable n`), and global unique
   length-2 covering-path intermediates (`HasUniqueTwoPathIntermediate (ZykovPoset n)`).
3. **Exact extremal involution width height functions in both characteristics**:
   for every `h ≥ 2`, `W_K(h) = 1 + ⌈log₂ h⌉` over any field `K` with `char K ≠ 2`
   (`extremal_involution_width_of_height_char_ne_two`) and `W_R(h) = ⌈log₂ h⌉` over any
   nontrivial characteristic-2 ring `R` without zero divisors
   (`extremal_involution_width_of_height_char_two`), both achieved with zero error by
   `ZykovPoset (h - 1)` — establishing unbounded involution width in characteristic 2 and an
   exact separation of `1` on the same poset.
4. **Universal unboundedness over all nontrivial commutative rings**
   (`involution_width_unbounded_commRing`): for every `[CommRing R] [Nontrivial R]` and `k : ℕ`,
   via Krull maximal ideal quotient pushforward, `ZykovPoset (2^k)` satisfies
   `¬ IsProdInvolutionsLe (zeta R (ZykovPoset (2^k))) k ∧ IsProdInvolutions ... (k + 2)`.
5. **Tight `log₂ h + O(1)` height bound for bipartite Hasse graphs**
   (`bipartite_hasse_tight_height_involution_width`): via the linear rank lemma
   `SplitBlowSub.strictRank : SplitBlowSub Q d → Fin (2 * h - 1)` applied to
   `Q = ZykovPoset (2^(k - 1))`, for every field `K` (`char K ≠ 2`) and `k ≥ 1`, there exists a
   finite poset `P` with bipartite Hasse graph (`χ(H(P)) = 2`), height `≤ 2^k + 1`, and
   involution width trapped in `{k + 1, k + 2}` (within `1` of the unconstrained height ceiling).
-/

open Finset

namespace IncidenceAlgebra

/-! ### 1. Characteristic-2 Unique-Intermediate Covering-Path Chromatic Obstruction -/

section CharTwoObstruction

/-- The unique-intermediate covering-path graph `L_uniq(P)`: vertices are covering edges
`e.1 ⋖ e.2` of `P`, and two covering edges are adjacent iff they form a length-2 covering path
`a ⋖ b ⋖ c` whose open interval `(a, c)` equals `{b}` (symmetrized). -/
def uniqLineGraph (P : Type*) [PartialOrder P] :
    SimpleGraph {e : P × P // e.1 ⋖ e.2} where
  Adj e₁ e₂ :=
    (e₁.1.2 = e₂.1.1 ∧ ∀ z : P, e₁.1.1 < z → z < e₂.1.2 → z = e₁.1.2) ∨
    (e₂.1.2 = e₁.1.1 ∧ ∀ z : P, e₂.1.1 < z → z < e₁.1.2 → z = e₂.1.2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun e h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact e.2.ne h.symm⟩

/-- Global unique length-2 covering-path intermediate property: every `a ⋖ b ⋖ c` has
`(a, c) = {b}`. -/
def HasUniqueTwoPathIntermediate (P : Type*) [PartialOrder P] : Prop :=
  ∀ {a b c : P}, a ⋖ b → b ⋖ c → ∀ z : P, a < z → z < c → z = b

private theorem add_self_eq_zero_of_two_eq_zero {R : Type*} [Ring R] (h2 : (2 : R) = 0) (a : R) :
    a + a = 0 := by
  calc a + a = (1 + 1) * a := by rw [add_mul, one_mul]
    _ = (2 : R) * a := by rw [one_add_one_eq_two]
    _ = 0 := by rw [h2, zero_mul]

private theorem neg_eq_self_of_two_eq_zero {R : Type*} [Ring R] (h2 : (2 : R) = 0) (a : R) :
    -a = a := by
  have h := add_self_eq_zero_of_two_eq_zero h2 a
  exact neg_eq_of_add_eq_zero_right h

private theorem diag_eq_one_of_sq_eq_one_char_two
    {R P : Type*} [Ring R] [NoZeroDivisors R] (h2 : (2 : R) = 0)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    {A : IncidenceAlgebra R P} (hA : A ^ 2 = 1) (x : P) :
    A x x = 1 := by
  have hdiag : A x x * A x x = 1 := by
    have h1 := congrArg (fun f : IncidenceAlgebra R P ↦ f x x) hA
    rw [sq, mul_apply_diag, one_apply] at h1
    simpa using h1
  have hsq0 : (A x x - 1) * (A x x - 1) = 0 := by
    calc (A x x - 1) * (A x x - 1)
        = (A x x * A x x - A x x) - (A x x - 1) := by
          rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one]
      _ = A x x * A x x + (-(A x x) + -(A x x)) + 1 := by
          simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
          abel
      _ = 1 + 0 + 1 := by rw [hdiag, add_self_eq_zero_of_two_eq_zero h2]
      _ = 1 + 1 := by rw [add_zero]
      _ = 0 := add_self_eq_zero_of_two_eq_zero h2 1
  rcases mul_eq_zero.mp hsq0 with h | h <;> exact sub_eq_zero.mp h

private theorem sub_one_sq_eq_zero_char_two
    {R P : Type*} [Ring R] (h2 : (2 : R) = 0)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    {A : IncidenceAlgebra R P} (hA : A ^ 2 = 1) :
    (A - 1) ^ 2 = 0 := by
  have h2I : (2 : IncidenceAlgebra R P) = 0 := by
    rw [← one_add_one_eq_two]
    ext x y
    rw [add_apply, zero_apply]
    exact add_self_eq_zero_of_two_eq_zero h2 _
  calc (A - 1) ^ 2
      = (A - 1) * (A - 1) := sq _
    _ = (A * A - A) - (A - 1) := by rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one]
    _ = A ^ 2 + (-A + -A) + 1 := by
        rw [sq]; simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]; abel
    _ = 1 + 0 + 1 := by rw [hA, add_self_eq_zero_of_two_eq_zero h2I]
    _ = 1 + 1 := by rw [add_zero]
    _ = 0 := add_self_eq_zero_of_two_eq_zero h2I 1

private theorem list_prod_diag_eq_one
    {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (L : List (IncidenceAlgebra R P)) (hdiag : ∀ A ∈ L, ∀ x : P, A x x = 1) (x : P) :
    L.prod x x = 1 := by
  induction L with
  | nil => simp
  | cons A t ih =>
    rw [List.prod_cons, mul_apply_diag, hdiag A List.mem_cons_self x,
      ih (fun B hB ↦ hdiag B (List.mem_cons_of_mem _ hB)), mul_one]

private theorem list_prod_apply_covBy_eq_sum
    {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (L : List (IncidenceAlgebra R P)) (hdiag : ∀ A ∈ L, ∀ x : P, A x x = 1)
    {x y : P} (hxy : x ⋖ y) :
    L.prod x y = ∑ i : Fin L.length, L[i] x y := by
  induction L with
  | nil =>
    simp [hxy.ne]
  | cons A t ih =>
    rw [List.prod_cons, mul_apply_covBy _ _ hxy,
      hdiag A List.mem_cons_self x, one_mul,
      list_prod_diag_eq_one t (fun B hB ↦ hdiag B (List.mem_cons_of_mem _ hB)) y, mul_one,
      ih (fun B hB ↦ hdiag B (List.mem_cons_of_mem _ hB)), add_comm]
    symm
    exact Fin.sum_univ_succ (fun i : Fin (t.length + 1) ↦ (A :: t)[i] x y)

private theorem mul_covBy_eq_zero_of_sq_zero_diag_zero
    {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    {N : IncidenceAlgebra R P} (hN2 : N ^ 2 = 0) (hdiag : ∀ x : P, N x x = 0)
    {a b c : P} (hab : a ⋖ b) (hbc : b ⋖ c)
    (huniq : ∀ z : P, a < z → z < c → z = b) :
    N a b * N b c = 0 := by
  have h0 : (N * N) a c = 0 := by
    rw [← sq, hN2, zero_apply]
  rw [mul_apply, Finset.sum_eq_single b] at h0
  · exact h0
  · intro z _ hzb
    by_cases haz : a ≤ z
    · by_cases hzc : z ≤ c
      · by_cases hza : z = a
        · subst hza; rw [hdiag z, zero_mul]
        · by_cases hzc' : z = c
          · subst hzc'; rw [hdiag z, mul_zero]
          · exfalso
            exact hzb (huniq z (lt_of_le_of_ne haz (Ne.symm hza)) (lt_of_le_of_ne hzc hzc'))
      · rw [N.apply_eq_zero_of_not_le hzc, mul_zero]
    · rw [N.apply_eq_zero_of_not_le haz, zero_mul]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

/-- **Theorem 1a (Characteristic-2 Unique-Intermediate Covering-Path Chromatic Obstruction)**:
Over any nontrivial ring `R` of characteristic `2` without zero divisors, if `U ∈ I(P, R)` is
a product of `k` involutions and is nonzero on every covering edge of `P`, then
`uniqLineGraph P` is `k`-colorable. -/
theorem uniqLineGraph_colorable_of_isProdInvolutions_char_two
    {R P : Type*} [Ring R] [NoZeroDivisors R] [Nontrivial R] (h2 : (2 : R) = 0)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    {U : IncidenceAlgebra R P} {k : ℕ}
    (hk : IsProdInvolutions U k) (hcov : ∀ {x y : P}, x ⋖ y → U x y ≠ 0) :
    (uniqLineGraph P).Colorable k := by
  classical
  rcases hk with ⟨L, rfl, hL, rfl⟩
  have hdiag : ∀ A ∈ L, ∀ x : P, A x x = 1 :=
    fun A hA x ↦ diag_eq_one_of_sq_eq_one_char_two h2 (hL A hA) x
  have hex : ∀ e : {e : P × P // e.1 ⋖ e.2}, ∃ i : Fin L.length, L[i] e.1.1 e.1.2 ≠ 0 := by
    intro e
    have hne : L.prod e.1.1 e.1.2 ≠ 0 := hcov e.2
    rw [list_prod_apply_covBy_eq_sum L hdiag e.2] at hne
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun i _ ↦ hall i)
  let col : {e : P × P // e.1 ⋖ e.2} → Fin L.length := fun e ↦ Classical.choose (hex e)
  have hcol_spec : ∀ e, L[col e] e.1.1 e.1.2 ≠ 0 := fun e ↦ Classical.choose_spec (hex e)
  have hvalid : ∀ {e₁ e₂ : {e : P × P // e.1 ⋖ e.2}},
      (uniqLineGraph P).Adj e₁ e₂ → col e₁ ≠ col e₂ := by
    have hstep : ∀ {e₁ e₂ : {e : P × P // e.1 ⋖ e.2}},
        e₁.1.2 = e₂.1.1 →
        (∀ z : P, e₁.1.1 < z → z < e₂.1.2 → z = e₁.1.2) →
        col e₁ ≠ col e₂ := by
      intro e₁ e₂ hjoin huniq heq
      set i := col e₁
      have h1 : L[i] e₁.1.1 e₁.1.2 ≠ 0 := hcol_spec e₁
      have h2' : L[i] e₂.1.1 e₂.1.2 ≠ 0 := by simpa [i, heq] using hcol_spec e₂
      let N : IncidenceAlgebra R P := L[i] - 1
      have hN2 : N ^ 2 = 0 := sub_one_sq_eq_zero_char_two h2 (hL L[i] (List.getElem_mem _))
      have hNdiag : ∀ x : P, N x x = 0 := fun x ↦ by
        change L[i] x x - (1 : IncidenceAlgebra R P) x x = 0
        rw [one_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          hdiag L[i] (List.getElem_mem _) x, sub_self]
      have hbc : e₁.1.2 ⋖ e₂.1.2 := hjoin ▸ e₂.2
      have hmul0 : N e₁.1.1 e₁.1.2 * N e₁.1.2 e₂.1.2 = 0 :=
        mul_covBy_eq_zero_of_sq_zero_diag_zero hN2 hNdiag e₁.2 hbc huniq
      have hNe1 : N e₁.1.1 e₁.1.2 = L[i] e₁.1.1 e₁.1.2 := by
        simp [N, sub_apply, one_apply, e₁.2.ne]
      have hNe2 : N e₁.1.2 e₂.1.2 = L[i] e₂.1.1 e₂.1.2 := by
        have hsub : N e₁.1.2 e₂.1.2 = L[i] e₁.1.2 e₂.1.2 := by
          simp [N, sub_apply, one_apply, hbc.ne]
        rw [hsub]
        exact congrArg (fun x ↦ L[i] x e₂.1.2) hjoin
      rw [hNe1, hNe2] at hmul0
      rcases mul_eq_zero.mp hmul0 with h | h
      · exact h1 h
      · exact h2' h
    intro e₁ e₂ hadj
    rcases hadj with ⟨hj, hu⟩ | ⟨hj, hu⟩
    · exact hstep hj hu
    · exact (hstep hj hu).symm
  exact ⟨SimpleGraph.Coloring.mk col hvalid⟩

/-- **Theorem 1b (Harner–Entringer Subset Coloring Lift)**:
If `P` satisfies `HasUniqueTwoPathIntermediate P` and `uniqLineGraph P` is `k`-colorable,
then the Hasse graph `SimpleGraph.hasse P` is `2^k`-colorable. -/
theorem hasse_colorable_two_pow_of_uniqLineGraph_colorable
    {P : Type*} [PartialOrder P]
    (huniq : HasUniqueTwoPathIntermediate P) {k : ℕ}
    (hcol : (uniqLineGraph P).Colorable k) :
    (SimpleGraph.hasse P).Colorable (2 ^ k) := by
  classical
  rcases hcol with ⟨c⟩
  let f : P → (Fin k → Bool) := fun v i ↦
    decide (∃ (u : P) (h : u ⋖ v), c ⟨(u, v), h⟩ = i)
  have hcov_ne : ∀ {u v : P}, u ⋖ v → f u ≠ f v := by
    intro u v huv heq
    let i := c ⟨(u, v), huv⟩
    have hv : f v i = true := by
      simp only [f, decide_eq_true_eq]
      exact ⟨u, huv, rfl⟩
    have hu : f u i = true := by rw [heq]; exact hv
    simp only [f, decide_eq_true_eq] at hu
    rcases hu with ⟨w, hwu, hcwu⟩
    have hadj : (uniqLineGraph P).Adj ⟨(w, u), hwu⟩ ⟨(u, v), huv⟩ :=
      Or.inl ⟨rfl, fun z h1 h2 ↦ huniq hwu huv z h1 h2⟩
    exact c.valid hadj hcwu
  have hvalid : ∀ {u v : P}, (SimpleGraph.hasse P).Adj u v → f u ≠ f v := by
    intro u v hadj
    rcases hadj with huv | hvu
    · exact hcov_ne huv
    · exact (hcov_ne hvu).symm
  let eFin : (Fin k → Bool) ≃ Fin (2 ^ k) :=
    Fintype.equivFinOfCardEq (by simp)
  exact ⟨SimpleGraph.Coloring.mk (fun v ↦ eFin (f v))
    (fun hadj heq ↦ hvalid hadj (eFin.injective heq))⟩

end CharTwoObstruction

/-! ### 2. Explicit Recursive Zykov Poset Tower `ZykovPoset n` -/

section ZykovTower

/-- Mutual-free pair of carrier types for layer `n` of the recursive Zykov poset tower. -/
structure ZykovTypePair : Type 1 where
  prev : Type
  tuple : Type

/-- Recursive carrier construction:
- Layer `0`: `prev = Empty`, `tuple = Unit` (`ZykovPoset 0` is a singleton, height `1`).
- Layer `n + 1`: `prev = prev_n ⊕ (prev_n ⊕ tuple_n)`, `tuple = tuple_n × (prev_n ⊕ tuple_n)`. -/
def zykovLayer : ℕ → ZykovTypePair
  | 0 => ⟨Empty, Unit⟩
  | n + 1 =>
      let L := zykovLayer n
      let Z := L.prev ⊕ L.tuple
      ⟨L.prev ⊕ Z, L.tuple × Z⟩

/-- Induced order on `P ⊕ T` from an order `pLe` on `P` and cross relation `mLe : P → T → Prop`. -/
def zykovPosetLeFun {P T : Type} (pLe : P → P → Prop) (mLe : P → T → Prop) :
    (P ⊕ T) → (P ⊕ T) → Prop
  | Sum.inl x, Sum.inl y => pLe x y
  | Sum.inl x, Sum.inr t => mLe x t
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr t₁, Sum.inr t₂ => t₁ = t₂

/-- Recursive pair `(prevLe, memLe)` on `(zykovLayer n).prev` and `(zykovLayer n).tuple`. -/
def zykovRel : ∀ n : ℕ,
    ((zykovLayer n).prev → (zykovLayer n).prev → Prop) ×
    ((zykovLayer n).prev → (zykovLayer n).tuple → Prop)
  | 0 => (fun x _ ↦ Empty.elim x, fun _ _ ↦ False)
  | n + 1 =>
      let pLe := (zykovRel n).1
      let mLe := (zykovRel n).2
      let zLe := zykovPosetLeFun pLe mLe
      (fun a b ↦ match a, b with
        | Sum.inl x, Sum.inl y => pLe x y
        | Sum.inr u, Sum.inr v => zLe u v
        | _, _ => False,
       fun a t ↦ match a with
        | Sum.inl x => mLe x t.1
        | Sum.inr y => zLe y t.2)

abbrev zykovPrevLe (n : ℕ) := (zykovRel n).1
abbrev zykovMemLe (n : ℕ) := (zykovRel n).2
abbrev zykovPosetLe (n : ℕ) := zykovPosetLeFun (zykovPrevLe n) (zykovMemLe n)

/-- Strict membership relation characterizing the covering edges `inl x ⋖ inr t`. -/
def zykovMemEq : ∀ n : ℕ, (zykovLayer n).prev → (zykovLayer n).tuple → Prop
  | 0, _, _ => False
  | n + 1, Sum.inl x, (t, _) => zykovMemEq n x t
  | _ + 1, Sum.inr y, (_, w) => y = w

private def zykovPrevLt (n : ℕ) (x y : (zykovLayer n).prev) : Prop :=
  zykovPrevLe n x y ∧ x ≠ y

private def zykovPosetLt (n : ℕ) (x y : (zykovLayer n).prev ⊕ (zykovLayer n).tuple) : Prop :=
  zykovPosetLe n x y ∧ x ≠ y

private def zykovPrevCov (n : ℕ) (x y : (zykovLayer n).prev) : Prop :=
  zykovPrevLt n x y ∧ ∀ z, zykovPrevLt n x z → ¬ zykovPrevLt n z y

private def zykovPosetCov (n : ℕ) (x y : (zykovLayer n).prev ⊕ (zykovLayer n).tuple) : Prop :=
  zykovPosetLt n x y ∧ ∀ z, zykovPosetLt n x z → ¬ zykovPosetLt n z y

private theorem zykovPrevLe_refl (n : ℕ) :
    (∀ x : (zykovLayer n).prev, zykovPrevLe n x x) ∧
    (∀ u : (zykovLayer n).prev ⊕ (zykovLayer n).tuple, zykovPosetLe n u u) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ Empty.elim x, fun u ↦ ?_⟩
    cases u with
    | inl x => exact Empty.elim x
    | inr _ => rfl
  | succ n ih =>
    have hprev : ∀ x : (zykovLayer (n + 1)).prev, zykovPrevLe (n + 1) x x := by
      intro x
      cases x with
      | inl a => exact ih.1 a
      | inr u => exact ih.2 u
    refine ⟨hprev, fun u ↦ ?_⟩
    cases u with
    | inl a => exact hprev a
    | inr _ => rfl

private theorem zykovPrevLe_antisymm (n : ℕ) :
    (∀ {x y : (zykovLayer n).prev}, zykovPrevLe n x y → zykovPrevLe n y x → x = y) ∧
    (∀ {u v : (zykovLayer n).prev ⊕ (zykovLayer n).tuple},
      zykovPosetLe n u v → zykovPosetLe n v u → u = v) := by
  induction n with
  | zero =>
    refine ⟨fun {x} _ _ ↦ Empty.elim x, fun {u v} h1 h2 ↦ ?_⟩
    cases u with
    | inl x => exact Empty.elim x
    | inr t₁ =>
      cases v with
      | inl x => exact Empty.elim x
      | inr t₂ => exact congrArg Sum.inr h1
  | succ n ih =>
    have hprev : ∀ {x y : (zykovLayer (n + 1)).prev},
        zykovPrevLe (n + 1) x y → zykovPrevLe (n + 1) y x → x = y := by
      intro x y h1 h2
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg Sum.inl (ih.1 h1 h2)
        | inr _ => exact False.elim h1
      | inr u =>
        cases y with
        | inl _ => exact False.elim h1
        | inr v => exact congrArg Sum.inr (ih.2 h1 h2)
    refine ⟨hprev, fun {u v} h1 h2 ↦ ?_⟩
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (hprev h1 h2)
      | inr _ => exact False.elim h2
    | inr t₁ =>
      cases v with
      | inl _ => exact False.elim h1
      | inr t₂ => exact congrArg Sum.inr h1

private theorem zykov_trans_bundle (n : ℕ) :
    (∀ {x y z : (zykovLayer n).prev},
      zykovPrevLe n x y → zykovPrevLe n y z → zykovPrevLe n x z) ∧
    (∀ {x y : (zykovLayer n).prev} {t : (zykovLayer n).tuple},
      zykovPrevLe n x y → zykovMemLe n y t → zykovMemLe n x t) ∧
    (∀ {u v w : (zykovLayer n).prev ⊕ (zykovLayer n).tuple},
      zykovPosetLe n u v → zykovPosetLe n v w → zykovPosetLe n u w) := by
  induction n with
  | zero =>
    refine ⟨fun {x} _ _ ↦ Empty.elim x, fun {x} _ _ ↦ Empty.elim x, fun {u v w} h1 h2 ↦ ?_⟩
    cases u with
    | inl x => exact Empty.elim x
    | inr t₁ =>
      cases v with
      | inl x => exact Empty.elim x
      | inr t₂ =>
        cases w with
        | inl x => exact Empty.elim x
        | inr t₃ => exact h1.trans h2
  | succ n ih =>
    rcases ih with ⟨hp, hm, hz⟩
    have hp' : ∀ {x y z : (zykovLayer (n + 1)).prev},
        zykovPrevLe (n + 1) x y → zykovPrevLe (n + 1) y z → zykovPrevLe (n + 1) x z := by
      intro x y z h1 h2
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          cases z with
          | inl c => exact hp h1 h2
          | inr _ => exact False.elim h2
        | inr _ => exact False.elim h1
      | inr u =>
        cases y with
        | inl _ => exact False.elim h1
        | inr v =>
          cases z with
          | inl _ => exact False.elim h2
          | inr w => exact hz h1 h2
    have hm' : ∀ {x y : (zykovLayer (n + 1)).prev} {t : (zykovLayer (n + 1)).tuple},
        zykovPrevLe (n + 1) x y → zykovMemLe (n + 1) y t → zykovMemLe (n + 1) x t := by
      intro x y t h1 h2
      rcases t with ⟨t₀, w⟩
      cases x with
      | inl a =>
        cases y with
        | inl b => exact hm h1 h2
        | inr _ => exact False.elim h1
      | inr u =>
        cases y with
        | inl _ => exact False.elim h1
        | inr v => exact hz h1 h2
    have hz' : ∀ {u v w : (zykovLayer (n + 1)).prev ⊕ (zykovLayer (n + 1)).tuple},
        zykovPosetLe (n + 1) u v → zykovPosetLe (n + 1) v w → zykovPosetLe (n + 1) u w := by
      intro u v w h1 h2
      cases u with
      | inl a =>
        cases v with
        | inl b =>
          cases w with
          | inl c => exact hp' h1 h2
          | inr t => exact hm' h1 h2
        | inr t₁ =>
          cases w with
          | inl _ => exact False.elim h2
          | inr t₂ => exact h2 ▸ h1
      | inr t₁ =>
        cases v with
        | inl _ => exact False.elim h1
        | inr t₂ =>
          cases w with
          | inl _ => exact False.elim h2
          | inr t₃ => exact h1.trans h2
    exact ⟨hp', hm', hz'⟩

private theorem zykovMemEq_imp_memLe (n : ℕ) :
    ∀ {x : (zykovLayer n).prev} {t : (zykovLayer n).tuple},
      zykovMemEq n x t → zykovMemLe n x t := by
  induction n with
  | zero => intro x _ h; exact False.elim h
  | succ n ih =>
    intro x t h
    rcases t with ⟨t₀, w⟩
    cases x with
    | inl a => exact ih h
    | inr u =>
      change zykovPosetLe n u w
      subst h
      exact (zykovPrevLe_refl n).2 u

private theorem zykovMemLe_exists_memEq (n : ℕ) :
    ∀ {x : (zykovLayer n).prev} {t : (zykovLayer n).tuple},
      zykovMemLe n x t → ∃ y : (zykovLayer n).prev, zykovPrevLe n x y ∧ zykovMemEq n y t := by
  induction n with
  | zero => intro x _ h; exact False.elim h
  | succ n ih =>
    intro x t h
    rcases t with ⟨t₀, w⟩
    cases x with
    | inl a =>
      rcases ih h with ⟨b, hab, hbt⟩
      exact ⟨Sum.inl b, hab, hbt⟩
    | inr u =>
      exact ⟨Sum.inr w, h, rfl⟩

private theorem zykovMemEq_maximal (n : ℕ) :
    ∀ {x y : (zykovLayer n).prev} {t : (zykovLayer n).tuple},
      zykovMemEq n x t → zykovPrevLe n x y → zykovMemLe n y t → y = x := by
  induction n with
  | zero => intro x _ _ h; exact False.elim h
  | succ n ih =>
    intro x y t hx hxy hyt
    rcases t with ⟨t₀, w⟩
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (ih hx hxy hyt)
      | inr _ => exact False.elim hxy
    | inr u =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr v =>
        change u = w at hx
        subst hx
        exact congrArg Sum.inr ((zykovPrevLe_antisymm n).2 hyt hxy)

private theorem zykovPosetCov_inl_inl_iff (n : ℕ) {x y : (zykovLayer n).prev} :
    zykovPosetCov n (Sum.inl x) (Sum.inl y) ↔ zykovPrevCov n x y := by
  constructor
  · rintro ⟨⟨hle, hne⟩, hcov⟩
    refine ⟨⟨hle, fun h ↦ hne (congrArg Sum.inl h)⟩, fun z hxz hzy ↦ ?_⟩
    exact hcov (Sum.inl z) ⟨hxz.1, fun h ↦ hxz.2 (Sum.inl.inj h)⟩
      ⟨hzy.1, fun h ↦ hzy.2 (Sum.inl.inj h)⟩
  · rintro ⟨⟨hle, hne⟩, hcov⟩
    refine ⟨⟨hle, fun h ↦ hne (Sum.inl.inj h)⟩, fun z hxz hzy ↦ ?_⟩
    cases z with
    | inl w =>
      exact hcov w ⟨hxz.1, fun h ↦ hxz.2 (congrArg Sum.inl h)⟩
        ⟨hzy.1, fun h ↦ hzy.2 (congrArg Sum.inl h)⟩
    | inr _ => exact False.elim hzy.1

private theorem zykovPosetCov_inl_inr_iff (n : ℕ) {x : (zykovLayer n).prev}
    {t : (zykovLayer n).tuple} :
    zykovPosetCov n (Sum.inl x) (Sum.inr t) ↔ zykovMemEq n x t := by
  constructor
  · rintro ⟨⟨hle, _⟩, hcov⟩
    rcases zykovMemLe_exists_memEq n hle with ⟨y, hxy, hyt⟩
    by_cases h : x = y
    · exact h ▸ hyt
    · exfalso
      exact hcov (Sum.inl y) ⟨hxy, fun heq ↦ h (Sum.inl.inj heq)⟩
        ⟨zykovMemEq_imp_memLe n hyt, Sum.inl_ne_inr⟩
  · intro hx
    refine ⟨⟨zykovMemEq_imp_memLe n hx, Sum.inl_ne_inr⟩, fun z hxz hzt ↦ ?_⟩
    cases z with
    | inl y =>
      have hyx : y = x := zykovMemEq_maximal n hx hxz.1 hzt.1
      exact hxz.2 (congrArg Sum.inl hyx.symm)
    | inr t' =>
      exact hzt.2 (congrArg Sum.inr hzt.1)

private theorem zykovPosetCov_not_inr (n : ℕ) (t : (zykovLayer n).tuple)
    (z : (zykovLayer n).prev ⊕ (zykovLayer n).tuple) :
    ¬ zykovPosetCov n (Sum.inr t) z := by
  rintro ⟨⟨hle, hne⟩, _⟩
  cases z with
  | inl _ => exact False.elim hle
  | inr t' => exact hne (congrArg Sum.inr hle)

private theorem zykovPrevCov_succ_inl {n : ℕ} {x y : (zykovLayer n).prev}
    (h : zykovPrevCov n x y) :
    zykovPrevCov (n + 1) (Sum.inl x) (Sum.inl y) := by
  refine ⟨⟨h.1.1, fun heq ↦ h.1.2 (Sum.inl.inj heq)⟩, fun z hxz hzy ↦ ?_⟩
  cases z with
  | inl w =>
    exact h.2 w ⟨hxz.1, fun heq ↦ hxz.2 (congrArg Sum.inl heq)⟩
      ⟨hzy.1, fun heq ↦ hzy.2 (congrArg Sum.inl heq)⟩
  | inr _ => exact False.elim hxz.1

private theorem zykovPrevCov_succ_inr {n : ℕ}
    {u v : (zykovLayer n).prev ⊕ (zykovLayer n).tuple}
    (h : zykovPosetCov n u v) :
    zykovPrevCov (n + 1) (Sum.inr u) (Sum.inr v) := by
  refine ⟨⟨h.1.1, fun heq ↦ h.1.2 (Sum.inr.inj heq)⟩, fun z hxz hzy ↦ ?_⟩
  cases z with
  | inl _ => exact False.elim hxz.1
  | inr w =>
    exact h.2 w ⟨hxz.1, fun heq ↦ hxz.2 (congrArg Sum.inr heq)⟩
      ⟨hzy.1, fun heq ↦ hzy.2 (congrArg Sum.inr heq)⟩

private theorem zykovPrev_unique_between_memEq (n : ℕ) :
    ∀ {a b z : (zykovLayer n).prev} {t : (zykovLayer n).tuple},
      zykovPrevCov n a b → zykovMemEq n b t → zykovPrevLt n a z → zykovMemLe n z t → z = b := by
  induction n with
  | zero => intro a _ _ _ _ _ _; exact Empty.elim a
  | succ n ih =>
    intro a b z t hab hbt haz hzt
    rcases t with ⟨t₀, w⟩
    cases a with
    | inl a₀ =>
      cases b with
      | inl b₀ =>
        cases z with
        | inl z₀ =>
          have hab₀ : zykovPrevCov n a₀ b₀ := by
            refine ⟨⟨hab.1.1, fun h ↦ hab.1.2 (congrArg Sum.inl h)⟩, fun u hau hub ↦ ?_⟩
            exact hab.2 (Sum.inl u) ⟨hau.1, fun h ↦ hau.2 (Sum.inl.inj h)⟩
              ⟨hub.1, fun h ↦ hub.2 (Sum.inl.inj h)⟩
          have haz₀ : zykovPrevLt n a₀ z₀ := ⟨haz.1, fun h ↦ haz.2 (congrArg Sum.inl h)⟩
          exact congrArg Sum.inl (ih hab₀ hbt haz₀ hzt)
        | inr _ => exact False.elim haz.1
      | inr _ => exact False.elim hab.1.1
    | inr a₀ =>
      cases b with
      | inl _ => exact False.elim hab.1.1
      | inr b₀ =>
        cases z with
        | inl _ => exact False.elim haz.1
        | inr z₀ =>
          change b₀ = w at hbt
          subst hbt
          change zykovPosetLe n z₀ b₀ at hzt
          by_cases hzb : z₀ = b₀
          · exact congrArg Sum.inr hzb
          · exfalso
            exact hab.2 (Sum.inr z₀) haz ⟨hzt, fun h ↦ hzb (Sum.inr.inj h)⟩

private theorem zykov_unique_two_path_bundle (n : ℕ) :
    (∀ {a b c z : (zykovLayer n).prev},
      zykovPrevCov n a b → zykovPrevCov n b c →
      zykovPrevLt n a z → zykovPrevLt n z c → z = b) ∧
    (∀ {a b c z : (zykovLayer n).prev ⊕ (zykovLayer n).tuple},
      zykovPosetCov n a b → zykovPosetCov n b c →
      zykovPosetLt n a z → zykovPosetLt n z c → z = b) := by
  induction n with
  | zero =>
    refine ⟨fun {a} _ _ _ _ ↦ Empty.elim a, fun {a b c z} hab hbc _ _ ↦ ?_⟩
    cases a with
    | inl x => exact Empty.elim x
    | inr t => exact False.elim (zykovPosetCov_not_inr 0 t b hab)
  | succ n ih =>
    have hprev : ∀ {a b c z : (zykovLayer (n + 1)).prev},
        zykovPrevCov (n + 1) a b → zykovPrevCov (n + 1) b c →
        zykovPrevLt (n + 1) a z → zykovPrevLt (n + 1) z c → z = b := by
      intro a b c z hab hbc haz hzc
      cases a with
      | inl a₀ =>
        cases b with
        | inl b₀ =>
          cases c with
          | inl c₀ =>
            cases z with
            | inl z₀ =>
              have hab₀ : zykovPrevCov n a₀ b₀ :=
                ⟨⟨hab.1.1, fun h ↦ hab.1.2 (congrArg Sum.inl h)⟩, fun u hau hub ↦
                  hab.2 (Sum.inl u) ⟨hau.1, fun h ↦ hau.2 (Sum.inl.inj h)⟩
                    ⟨hub.1, fun h ↦ hub.2 (Sum.inl.inj h)⟩⟩
              have hbc₀ : zykovPrevCov n b₀ c₀ :=
                ⟨⟨hbc.1.1, fun h ↦ hbc.1.2 (congrArg Sum.inl h)⟩, fun u hbu huc ↦
                  hbc.2 (Sum.inl u) ⟨hbu.1, fun h ↦ hbu.2 (Sum.inl.inj h)⟩
                    ⟨huc.1, fun h ↦ huc.2 (Sum.inl.inj h)⟩⟩
              exact congrArg Sum.inl
                (ih.1 hab₀ hbc₀ ⟨haz.1, fun h ↦ haz.2 (congrArg Sum.inl h)⟩
                  ⟨hzc.1, fun h ↦ hzc.2 (congrArg Sum.inl h)⟩)
            | inr _ => exact False.elim haz.1
          | inr _ => exact False.elim hbc.1.1
        | inr _ => exact False.elim hab.1.1
      | inr a₀ =>
        cases b with
        | inl _ => exact False.elim hab.1.1
        | inr b₀ =>
          cases c with
          | inl _ => exact False.elim hbc.1.1
          | inr c₀ =>
            cases z with
            | inl _ => exact False.elim haz.1
            | inr z₀ =>
              have hab₀ : zykovPosetCov n a₀ b₀ :=
                ⟨⟨hab.1.1, fun h ↦ hab.1.2 (congrArg Sum.inr h)⟩, fun u hau hub ↦
                  hab.2 (Sum.inr u) ⟨hau.1, fun h ↦ hau.2 (Sum.inr.inj h)⟩
                    ⟨hub.1, fun h ↦ hub.2 (Sum.inr.inj h)⟩⟩
              have hbc₀ : zykovPosetCov n b₀ c₀ :=
                ⟨⟨hbc.1.1, fun h ↦ hbc.1.2 (congrArg Sum.inr h)⟩, fun u hbu huc ↦
                  hbc.2 (Sum.inr u) ⟨hbu.1, fun h ↦ hbu.2 (Sum.inr.inj h)⟩
                    ⟨huc.1, fun h ↦ huc.2 (Sum.inr.inj h)⟩⟩
              exact congrArg Sum.inr
                (ih.2 hab₀ hbc₀ ⟨haz.1, fun h ↦ haz.2 (congrArg Sum.inr h)⟩
                  ⟨hzc.1, fun h ↦ hzc.2 (congrArg Sum.inr h)⟩)
    refine ⟨hprev, fun {a b c z} hab hbc haz hzc ↦ ?_⟩
    cases a with
    | inr t => exact False.elim (zykovPosetCov_not_inr (n + 1) t b hab)
    | inl a₀ =>
      cases b with
      | inr t => exact False.elim (zykovPosetCov_not_inr (n + 1) t c hbc)
      | inl b₀ =>
        have hab₀ : zykovPrevCov (n + 1) a₀ b₀ := (zykovPosetCov_inl_inl_iff (n + 1)).mp hab
        cases c with
        | inl c₀ =>
          have hbc₀ : zykovPrevCov (n + 1) b₀ c₀ := (zykovPosetCov_inl_inl_iff (n + 1)).mp hbc
          cases z with
          | inl z₀ =>
            exact congrArg Sum.inl
              (hprev hab₀ hbc₀ ⟨haz.1, fun h ↦ haz.2 (congrArg Sum.inl h)⟩
                ⟨hzc.1, fun h ↦ hzc.2 (congrArg Sum.inl h)⟩)
          | inr _ => exact False.elim hzc.1
        | inr t =>
          have hbt : zykovMemEq (n + 1) b₀ t := (zykovPosetCov_inl_inr_iff (n + 1)).mp hbc
          cases z with
          | inl z₀ =>
            exact congrArg Sum.inl
              (zykovPrev_unique_between_memEq (n + 1) hab₀ hbt
                ⟨haz.1, fun h ↦ haz.2 (congrArg Sum.inl h)⟩ hzc.1)
          | inr t' => exact False.elim (hzc.2 (congrArg Sum.inr hzc.1))

private theorem zykovPrev_exists_rainbow (n : ℕ) :
    ∀ {α : Type} (c : (zykovLayer n).prev → α),
      (∀ {x y}, zykovPrevCov n x y → c x ≠ c y) →
      ∃ (t : (zykovLayer n).tuple) (f : Fin n → (zykovLayer n).prev),
        (∀ i, zykovMemEq n (f i) t) ∧ Function.Injective (c ∘ f) := by
  induction n with
  | zero =>
    intro α c _
    exact ⟨(), Fin.elim0, fun i ↦ i.elim0, fun i _ _ ↦ i.elim0⟩
  | succ n ih =>
    intro α c hc
    let cL : (zykovLayer n).prev → α := fun x ↦ c (Sum.inl x)
    have hcL : ∀ {x y}, zykovPrevCov n x y → cL x ≠ cL y :=
      fun h ↦ hc (zykovPrevCov_succ_inl h)
    rcases ih cL hcL with ⟨t, f, hft, hfinj⟩
    have hex_w : ∃ w : (zykovLayer n).prev ⊕ (zykovLayer n).tuple,
        ∀ i : Fin n, c (Sum.inr w) ≠ c (Sum.inl (f i)) := by
      by_contra hno
      push Not at hno
      let g : (zykovLayer n).prev ⊕ (zykovLayer n).tuple → Fin n :=
        fun w ↦ Classical.choose (hno w)
      have hg_spec : ∀ w, c (Sum.inr w) = c (Sum.inl (f (g w))) :=
        fun w ↦ Classical.choose_spec (hno w)
      have hg_cov : ∀ {u v}, zykovPosetCov n u v → g u ≠ g v := by
        intro u v huv heq
        have hcu : c (Sum.inr u) ≠ c (Sum.inr v) := hc (zykovPrevCov_succ_inr huv)
        rw [hg_spec u, hg_spec v, heq] at hcu
        exact hcu rfl
      have hg_prev : ∀ {x y}, zykovPrevCov n x y → g (Sum.inl x) ≠ g (Sum.inl y) :=
        fun hxy ↦ hg_cov ((zykovPosetCov_inl_inl_iff n).mpr hxy)
      rcases ih (fun x ↦ g (Sum.inl x)) hg_prev with ⟨t₀, f₀, hf₀t, hf₀inj⟩
      have hsurj : Function.Surjective ((fun x ↦ g (Sum.inl x)) ∘ f₀) :=
        Finite.surjective_of_injective hf₀inj
      rcases hsurj (g (Sum.inr t₀)) with ⟨i, hi⟩
      have hcov_i : zykovPosetCov n (Sum.inl (f₀ i)) (Sum.inr t₀) :=
        (zykovPosetCov_inl_inr_iff n).mpr (hf₀t i)
      exact hg_cov hcov_i hi
    rcases hex_w with ⟨w, hw⟩
    let f' : Fin (n + 1) → (zykovLayer (n + 1)).prev := fun i ↦
      if h : i.val < n then
        (Sum.inl (f ⟨i.val, h⟩) : (zykovLayer (n + 1)).prev)
      else
        (Sum.inr w : (zykovLayer (n + 1)).prev)
    have hf'_lt : ∀ (i : Fin (n + 1)) (h : i.val < n),
        f' i = (Sum.inl (f ⟨i.val, h⟩) : (zykovLayer (n + 1)).prev) := fun i h ↦ by
      simp [f', h]; rfl
    have hf'_ge : ∀ (i : Fin (n + 1)) (h : ¬ i.val < n),
        f' i = (Sum.inr w : (zykovLayer (n + 1)).prev) := fun i h ↦ by
      simp [f', h]; rfl
    refine ⟨(t, w), f', ?_, ?_⟩
    · intro i
      by_cases h : i.val < n
      · rw [hf'_lt i h]
        exact hft ⟨i.val, h⟩
      · rw [hf'_ge i h]
        rfl
    · intro i j hij
      dsimp only [Function.comp_apply] at hij
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · rw [hf'_lt i hi, hf'_lt j hj] at hij
        have h' : (⟨i.val, hi⟩ : Fin n) = ⟨j.val, hj⟩ := hfinj hij
        exact Fin.ext (congrArg (Fin.val (n := n)) h')
      · rw [hf'_lt i hi, hf'_ge j hj] at hij
        exact False.elim (hw ⟨i.val, hi⟩ hij.symm)
      · rw [hf'_ge i hi, hf'_lt j hj] at hij
        exact False.elim (hw ⟨j.val, hj⟩ hij)
      · exact Fin.ext (by omega)

/-- Recursive strict rank pair `(prevRank : prev → Fin n, posetRank : prev ⊕ tuple → Fin (n + 1))`. -/
def zykovRankPair : ∀ n : ℕ,
    ((zykovLayer n).prev → Fin n) ×
    ((zykovLayer n).prev ⊕ (zykovLayer n).tuple → Fin (n + 1))
  | 0 => (fun x ↦ Empty.elim x, fun _ ↦ ⟨0, Nat.zero_lt_one⟩)
  | n + 1 =>
      let rP := (zykovRankPair n).1
      let rZ := (zykovRankPair n).2
      let rP' : (zykovLayer (n + 1)).prev → Fin (n + 1) := fun a ↦
        match a with
        | Sum.inl x => (rP x).castSucc
        | Sum.inr u => rZ u
      (rP', fun u ↦ match u with
        | Sum.inl x => (rP' x).castSucc
        | Sum.inr _ => Fin.last (n + 1))

private theorem zykovRankPair_strictMono (n : ℕ) :
    (∀ {x y : (zykovLayer n).prev},
      zykovPrevLt n x y → (zykovRankPair n).1 x < (zykovRankPair n).1 y) ∧
    (∀ {u v : (zykovLayer n).prev ⊕ (zykovLayer n).tuple},
      zykovPosetLt n u v → (zykovRankPair n).2 u < (zykovRankPair n).2 v) := by
  induction n with
  | zero =>
    refine ⟨fun {x} _ ↦ Empty.elim x, fun {u v} h ↦ ?_⟩
    cases u with
    | inl x => exact Empty.elim x
    | inr t₁ =>
      cases v with
      | inl x => exact Empty.elim x
      | inr t₂ => exact False.elim (h.2 (congrArg Sum.inr h.1))
  | succ n ih =>
    have hprev : ∀ {x y : (zykovLayer (n + 1)).prev},
        zykovPrevLt (n + 1) x y → (zykovRankPair (n + 1)).1 x < (zykovRankPair (n + 1)).1 y := by
      intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          exact Fin.castSucc_lt_castSucc_iff.mpr
            (ih.1 ⟨h.1, fun heq ↦ h.2 (congrArg Sum.inl heq)⟩)
        | inr _ => exact False.elim h.1
      | inr u =>
        cases y with
        | inl _ => exact False.elim h.1
        | inr v =>
          exact ih.2 ⟨h.1, fun heq ↦ h.2 (congrArg Sum.inr heq)⟩
    refine ⟨hprev, fun {u v} h ↦ ?_⟩
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        exact Fin.castSucc_lt_castSucc_iff.mpr
          (hprev ⟨h.1, fun heq ↦ h.2 (congrArg Sum.inl heq)⟩)
      | inr _ =>
        exact Fin.castSucc_lt_last _
    | inr t₁ =>
      cases v with
      | inl _ => exact False.elim h.1
      | inr t₂ => exact False.elim (h.2 (congrArg Sum.inr h.1))

private def zykovFintypePair : ∀ n : ℕ,
    Fintype (zykovLayer n).prev × Fintype (zykovLayer n).tuple
  | 0 => (inferInstanceAs (Fintype Empty), inferInstanceAs (Fintype Unit))
  | n + 1 =>
      letI := (zykovFintypePair n).1
      letI := (zykovFintypePair n).2
      (inferInstanceAs (Fintype ((zykovLayer n).prev ⊕ ((zykovLayer n).prev ⊕ (zykovLayer n).tuple))),
       inferInstanceAs (Fintype ((zykovLayer n).tuple × ((zykovLayer n).prev ⊕ (zykovLayer n).tuple))))

private def zykovDecEqPair : ∀ n : ℕ,
    DecidableEq (zykovLayer n).prev × DecidableEq (zykovLayer n).tuple
  | 0 => (inferInstanceAs (DecidableEq Empty), inferInstanceAs (DecidableEq Unit))
  | n + 1 =>
      letI := (zykovDecEqPair n).1
      letI := (zykovDecEqPair n).2
      (inferInstanceAs (DecidableEq ((zykovLayer n).prev ⊕ ((zykovLayer n).prev ⊕ (zykovLayer n).tuple))),
       inferInstanceAs (DecidableEq ((zykovLayer n).tuple × ((zykovLayer n).prev ⊕ (zykovLayer n).tuple))))

/-- The explicit recursive Zykov poset `ZykovPoset n` of height `n + 1` and Hasse chromatic
number `n + 1`, with global unique length-2 covering-path intermediates. -/
structure ZykovPoset (n : ℕ) where
  val : (zykovLayer n).prev ⊕ (zykovLayer n).tuple

namespace ZykovPoset

instance instFintype (n : ℕ) : Fintype (ZykovPoset n) :=
  letI := (zykovFintypePair n).1
  letI := (zykovFintypePair n).2
  Fintype.ofEquiv ((zykovLayer n).prev ⊕ (zykovLayer n).tuple)
    { toFun := ZykovPoset.mk
      invFun := ZykovPoset.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instDecidableEq (n : ℕ) : DecidableEq (ZykovPoset n) :=
  letI := (zykovDecEqPair n).1
  letI := (zykovDecEqPair n).2
  fun a b ↦ decidable_of_iff (a.val = b.val) (by cases a; cases b; simp)

instance instPartialOrder (n : ℕ) : PartialOrder (ZykovPoset n) where
  le a b := zykovPosetLe n a.val b.val
  le_refl a := (zykovPrevLe_refl n).2 a.val
  le_trans _ _ _ h1 h2 := (zykov_trans_bundle n).2.2 h1 h2
  le_antisymm a b h1 h2 := by
    cases a; cases b
    exact congrArg ZykovPoset.mk ((zykovPrevLe_antisymm n).2 h1 h2)

noncomputable instance instDecidableLE (n : ℕ) :
    DecidableRel (· ≤ · : ZykovPoset n → ZykovPoset n → Prop) :=
  Classical.decRel _

private theorem lt_iff {n : ℕ} {a b : ZykovPoset n} :
    a < b ↔ zykovPosetLt n a.val b.val := by
  constructor
  · intro h
    refine ⟨h.le, fun heq ↦ h.ne ?_⟩
    cases a; cases b; exact congrArg ZykovPoset.mk heq
  · rintro ⟨hle, hne⟩
    exact lt_of_le_of_ne hle (fun heq ↦ hne (congrArg ZykovPoset.val heq))

private theorem covBy_iff {n : ℕ} {a b : ZykovPoset n} :
    a ⋖ b ↔ zykovPosetCov n a.val b.val := by
  constructor
  · intro h
    refine ⟨lt_iff.mp h.1, fun z haz hzb ↦ ?_⟩
    exact h.2 (lt_iff.mpr haz) (lt_iff.mpr hzb)
  · rintro ⟨hlt, hcov⟩
    refine ⟨lt_iff.mpr hlt, fun z haz hzb ↦ ?_⟩
    exact hcov z.val (lt_iff.mp haz) (lt_iff.mp hzb)

/-- Explicit strict rank function `ZykovPoset n → Fin (n + 1)` certifying height `≤ n + 1`. -/
def strictRank (n : ℕ) (x : ZykovPoset n) : Fin (n + 1) :=
  (zykovRankPair n).2 x.val

theorem strictRank_strictMono (n : ℕ) :
    ∀ {x y : ZykovPoset n}, x < y → strictRank n x < strictRank n y :=
  fun h ↦ (zykovRankPair_strictMono n).2 (lt_iff.mp h)

/-- `ZykovPoset n` has global unique length-2 covering-path intermediates. -/
theorem hasUniqueTwoPathIntermediate (n : ℕ) :
    HasUniqueTwoPathIntermediate (ZykovPoset n) := by
  intro a b c hab hbc z haz hzc
  have hval : z.val = b.val :=
    (zykov_unique_two_path_bundle n).2 (covBy_iff.mp hab) (covBy_iff.mp hbc)
      (lt_iff.mp haz) (lt_iff.mp hzc)
  cases z; cases b; exact congrArg ZykovPoset.mk hval

/-- `H(ZykovPoset n)` is `(n + 1)`-colorable (via `strictRank`). -/
theorem hasse_colorable (n : ℕ) :
    (SimpleGraph.hasse (ZykovPoset n)).Colorable (n + 1) := by
  refine ⟨SimpleGraph.Coloring.mk (strictRank n) fun {x y} hadj ↦ ?_⟩
  rcases hadj with hxy | hyx
  · exact ne_of_lt (strictRank_strictMono n hxy.1)
  · exact ne_of_gt (strictRank_strictMono n hyx.1)

/-- `H(ZykovPoset n)` is NOT `n`-colorable. -/
theorem hasse_not_colorable (n : ℕ) :
    ¬ (SimpleGraph.hasse (ZykovPoset n)).Colorable n := by
  rintro ⟨c⟩
  let cP : (zykovLayer n).prev → Fin n := fun x ↦ c ⟨Sum.inl x⟩
  have hcP : ∀ {x y}, zykovPrevCov n x y → cP x ≠ cP y := by
    intro x y hxy
    have hcov : (⟨Sum.inl x⟩ : ZykovPoset n) ⋖ ⟨Sum.inl y⟩ :=
      covBy_iff.mpr ((zykovPosetCov_inl_inl_iff n).mpr hxy)
    exact c.valid (Or.inl hcov)
  rcases zykovPrev_exists_rainbow n cP hcP with ⟨t, f, hft, hfinj⟩
  have hsurj : Function.Surjective (cP ∘ f) := Finite.surjective_of_injective hfinj
  rcases hsurj (c ⟨Sum.inr t⟩) with ⟨i, hi⟩
  have hcov : (⟨Sum.inl (f i)⟩ : ZykovPoset n) ⋖ ⟨Sum.inr t⟩ :=
    covBy_iff.mpr ((zykovPosetCov_inl_inr_iff n).mpr (hft i))
  exact c.valid (Or.inl hcov) hi

/-- **Theorem 2 (Exact Hasse Chromatic Number of `ZykovPoset n`)**:
`χ(H(ZykovPoset n)) = n + 1`. -/
theorem hasse_chromatic_exact (n : ℕ) :
    (SimpleGraph.hasse (ZykovPoset n)).Colorable (n + 1) ∧
    ¬ (SimpleGraph.hasse (ZykovPoset n)).Colorable n :=
  ⟨hasse_colorable n, hasse_not_colorable n⟩

/-- Whenever `1 ≤ n`, `ZykovPoset n` has at least one covering edge. -/
theorem exists_covBy {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : ZykovPoset n, x ⋖ y := by
  by_contra hno
  push Not at hno
  have hcol1 : (SimpleGraph.hasse (ZykovPoset n)).Colorable 1 := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) fun {x y} hadj ↦ ?_⟩
    rcases hadj with hxy | hyx
    · exact False.elim (hno x y hxy)
    · exact False.elim (hno y x hyx)
  exact hasse_not_colorable n (hcol1.mono hn)

end ZykovPoset

end ZykovTower

/-! ### 3. Exact Extremal Involution Width Height Functions in Both Characteristics -/

section ExtremalHeight

private theorem one_le_clog_two {h : ℕ} (hh : 2 ≤ h) : 1 ≤ Nat.clog 2 h := by
  by_contra h0
  have heq : Nat.clog 2 h = 0 := by omega
  have hle : h ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
  omega

private theorem pow_pred_clog_two_lt {h : ℕ} (hh : 2 ≤ h) :
    2 ^ (Nat.clog 2 h - 1) < h := by
  have h1 : 1 ≤ Nat.clog 2 h := one_le_clog_two hh
  by_contra hge
  push Not at hge
  have hle : Nat.clog 2 h ≤ Nat.clog 2 h - 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
  omega

private theorem le_pow_clog_two (h : ℕ) : h ≤ 2 ^ Nat.clog 2 h :=
  Nat.le_pow_clog (by decide : 1 < 2) h

/-- **Theorem 3a (Exact Extremal Involution Width Function for `char K ≠ 2`)**:
For every field `K` with `char K ≠ 2` and every height `h ≥ 2`:
- Every finite poset `P` of height `≤ h` and every `U ∈ I(P, K)` with `U(x,x)^2 = 1` is a product
  of `Nat.clog 2 h + 1` involutions.
- `ZykovPoset (h - 1)` (of height `h`) achieves this bound with zero error:
  `IsProdInvolutions (zeta K (ZykovPoset (h - 1))) (Nat.clog 2 h + 1)` and
  `¬ IsProdInvolutionsLe (zeta K (ZykovPoset (h - 1))) (Nat.clog 2 h)`. -/
theorem extremal_involution_width_of_height_char_ne_two
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {h : ℕ} (hh : 2 ≤ h) :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (r : P → Fin h), (∀ {x y : P}, x < y → r x < r y) →
        ∀ (U : IncidenceAlgebra K P), (∀ x, U x x ^ 2 = 1) →
        IsProdInvolutions U (Nat.clog 2 h + 1)) ∧
    (IsProdInvolutions (zeta K (ZykovPoset (h - 1))) (Nat.clog 2 h + 1) ∧
     ¬ IsProdInvolutionsLe (zeta K (ZykovPoset (h - 1))) (Nat.clog 2 h)) := by
  set m := Nat.clog 2 h
  have hle_pow : h ≤ 2 ^ m := le_pow_clog_two h
  have hlt_pow : 2 ^ (m - 1) < h := pow_pred_clog_two_lt hh
  have hupper : ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (r : P → Fin h), (∀ {x y : P}, x < y → r x < r y) →
      ∀ (U : IncidenceAlgebra K P), (∀ x, U x x ^ 2 = 1) →
      IsProdInvolutions U (m + 1) := by
    intro P _ _ _ _ r hr U hU
    let r' : P → Fin (2 ^ m) := fun x ↦ ⟨(r x).val, lt_of_lt_of_le (r x).isLt hle_pow⟩
    exact isProdInvolutions_of_fin_pow_two_rank m r' (fun hxy ↦ hr hxy) U hU
  refine ⟨hupper, ?_, ?_⟩
  · let rZ : ZykovPoset (h - 1) → Fin h :=
      fun x ↦ ⟨(ZykovPoset.strictRank (h - 1) x).val, by
        have := (ZykovPoset.strictRank (h - 1) x).isLt; omega⟩
    exact hupper (ZykovPoset (h - 1)) rZ (fun hxy ↦ ZykovPoset.strictRank_strictMono (h - 1) hxy)
      (zeta K (ZykovPoset (h - 1))) (fun x ↦ by simp)
  · rintro ⟨j, hjm, hjprod⟩
    have hedge : ∃ x y : ZykovPoset (h - 1), x ⋖ y := ZykovPoset.exists_covBy (by omega)
    have ⟨_, hcol⟩ := hasse_colorable_of_zeta_isProdInvolutions h2 hedge hjprod
    have hpow_le : 2 ^ (j - 1) ≤ h - 1 := by
      have h1 : 2 ^ (j - 1) ≤ 2 ^ (m - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right hjm 1)
      omega
    exact ZykovPoset.hasse_not_colorable (h - 1) (hcol.mono hpow_le)

/-- **Theorem 3b (Exact Extremal Involution Width Function for `char R = 2`)**:
For every nontrivial characteristic-2 ring `R` without zero divisors and every height `h ≥ 2`:
- Every finite poset `P` of height `≤ h` and every `U ∈ I(P, R)` with `U(x,x) = 1` is a product
  of `Nat.clog 2 h` involutions.
- `ZykovPoset (h - 1)` (of height `h`) achieves this bound with zero error:
  `IsProdInvolutions (zeta R (ZykovPoset (h - 1))) (Nat.clog 2 h)` and
  `¬ IsProdInvolutionsLe (zeta R (ZykovPoset (h - 1))) (Nat.clog 2 h - 1)`. -/
theorem extremal_involution_width_of_height_char_two
    {R : Type*} [Ring R] [NoZeroDivisors R] [Nontrivial R] (h2 : (2 : R) = 0)
    {h : ℕ} (hh : 2 ≤ h) :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (r : P → Fin h), (∀ {x y : P}, x < y → r x < r y) →
        ∀ (U : IncidenceAlgebra R P), (∀ x, U x x = 1) →
        IsProdInvolutions U (Nat.clog 2 h)) ∧
    (IsProdInvolutions (zeta R (ZykovPoset (h - 1))) (Nat.clog 2 h) ∧
     ¬ IsProdInvolutionsLe (zeta R (ZykovPoset (h - 1))) (Nat.clog 2 h - 1)) := by
  set m := Nat.clog 2 h
  have hm1 : 1 ≤ m := one_le_clog_two hh
  have hle_pow : h ≤ 2 ^ m := le_pow_clog_two h
  have hlt_pow : 2 ^ (m - 1) < h := pow_pred_clog_two_lt hh
  have hupper : ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (r : P → Fin h), (∀ {x y : P}, x < y → r x < r y) →
      ∀ (U : IncidenceAlgebra R P), (∀ x, U x x = 1) →
      IsProdInvolutions U m := by
    intro P _ _ _ _ r hr U hU
    let r' : P → Fin (2 ^ m) := fun x ↦ ⟨(r x).val, lt_of_lt_of_le (r x).isLt hle_pow⟩
    exact isProdInvolutions_of_fin_pow_two_rank_char_two m hm1 h2 r' (fun hxy ↦ hr hxy) U hU
  refine ⟨hupper, ?_, ?_⟩
  · let rZ : ZykovPoset (h - 1) → Fin h :=
      fun x ↦ ⟨(ZykovPoset.strictRank (h - 1) x).val, by
        have := (ZykovPoset.strictRank (h - 1) x).isLt; omega⟩
    exact hupper (ZykovPoset (h - 1)) rZ (fun hxy ↦ ZykovPoset.strictRank_strictMono (h - 1) hxy)
      (zeta R (ZykovPoset (h - 1))) (fun x ↦ by simp)
  · rintro ⟨j, hjm, hjprod⟩
    have hcov : ∀ {x y : ZykovPoset (h - 1)}, x ⋖ y → zeta R (ZykovPoset (h - 1)) x y ≠ 0 := by
      intro x y hxy
      simp [hxy.le]
    have hline : (uniqLineGraph (ZykovPoset (h - 1))).Colorable j :=
      uniqLineGraph_colorable_of_isProdInvolutions_char_two h2 hjprod hcov
    have hhasse : (SimpleGraph.hasse (ZykovPoset (h - 1))).Colorable (2 ^ j) :=
      hasse_colorable_two_pow_of_uniqLineGraph_colorable
        (ZykovPoset.hasUniqueTwoPathIntermediate (h - 1)) hline
    have hpow_le : 2 ^ j ≤ h - 1 := by
      have h1 : 2 ^ j ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hjm
      omega
    exact ZykovPoset.hasse_not_colorable (h - 1) (hhasse.mono hpow_le)

private theorem clog_two_pow_succ (k : ℕ) : Nat.clog 2 (2 ^ k + 1) = k + 1 := by
  have hle : Nat.clog 2 (2 ^ k + 1) ≤ k + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hlt : k < Nat.clog 2 (2 ^ k + 1) := by
    by_contra h
    push Not at h
    have hle' : 2 ^ k + 1 ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
    omega
  omega

/-- **Corollary (Unbounded Involution Width in Characteristic 2)**:
Over any nontrivial characteristic-2 ring `R` without zero divisors and for every `k : ℕ`,
`ZykovPoset (2^k)` has exact involution width `k + 1`. -/
theorem involution_width_unbounded_char_two
    {R : Type*} [Ring R] [NoZeroDivisors R] [Nontrivial R] (h2 : (2 : R) = 0) (k : ℕ) :
    IsProdInvolutions (zeta R (ZykovPoset (2 ^ k))) (k + 1) ∧
    ¬ IsProdInvolutionsLe (zeta R (ZykovPoset (2 ^ k))) k := by
  have hh : 2 ≤ 2 ^ k + 1 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have h := (extremal_involution_width_of_height_char_two h2 hh).2
  simpa [clog_two_pow_succ k] using h

end ExtremalHeight

/-! ### 4. Universal Unboundedness over All Nontrivial Commutative Rings -/

section UniversalCommRing

/-- Functorial pushforward of incidence algebras along a ring homomorphism `f : R →+* S`. -/
def mapRingHom {R S P : Type*} [Ring R] [Ring S] [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (f : R →+* S) : IncidenceAlgebra R P →+* IncidenceAlgebra S P where
  toFun g := ⟨fun a b ↦ f (g a b), fun hab ↦ by rw [g.apply_eq_zero_of_not_le hab, map_zero]⟩
  map_one' := by
    ext a b
    by_cases h : a = b <;> simp [h]
  map_mul' g₁ g₂ := by
    ext a b
    change f (∑ x : P, g₁ a x * g₂ x b) = ∑ x : P, f (g₁ a x) * f (g₂ x b)
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ map_mul f _ _
  map_zero' := by ext a b; simp
  map_add' g₁ g₂ := by ext a b; exact map_add f _ _

theorem mapRingHom_zeta {R S P : Type*} [Ring R] [Ring S] [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (f : R →+* S) :
    mapRingHom (P := P) f (zeta R P) = zeta S P := by
  ext a b
  by_cases h : a ≤ b <;> simp [mapRingHom, h]

theorem isProdInvolutionsLe_map {R S P : Type*} [Ring R] [Ring S] [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (f : R →+* S) {g : IncidenceAlgebra R P} {k : ℕ}
    (hg : IsProdInvolutionsLe g k) :
    IsProdInvolutionsLe (mapRingHom f g) k := by
  rcases hg with ⟨m, hmk, L, hlen, hL, rfl⟩
  refine ⟨m, hmk, L.map (mapRingHom f), by simp [hlen], ?_, by rw [map_list_prod]⟩
  intro B hB
  rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
  rw [← map_pow, hL A hA, map_one]

/-- **Theorem 4 (Universal Unboundedness over All Nontrivial Commutative Rings)**:
For every nontrivial commutative ring `R` (of any characteristic, possibly with zero divisors or
nilpotents) and every `k : ℕ`, `zeta R (ZykovPoset (2^k))` cannot be written as a product of
`k` or fewer involutions, while `k + 2` involutions suffice. -/
theorem involution_width_unbounded_commRing
    {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) :
    ¬ IsProdInvolutionsLe (zeta R (ZykovPoset (2 ^ k))) k ∧
    IsProdInvolutions (zeta R (ZykovPoset (2 ^ k))) (k + 2) := by
  constructor
  · intro hle
    rcases Ideal.exists_maximal R with ⟨I, hI⟩
    let _ : I.IsMaximal := hI
    let _ : Field (R ⧸ I) := Ideal.Quotient.field I
    have hF : IsProdInvolutionsLe (zeta (R ⧸ I) (ZykovPoset (2 ^ k))) k := by
      have h := isProdInvolutionsLe_map (Ideal.Quotient.mk I) hle
      rwa [mapRingHom_zeta] at h
    have hh : 2 ≤ 2 ^ k + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    by_cases h2 : (2 : R ⧸ I) = 0
    · have hnot := (extremal_involution_width_of_height_char_two h2 hh).2.2
      simp only [clog_two_pow_succ k, Nat.add_sub_cancel] at hnot
      exact hnot hF
    · have hnot := (extremal_involution_width_of_height_char_ne_two h2 hh).2.2
      simp only [clog_two_pow_succ k] at hnot
      rcases hF with ⟨m, hmk, hmprod⟩
      exact hnot ⟨m, Nat.le_trans hmk (Nat.le_succ k), hmprod⟩
  · have hle_pow : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    let r' : ZykovPoset (2 ^ k) → Fin (2 ^ (k + 1)) :=
      fun x ↦ ⟨(ZykovPoset.strictRank (2 ^ k) x).val,
        lt_of_lt_of_le (ZykovPoset.strictRank (2 ^ k) x).isLt hle_pow⟩
    exact isProdInvolutions_of_fin_pow_two_rank (k + 1) r'
      (fun hxy ↦ ZykovPoset.strictRank_strictMono (2 ^ k) hxy)
      (zeta R (ZykovPoset (2 ^ k))) (fun x ↦ by simp)

end UniversalCommRing

/-! ### 5. Tight `log₂ h + O(1)` Height Bound for Bipartite Hasse Graphs -/

section TightBipartiteHeight

/-- Linear height control for `SplitBlowSub Q d`: a strict rank `Q → Fin h` induces a strict
rank `SplitBlowSub Q d → Fin (2 * h - 1)`. -/
def SplitBlowSub.strictRank {Q : Type*} [PartialOrder Q] {d h : ℕ}
    (r : Q → Fin h) (hr : ∀ {x y : Q}, x < y → r x < r y) :
    SplitBlowSub Q d → Fin (2 * h - 1)
  | .vert u _ => ⟨2 * (r u).val, by have := (r u).isLt; omega⟩
  | .mid e _ _ => ⟨2 * (r e.1.1).val + 1, by
      have h1 : (r e.1.1).val < (r e.1.2).val := hr e.2.1
      have h2 := (r e.1.2).isLt
      omega⟩

theorem SplitBlowSub.strictRank_strictMono {Q : Type*} [PartialOrder Q] {d h : ℕ}
    (r : Q → Fin h) (hr : ∀ {x y : Q}, x < y → r x < r y) :
    ∀ {x y : SplitBlowSub Q d}, x < y →
      SplitBlowSub.strictRank r hr x < SplitBlowSub.strictRank r hr y := by
  intro x y hxy
  cases x with
  | vert u s =>
    cases y with
    | vert v t =>
      have huv : u < v := hxy.elim And.left (fun h ↦ h.1.1)
      have hrv : (r u).val < (r v).val := hr huv
      exact Fin.mk_lt_mk.mpr (by omega)
    | mid e i b =>
      have hle : (r u).val ≤ (r e.1.1).val := by
        rcases hxy with hu | ⟨rfl, _⟩
        · exact Nat.le_of_lt (hr hu)
        · exact le_rfl
      exact Fin.mk_lt_mk.mpr (by omega)
  | mid e i b =>
    have h12 : (r e.1.1).val < (r e.1.2).val := hr e.2.1
    cases y with
    | vert v t =>
      have h2v : (r e.1.2).val ≤ (r v).val := by
        rcases hxy with hv | ⟨rfl, _⟩
        · exact Nat.le_of_lt (hr hv)
        · exact le_rfl
      exact Fin.mk_lt_mk.mpr (by omega)
    | mid e' j c =>
      have h21 : (r e.1.2).val ≤ (r e'.1.1).val := by
        rcases hxy with hlt | ⟨heq, _⟩
        · exact Nat.le_of_lt (hr hlt)
        · rw [heq]
      exact Fin.mk_lt_mk.mpr (by omega)

/-- **Theorem 5 (Tight `log₂ h + O(1)` Height Bound for Bipartite Hasse Graphs)**:
For every field `K` with `char K ≠ 2` and every `k ≥ 1`, there exists a finite poset `P` with:
- bipartite Hasse graph (`Colorable 2 ∧ ¬ Colorable 1`),
- height `≤ 2^k + 1` (explicit strict rank `P → Fin (2^k + 1)`),
- involution width trapped in `{k + 1, k + 2}`:
  `¬ IsProdInvolutionsLe (zeta K P) k ∧ IsProdInvolutions (zeta K P) (k + 2)`. -/
theorem bipartite_hasse_tight_height_involution_width
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop)),
      (SimpleGraph.hasse P).Colorable 2 ∧
      ¬ (SimpleGraph.hasse P).Colorable 1 ∧
      (∃ r : P → Fin (2 ^ k + 1), ∀ {x y : P}, x < y → r x < r y) ∧
      ¬ IsProdInvolutionsLe (zeta K P) k ∧
      IsProdInvolutions (zeta K P) (k + 2) := by
  classical
  let Q := ZykovPoset (2 ^ (k - 1))
  let E := {e : Q × Q // e.1 ⋖ e.2}
  let d := max 5 (Fintype.card E * 2 ^ (k - 1) * (2 * k + 1) + 1)
  let P := SplitBlowSub Q d
  have hd5 : 5 ≤ d := le_max_left _ _
  have hQ_edge : ∃ u v : Q, u ⋖ v := ZykovPoset.exists_covBy Nat.one_le_two_pow
  have hQ_notcol : ¬ (SimpleGraph.hasse Q).Colorable (2 ^ (k - 1)) :=
    ZykovPoset.hasse_not_colorable (2 ^ (k - 1))
  have hheight_eq : 2 * (2 ^ (k - 1) + 1) - 1 = 2 ^ k + 1 := by
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
    omega
  let rRaw : P → Fin (2 * (2 ^ (k - 1) + 1) - 1) :=
    SplitBlowSub.strictRank (ZykovPoset.strictRank (2 ^ (k - 1)))
      (ZykovPoset.strictRank_strictMono (2 ^ (k - 1)))
  let rP : P → Fin (2 ^ k + 1) := fun x ↦ ⟨(rRaw x).val, hheight_eq ▸ (rRaw x).isLt⟩
  have hrP : ∀ {x y : P}, x < y → rP x < rP y := fun hxy ↦
    SplitBlowSub.strictRank_strictMono (ZykovPoset.strictRank (2 ^ (k - 1)))
      (ZykovPoset.strictRank_strictMono (2 ^ (k - 1))) hxy
  have hupper : IsProdInvolutions (zeta K P) (k + 2) := by
    have hle_pow : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    let r' : P → Fin (2 ^ (k + 1)) := fun x ↦ ⟨(rP x).val, lt_of_lt_of_le (rP x).isLt hle_pow⟩
    exact isProdInvolutions_of_fin_pow_two_rank (k + 1) r' (fun hxy ↦ hrP hxy)
      (zeta K P) (fun x ↦ by simp)
  have hlower : ¬ IsProdInvolutionsLe (zeta K P) k := by
    rintro ⟨m, hmk, L, rfl, hL, hzeta⟩
    have hkprod : IsProdInvolutions (zeta K P) k := by
      refine ⟨L ++ List.replicate (k - L.length) 1, by simp [hmk], ?_, ?_⟩
      · intro A hA
        rcases List.mem_append.mp hA with hA | hA
        · exact hL A hA
        · rw [List.eq_of_mem_replicate hA]; exact one_pow 2
      · simp [hzeta]
    exact splitBlowSub_zeta_not_isProdInvolutions h2 k hk hQ_notcol hkprod
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    SplitBlowSub.hasse_colorable_two (by omega),
    SplitBlowSub.hasse_not_colorable_one (by omega) hQ_edge,
    ⟨rP, hrP⟩, hlower, hupper⟩

end TightBipartiteHeight

end IncidenceAlgebra

/-! ### 6. Non-Degenerate Top-Level Examples -/

section TopLevelExamples

open IncidenceAlgebra

/-- Example 1: On `ZykovPoset 2` (height `3`, the 5-vertex crown/C5), exact involution width
is `3` over `ℚ` and `2` over `ZMod 2` (exact characteristic-2 separation of `1`). -/
example :
    (IsProdInvolutions (zeta ℚ (ZykovPoset 2)) 3 ∧
     ¬ IsProdInvolutionsLe (zeta ℚ (ZykovPoset 2)) 2) ∧
    (IsProdInvolutions (zeta (ZMod 2) (ZykovPoset 2)) 2 ∧
     ¬ IsProdInvolutionsLe (zeta (ZMod 2) (ZykovPoset 2)) 1) := by
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  have hQ := (extremal_involution_width_of_height_char_ne_two
    (K := ℚ) (by norm_num) (h := 3) (by decide)).2
  have hF2 := (extremal_involution_width_of_height_char_two
    (R := ZMod 2) (by decide) (h := 3) (by decide)).2
  have hclog : Nat.clog 2 3 = 2 := by decide
  simpa [hclog] using And.intro hQ hF2

/-- Example 2: On `ZykovPoset 4` (height `5`), exact involution width is `3` over `ZMod 2`
and `4` over `ℚ`. -/
example :
    (IsProdInvolutions (zeta (ZMod 2) (ZykovPoset 4)) 3 ∧
     ¬ IsProdInvolutionsLe (zeta (ZMod 2) (ZykovPoset 4)) 2) ∧
    (IsProdInvolutions (zeta ℚ (ZykovPoset 4)) 4 ∧
     ¬ IsProdInvolutionsLe (zeta ℚ (ZykovPoset 4)) 3) := by
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  have hF2 := (extremal_involution_width_of_height_char_two
    (R := ZMod 2) (by decide) (h := 5) (by decide)).2
  have hQ := (extremal_involution_width_of_height_char_ne_two
    (K := ℚ) (by norm_num) (h := 5) (by decide)).2
  have hclog : Nat.clog 2 5 = 3 := by decide
  simpa [hclog] using And.intro hF2 hQ

/-- Example 3: Over the non-domain ring `ZMod 4` (with nilpotents) and over `ℤ`,
`ZykovPoset 8` requires strictly more than `3` involutions and at most `5`. -/
example :
    (¬ IsProdInvolutionsLe (zeta (ZMod 4) (ZykovPoset 8)) 3 ∧
     IsProdInvolutions (zeta (ZMod 4) (ZykovPoset 8)) 5) ∧
    (¬ IsProdInvolutionsLe (zeta ℤ (ZykovPoset 8)) 3 ∧
     IsProdInvolutions (zeta ℤ (ZykovPoset 8)) 5) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨involution_width_unbounded_commRing (R := ZMod 4) 3,
    involution_width_unbounded_commRing (R := ℤ) 3⟩

/-- Example 4: Tight bipartite Hasse graph at `k = 4` over `ℚ`: chromatic number `2`,
height `≤ 17` (down from `65537` in `D-005.1`), involution width in `{5, 6}`. -/
example :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop)),
      (SimpleGraph.hasse P).Colorable 2 ∧
      ¬ (SimpleGraph.hasse P).Colorable 1 ∧
      (∃ r : P → Fin 17, ∀ {x y : P}, x < y → r x < r y) ∧
      ¬ IsProdInvolutionsLe (zeta ℚ P) 4 ∧
      IsProdInvolutions (zeta ℚ P) 6 := by
  simpa using bipartite_hasse_tight_height_involution_width
    (K := ℚ) (by norm_num) (k := 4) (by decide)

end TopLevelExamples
