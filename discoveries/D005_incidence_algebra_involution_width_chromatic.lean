import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Basic

/-!
# Involution Width vs. Coninvolutory Width in Finite Poset Incidence Algebras

Self-contained Mathlib 4 formalization of:
1. Covering-cut chromatic lower bound: `k ≥ 1 + ⌈log₂ χ(H(P))⌉` for products of `k` involutions
   in `IncidenceAlgebra K P` (`char K ≠ 2`) that are nonvanishing on covering edges (e.g. `ζ_P`).
2. Recursive halving height upper bound: every element of `I(P, K)ˣ_{±1}` on a poset of height
   `h ≥ 2` is a product of at most `2 * ⌈log₂ h⌉` involutions (sharp `width = 2` for `h = 2`).
3. Explicit unboundedness on the interval-order Shift Poset `P_n`: `ζ_{P_n}` for `n = 2^(2^m) + 1`
   cannot be written as `m + 1` involutions, refuting any constant bound like Slowik's `4`.
4. Bidirectional sharp separation between involution width and coninvolutory width in `I(P, ℂ)`:
   coninvolutory width is universally `≤ 3` (giving unbounded gap `3 < m + 2` on `P_{2^(2^m)+1}`),
   while on the 4-crown `K_{2,2}` an explicit unitriangular element has `invWidth = 2 < 3 = coninvWidth`.
-/

open Finset

/-! ### 1. Inlined Finite Poset Incidence Algebra -/

/-- Incidence algebra `I(α, R)` of a poset `α` over a ring `R` (inlined from `PaperLib` for
pure-Mathlib self-containment). -/
structure IncidenceAlgebra (R : Type*) (α : Type*) [LE α] [Zero R] where
  toFun : α → α → R
  eq_zero_of_not_le' : ∀ {a b : α}, ¬ a ≤ b → toFun a b = 0

namespace IncidenceAlgebra

section Basic

variable {R : Type*} {α : Type*} [LE α] [Zero R]

instance : CoeFun (IncidenceAlgebra R α) (fun _ ↦ α → α → R) where
  coe := IncidenceAlgebra.toFun

@[ext]
theorem ext {f g : IncidenceAlgebra R α} (h : ∀ a b, f a b = g a b) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext a b; exact h a b

theorem apply_eq_zero_of_not_le {a b : α} (hab : ¬ a ≤ b) (f : IncidenceAlgebra R α) :
    f a b = 0 :=
  f.eq_zero_of_not_le' hab

end Basic

section RingInst

variable {R : Type*} {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  [DecidableRel (· ≤ · : α → α → Prop)] [Ring R]

instance : Zero (IncidenceAlgebra R α) where
  zero := ⟨fun _ _ ↦ 0, fun _ ↦ rfl⟩

instance : One (IncidenceAlgebra R α) where
  one := ⟨fun a b ↦ if a = b then 1 else 0, fun {a b} hab ↦ by
    simp only [ite_eq_right_iff]; rintro rfl; exact (hab le_rfl).elim⟩

instance : Add (IncidenceAlgebra R α) where
  add f g := ⟨fun a b ↦ f a b + g a b, fun hab ↦ by
    rw [f.apply_eq_zero_of_not_le hab, g.apply_eq_zero_of_not_le hab, add_zero]⟩

instance : Neg (IncidenceAlgebra R α) where
  neg f := ⟨fun a b ↦ - f a b, fun hab ↦ by
    rw [f.apply_eq_zero_of_not_le hab, neg_zero]⟩

instance : Sub (IncidenceAlgebra R α) where
  sub f g := ⟨fun a b ↦ f a b - g a b, fun hab ↦ by
    rw [f.apply_eq_zero_of_not_le hab, g.apply_eq_zero_of_not_le hab, sub_zero]⟩

instance : Mul (IncidenceAlgebra R α) where
  mul f g := ⟨fun a b ↦ ∑ x : α, f a x * g x b, fun {a b} hab ↦ by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hax : a ≤ x
    · have hxb : ¬ x ≤ b := fun h ↦ hab (hax.trans h)
      rw [g.apply_eq_zero_of_not_le hxb, mul_zero]
    · rw [f.apply_eq_zero_of_not_le hax, zero_mul]⟩

omit [Fintype α] [DecidableEq α] [DecidableRel (· ≤ · : α → α → Prop)] in
@[simp] theorem zero_apply (a b : α) : (0 : IncidenceAlgebra R α) a b = 0 := rfl

omit [Fintype α] [DecidableRel (· ≤ · : α → α → Prop)] in
@[simp] theorem one_apply (a b : α) :
    (1 : IncidenceAlgebra R α) a b = if a = b then 1 else 0 := rfl

omit [Fintype α] [DecidableEq α] [DecidableRel (· ≤ · : α → α → Prop)] in
@[simp] theorem add_apply (f g : IncidenceAlgebra R α) (a b : α) :
    (f + g) a b = f a b + g a b := rfl

omit [Fintype α] [DecidableEq α] [DecidableRel (· ≤ · : α → α → Prop)] in
@[simp] theorem neg_apply (f : IncidenceAlgebra R α) (a b : α) :
    (-f) a b = - f a b := rfl

omit [Fintype α] [DecidableEq α] [DecidableRel (· ≤ · : α → α → Prop)] in
@[simp] theorem sub_apply (f g : IncidenceAlgebra R α) (a b : α) :
    (f - g) a b = f a b - g a b := rfl

omit [DecidableEq α] in
theorem mul_apply (f g : IncidenceAlgebra R α) (a b : α) :
    (f * g) a b = ∑ x : α, f a x * g x b := rfl

instance : Ring (IncidenceAlgebra R α) where
  add_assoc f g h := by ext a b; simp [add_assoc]
  zero_add f := by ext a b; simp
  add_zero f := by ext a b; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext a b; simp
  sub_eq_add_neg f g := by ext a b; exact sub_eq_add_neg _ _
  add_comm f g := by ext a b; simp [add_comm]
  mul_assoc f g h := by
    ext a b
    simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
  zero_mul f := by ext a b; simp [mul_apply]
  mul_zero f := by ext a b; simp [mul_apply]
  one_mul f := by
    ext a b
    simp only [mul_apply, one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  mul_one f := by
    ext a b
    simp only [mul_apply, one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hxb; simp [hxb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  left_distrib f g h := by
    ext a b
    simp only [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext a b
    simp only [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq α] in
@[simp]
theorem mul_apply_diag (f g : IncidenceAlgebra R α) (x : α) :
    (f * g) x x = f x x * g x x := by
  rw [mul_apply, Finset.sum_eq_single x]
  · intro z _ hzx
    by_cases hxz : x ≤ z
    · have hzx' : ¬ z ≤ x := fun h ↦ hzx (le_antisymm h hxz)
      rw [g.apply_eq_zero_of_not_le hzx', mul_zero]
    · rw [f.apply_eq_zero_of_not_le hxz, zero_mul]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

theorem mul_apply_covBy (f g : IncidenceAlgebra R α) {x y : α} (hxy : x ⋖ y) :
    (f * g) x y = f x x * g x y + f x y * g y y := by
  rw [mul_apply]
  have hsub : ({x, y} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hxy.ne]
  · intro z _ hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    by_cases hxz : x ≤ z
    · by_cases hzy : z ≤ y
      · exfalso
        have hlt1 : x < z := lt_of_le_of_ne hxz (Ne.symm hz.1)
        have hlt2 : z < y := lt_of_le_of_ne hzy hz.2
        exact hxy.2 hlt1 hlt2
      · rw [g.apply_eq_zero_of_not_le hzy, mul_zero]
    · rw [f.apply_eq_zero_of_not_le hxz, zero_mul]

/-- The zeta function `ζ_α(x, y) = 1` if `x ≤ y`, `0` otherwise. -/
def zeta (R : Type*) (α : Type*) [PartialOrder α] [DecidableRel (· ≤ · : α → α → Prop)]
    [Zero R] [One R] : IncidenceAlgebra R α where
  toFun a b := if a ≤ b then 1 else 0
  eq_zero_of_not_le' hab := by simp [hab]

@[simp]
theorem zeta_apply {R α : Type*} [PartialOrder α] [DecidableRel (· ≤ · : α → α → Prop)]
    [Zero R] [One R] (a b : α) :
    zeta R α a b = if a ≤ b then 1 else 0 := rfl

/-- Diagonal element in `I(α, R)`. -/
def diagonal {R α : Type*} [PartialOrder α] [DecidableEq α] [Zero R] (d : α → R) :
    IncidenceAlgebra R α where
  toFun a b := if a = b then d a else 0
  eq_zero_of_not_le' {a b} hab := by
    simp only [ite_eq_right_iff]; rintro rfl; exact (hab le_rfl).elim

@[simp]
theorem diagonal_apply {R α : Type*} [PartialOrder α] [DecidableEq α] [Zero R]
    (d : α → R) (a b : α) :
    diagonal d a b = if a = b then d a else 0 := rfl

@[simp]
theorem diagonal_mul_apply {R α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)] [Ring R] (d : α → R) (f : IncidenceAlgebra R α)
    (a b : α) :
    (diagonal d * f) a b = d a * f a b := by
  rw [mul_apply, Finset.sum_eq_single a]
  · simp
  · intro z _ hza; simp [hza.symm]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

@[simp]
theorem mul_diagonal_apply {R α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)] [Ring R] (f : IncidenceAlgebra R α) (d : α → R)
    (a b : α) :
    (f * diagonal d) a b = f a b * d b := by
  rw [mul_apply, Finset.sum_eq_single b]
  · simp
  · intro z _ hzb; simp [hzb]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

/-- `f` is a product of exactly `k` involutions (`A ^ 2 = 1`) in `I(α, R)`. -/
def IsProdInvolutions {R α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)] [Ring R] (f : IncidenceAlgebra R α) (k : ℕ) : Prop :=
  ∃ L : List (IncidenceAlgebra R α), L.length = k ∧ (∀ A ∈ L, A ^ 2 = 1) ∧ f = L.prod

/-- `f` is a product of at most `k` involutions in `I(α, R)`. -/
def IsProdInvolutionsLe {R α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)] [Ring R] (f : IncidenceAlgebra R α) (k : ℕ) : Prop :=
  ∃ m ≤ k, IsProdInvolutions f m

end RingInst

/-! ### 2. Theorem 1: Covering-Cut Chromatic Lower Bound -/

section ChromaticLowerBound

variable {K P : Type*} [Field K] [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

private theorem one_ne_neg_one_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (1 : K) ≠ -1 := by
  intro h
  apply h2
  calc (2 : K) = 1 + 1 := by ring
    _ = 1 + -1 := by rw [← h]
    _ = 0 := by ring

theorem involution_diag_sq_eq_one {A : IncidenceAlgebra K P} (hA : A ^ 2 = 1) (x : P) :
    A x x = 1 ∨ A x x = -1 := by
  have h : (A * A) x x = (1 : IncidenceAlgebra K P) x x := by rw [← sq, hA]
  rw [mul_apply_diag, one_apply, ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim)] at h
  exact sq_eq_one_iff.mp (by simpa [sq] using h)

theorem involution_covBy_eq_zero_of_diag_eq {A : IncidenceAlgebra K P} (hA : A ^ 2 = 1)
    (h2 : (2 : K) ≠ 0) {x y : P} (hxy : x ⋖ y) (hdiag : A x x = A y y) :
    A x y = 0 := by
  have h : (A * A) x y = (1 : IncidenceAlgebra K P) x y := by rw [← sq, hA]
  rw [mul_apply_covBy A A hxy, one_apply, ite_eq_right_iff.mpr (fun heq ↦ (hxy.ne heq).elim),
    ← hdiag] at h
  have h' : (2 * A x x) * A x y = 0 := by
    calc (2 * A x x) * A x y = A x x * A x y + A x y * A x x := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp h' with hzero | hAxy
  · exfalso
    rcases involution_diag_sq_eq_one hA x with h1 | hm1
    · rw [h1, mul_one] at hzero; exact h2 hzero
    · rw [hm1, mul_neg_one, neg_eq_zero] at hzero; exact h2 hzero
  · exact hAxy

private theorem list_prod_diag {L : List (IncidenceAlgebra K P)} (x : P) :
    L.prod x x = (L.map (fun A ↦ A x x)).prod := by
  induction L with
  | nil => simp
  | cons A t ih => simp [List.prod_cons, mul_apply_diag, ih]

private theorem list_prod_covBy_eq_zero {L : List (IncidenceAlgebra K P)} {x y : P}
    (hxy : x ⋖ y) (hzero : ∀ A ∈ L, A x y = 0) :
    L.prod x y = 0 := by
  induction L with
  | nil => simp [one_apply, hxy.ne]
  | cons A t ih =>
    rw [List.prod_cons, mul_apply_covBy A t.prod hxy]
    rw [hzero A List.mem_cons_self, ih (fun B hB ↦ hzero B (List.mem_cons_of_mem _ hB))]
    simp

private theorem list_prod_ne_zero {L : List K} (h : ∀ r ∈ L, r ≠ 0) : L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

omit [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] in
private theorem list_prod_last_eq_of_init_eq {L : List (IncidenceAlgebra K P)} (hle : 1 ≤ L.length)
    (x y : P) (hprod : (L.map (fun A ↦ A x x)).prod = (L.map (fun A ↦ A y y)).prod)
    (hne_zero : ∀ A ∈ L, A x x ≠ 0)
    (hinit : ∀ (j : ℕ) (hj : j < L.length - 1),
      L[j] x x = L[j] y y) :
    L[L.length - 1] x x = L[L.length - 1] y y := by
  have hsplit : L = L.take (L.length - 1) ++ [L[L.length - 1]] := by
    conv_lhs => rw [← List.take_append_drop (L.length - 1) L]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  have htake : (L.take (L.length - 1)).map (fun A ↦ A x x) =
      (L.take (L.length - 1)).map (fun A ↦ A y y) := by
    refine List.ext_getElem ?_ ?_
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_take] at hj1
      have hj : j < L.length - 1 := lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
      simp only [List.getElem_map, List.getElem_take]
      exact hinit j hj
  have hprod_take : ((L.take (L.length - 1)).map (fun A ↦ A x x)).prod ≠ 0 := by
    apply list_prod_ne_zero
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨A, hA, rfl⟩
    exact hne_zero A (List.mem_of_mem_take hA)
  rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append,
    ← htake, List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton] at hprod
  exact mul_left_cancel₀ hprod_take hprod

/-- **Theorem 1 (Covering-Cut Chromatic Lower Bound)**:
If `U ∈ I(P, K)` has `U x x = 1` for all `x`, is nonzero on every covering edge `x ⋖ y`, and
is a product of `k` involutions (`char K ≠ 2`), and `P` has at least one covering edge, then
`1 ≤ k` and the undirected Hasse graph `H(P)` is `2 ^ (k - 1)`-colorable. -/
theorem hasse_colorable_of_isProdInvolutions
    (h2 : (2 : K) ≠ 0) {U : IncidenceAlgebra K P}
    (hdiag : ∀ x, U x x = 1) (hcov : ∀ x y, x ⋖ y → U x y ≠ 0)
    (hedge : ∃ x y : P, x ⋖ y) {k : ℕ} (hk : IsProdInvolutions U k) :
    1 ≤ k ∧ (SimpleGraph.hasse P).Colorable (2 ^ (k - 1)) := by
  classical
  rcases hk with ⟨L, rfl, hL, rfl⟩
  have hne : L ≠ [] := by
    rintro rfl
    rcases hedge with ⟨x, y, hxy⟩
    exact hcov x y hxy (by simp [hxy.ne])
  have hlen : 1 ≤ L.length := List.length_pos_of_ne_nil hne
  refine ⟨hlen, ?_⟩
  let col : P → (Fin (L.length - 1) → Bool) := fun x i ↦
    decide ((L[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _))) x x = 1)
  have hvalid : ∀ {x y : P}, (SimpleGraph.hasse P).Adj x y → col x ≠ col y := by
    have hcov_neq : ∀ {x y : P}, x ⋖ y → col x ≠ col y := by
      intro x y hxy heq
      have hagree_init : ∀ (j : ℕ) (hj : j < L.length - 1), L[j] x x = L[j] y y := by
        intro j hj
        have hcolj := congrFun heq ⟨j, hj⟩
        simp only [col, decide_eq_decide] at hcolj
        rcases involution_diag_sq_eq_one (hL _ (List.getElem_mem _)) x with hx1 | hxm1 <;>
        rcases involution_diag_sq_eq_one (hL _ (List.getElem_mem _)) y with hy1 | hym1
        · rw [hx1, hy1]
        · exfalso; have := hcolj.mp hx1; rw [this] at hym1
          exact one_ne_neg_one_of_two_ne_zero h2 hym1
        · exfalso; have := hcolj.mpr hy1; rw [this] at hxm1
          exact one_ne_neg_one_of_two_ne_zero h2 hxm1
        · rw [hxm1, hym1]
      have hprod_eq : (L.map (fun A ↦ A x x)).prod = (L.map (fun A ↦ A y y)).prod := by
        rw [← list_prod_diag, ← list_prod_diag, hdiag x, hdiag y]
      have hne_zero : ∀ A ∈ L, A x x ≠ 0 := by
        intro A hA
        rcases involution_diag_sq_eq_one (hL A hA) x with h1 | hm1
        · rw [h1]; exact one_ne_zero
        · rw [hm1]; exact neg_ne_zero.mpr one_ne_zero
      have hlast := list_prod_last_eq_of_init_eq hlen x y hprod_eq hne_zero hagree_init
      have hagree_all : ∀ A ∈ L, A x x = A y y := by
        intro A hA
        rw [List.mem_iff_getElem] at hA
        rcases hA with ⟨j, hj, rfl⟩
        by_cases hj' : j < L.length - 1
        · exact hagree_init j hj'
        · have hj_eq : j = L.length - 1 := by omega
          subst hj_eq; exact hlast
      have hzero : ∀ A ∈ L, A x y = 0 := fun A hA ↦
        involution_covBy_eq_zero_of_diag_eq (hL A hA) h2 hxy (hagree_all A hA)
      exact hcov x y hxy (list_prod_covBy_eq_zero hxy hzero)
    intro x y hadj
    rcases SimpleGraph.hasse_adj.mp hadj with hxy | hyx
    · exact hcov_neq hxy
    · exact (hcov_neq hyx).symm
  let e : (Fin (L.length - 1) → Bool) ≃ Fin (2 ^ (L.length - 1)) :=
    Fintype.equivFinOfCardEq (by simp)
  exact ⟨SimpleGraph.Coloring.mk (fun x ↦ e (col x)) fun hadj ↦
    e.injective.ne (hvalid hadj)⟩

/-- Specialization of Theorem 1 to `zeta K P`. -/
theorem hasse_colorable_of_zeta_isProdInvolutions
    (h2 : (2 : K) ≠ 0) (hedge : ∃ x y : P, x ⋖ y) {k : ℕ}
    (hk : IsProdInvolutions (zeta K P) k) :
    1 ≤ k ∧ (SimpleGraph.hasse P).Colorable (2 ^ (k - 1)) :=
  hasse_colorable_of_isProdInvolutions h2
    (fun x ↦ by simp) (fun x y hxy ↦ by simp [hxy.le]) hedge hk

end ChromaticLowerBound

/-! ### 3. Theorem 2: Recursive Halving Height Upper Bound -/

section HeightUpperBound

private theorem pad_isProdInvolutions {K P : Type*} [Field K] [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    {f : IncidenceAlgebra K P} {m M : ℕ} (hm : IsProdInvolutions f m) (hM : m ≤ M) :
    IsProdInvolutions f M := by
  rcases hm with ⟨L, rfl, hL, rfl⟩
  refine ⟨L ++ List.replicate (M - L.length) 1, by simp [hM], ?_, ?_⟩
  · intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · exact hL A hA
    · rw [List.eq_of_mem_replicate hA]; exact one_pow 2
  · simp

private theorem isProdInvolutions_one_of_antichain {K P : Type*} [Field K] [PartialOrder P]
    [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (hanti : ∀ x y : P, ¬ x < y) {U : IncidenceAlgebra K P}
    (hU : ∀ x, U x x = 1 ∨ U x x = -1) :
    IsProdInvolutions U 1 := by
  refine ⟨[U], rfl, ?_, by simp⟩
  intro A hA
  rw [List.mem_singleton.mp hA]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [sq, mul_apply_diag, one_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    rcases hU x with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · have hle : ¬ x ≤ y := fun h ↦ hanti x y (lt_of_le_of_ne h hxy)
    rw [sq, mul_apply, one_apply, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : x = z
    · subst hxz; rw [U.apply_eq_zero_of_not_le hle, mul_zero]
    · have hxz_le : ¬ x ≤ z := fun h ↦ hanti x z (lt_of_le_of_ne h hxz)
      rw [U.apply_eq_zero_of_not_le hxz_le, zero_mul]

private def restrictIncidence {K P : Type*} [Zero K] [PartialOrder P]
    {Q : P → Prop} (f : IncidenceAlgebra K P) : IncidenceAlgebra K {x : P // Q x} where
  toFun x y := f x.1 y.1
  eq_zero_of_not_le' hab := f.eq_zero_of_not_le' hab

private def blockDiag {K P : Type*} [Zero K] [PartialOrder P] (r : P → ℕ) (m : ℕ)
    (f₀ : IncidenceAlgebra K {x : P // r x < m})
    (f₁ : IncidenceAlgebra K {x : P // m ≤ r x}) : IncidenceAlgebra K P where
  toFun x y :=
    if hx : r x < m then
      if hy : r y < m then f₀ ⟨x, hx⟩ ⟨y, hy⟩ else 0
    else
      if hy : m ≤ r y then f₁ ⟨x, not_lt.mp hx⟩ ⟨y, hy⟩ else 0
  eq_zero_of_not_le' {x y} hab := by
    split_ifs with hx hy hy'
    · exact f₀.eq_zero_of_not_le' hab
    · rfl
    · exact f₁.eq_zero_of_not_le' hab
    · rfl

private theorem blockDiag_one {K P : Type*} [Ring K] [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (r : P → ℕ) (m : ℕ) :
    blockDiag (K := K) r m 1 1 = 1 := by
  ext x y
  simp only [blockDiag, one_apply, Subtype.ext_iff]
  split_ifs with hx hy hxy <;> simp_all <;> omega

private theorem blockDiag_mul {K P : Type*} [Ring K] [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (r : P → ℕ) (m : ℕ)
    (f₀ g₀ : IncidenceAlgebra K {x : P // r x < m})
    (f₁ g₁ : IncidenceAlgebra K {x : P // m ≤ r x}) :
    blockDiag r m (f₀ * g₀) (f₁ * g₁) = blockDiag r m f₀ f₁ * blockDiag r m g₀ g₁ := by
  ext x y
  rw [mul_apply, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset P) (fun z ↦ r z < m)]
  by_cases hx : r x < m <;> by_cases hy : r y < m
  · have h2 : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ r z < m),
        blockDiag r m f₀ f₁ x z * blockDiag r m g₀ g₁ z y = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [blockDiag, hx, hz]
    have h1 : ∑ z ∈ Finset.univ.filter (fun z ↦ r z < m),
        blockDiag r m f₀ f₁ x z * blockDiag r m g₀ g₁ z y =
        ∑ z : {z : P // r z < m}, f₀ ⟨x, hx⟩ z * g₀ z ⟨y, hy⟩ := by
      refine Finset.sum_bij (fun z hz ↦ (⟨z, (Finset.mem_filter.mp hz).2⟩ : {z : P // r z < m}))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro z₁ _ z₂ _ h; exact congrArg Subtype.val h
      · intro z _; exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩
      · intro z hz; have hz' : r z < m := (Finset.mem_filter.mp hz).2; simp [blockDiag, hx, hy, hz']
    rw [h1, h2]; simp [blockDiag, hx, hy, mul_apply, add_zero]
  · have h1 : ∑ z ∈ Finset.univ.filter (fun z ↦ r z < m),
        blockDiag r m f₀ f₁ x z * blockDiag r m g₀ g₁ z y = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [blockDiag, hy, hz]
    have h2 : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ r z < m),
        blockDiag r m f₀ f₁ x z * blockDiag r m g₀ g₁ z y = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [blockDiag, hx, hz]
    rw [h1, h2]; simp [blockDiag, hx, hy]
  · have h1 : ∑ z ∈ Finset.univ.filter (fun z ↦ r z < m),
        blockDiag r m f₀ f₁ x z * blockDiag r m g₀ g₁ z y = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [blockDiag, hx, not_le_of_gt hz]
    have h2 : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ r z < m),
        blockDiag r m f₀ f₁ x z * blockDiag r m g₀ g₁ z y = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [blockDiag, hy, hz]
    rw [h1, h2]; simp [blockDiag, hx, not_le_of_gt hy]
  · have h1 : ∑ z ∈ Finset.univ.filter (fun z ↦ r z < m),
        blockDiag r m f₀ f₁ x z * blockDiag r m g₀ g₁ z y = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [blockDiag, hx, not_le_of_gt hz]
    have h2 : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ r z < m),
        blockDiag r m f₀ f₁ x z * blockDiag r m g₀ g₁ z y =
        ∑ z : {z : P // m ≤ r z}, f₁ ⟨x, not_lt.mp hx⟩ z * g₁ z ⟨y, not_lt.mp hy⟩ := by
      refine Finset.sum_bij (fun z hz ↦ (⟨z, not_lt.mp (Finset.mem_filter.mp hz).2⟩ : {z : P // m ≤ r z}))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro z₁ _ z₂ _ h; exact congrArg Subtype.val h
      · intro z _; exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_ge z.2⟩, rfl⟩
      · intro z hz; have hz' : ¬ r z < m := (Finset.mem_filter.mp hz).2; simp [blockDiag, hx, hy, hz', not_lt.mp hz', not_lt.mp hy]
    rw [h1, h2]
    simp only [blockDiag, hx, hy, dite_false, mul_apply, zero_add, not_lt.mp hy]
    rfl

private theorem list_prod_reverse_mul {R : Type*} [Ring R] (L : List R)
    (hL : ∀ A ∈ L, A ^ 2 = 1) :
    L.reverse.prod * L.prod = 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons]
    have ha : a * a = 1 := by simpa [sq] using hL a List.mem_cons_self
    calc (t.reverse.prod * a) * (a * t.prod)
        = t.reverse.prod * (a * a) * t.prod := by simp only [mul_assoc]
      _ = t.reverse.prod * t.prod := by rw [ha, mul_one]
      _ = 1 := ih (fun b hb ↦ hL b (List.mem_cons_of_mem _ hb))

private theorem list_prod_mul_reverse {R : Type*} [Ring R] (L : List R)
    (hL : ∀ A ∈ L, A ^ 2 = 1) :
    L.prod * L.reverse.prod = 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons]
    have ha : a * a = 1 := by simpa [sq] using hL a List.mem_cons_self
    have ih' := ih (fun b hb ↦ hL b (List.mem_cons_of_mem _ hb))
    calc (a * t.prod) * (t.reverse.prod * a)
        = a * (t.prod * t.reverse.prod) * a := by simp only [mul_assoc]
      _ = a * 1 * a := by rw [ih']
      _ = a * a := by rw [mul_one]
      _ = 1 := ha

private theorem list_prod_blockDiag {K P : Type*} [Ring K] [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (r : P → ℕ) (m : ℕ)
    (L₀ : List (IncidenceAlgebra K {x : P // r x < m}))
    (L₁ : List (IncidenceAlgebra K {x : P // m ≤ r x}))
    (hlen : L₀.length = L₁.length) :
    blockDiag r m L₀.prod L₁.prod = (List.zipWith (blockDiag r m) L₀ L₁).prod := by
  induction L₀ generalizing L₁ with
  | nil =>
    cases L₁ with
    | nil => simp [blockDiag_one]
    | cons => simp at hlen
  | cons a t ih =>
    cases L₁ with
    | nil => simp at hlen
    | cons b s =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.prod_cons, List.prod_cons, List.zipWith_cons_cons, List.prod_cons,
        blockDiag_mul r m, ih s hlen]

/-- **Theorem 2 (Recursive Halving Height Upper Bound)**:
Let `P` be a finite poset with a strict rank function `r : P → ℕ` (`x < y → r x < r y`) bounded
by `h ≥ 2` (`∀ x, r x < h`). Then every `U ∈ I(P, K)ˣ_{±1}` (i.e. `U x x ∈ {1, -1}` for all `x`)
is a product of at most `2 * Nat.clog 2 h` involutions in `IncidenceAlgebra K P`.
In particular, for `h = 2` every such `U` is a product of at most `2` involutions. -/
theorem isProdInvolutions_of_rank_bound (h : ℕ) (hh : 2 ≤ h)
    {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] {K : Type*} [Field K]
    (r : P → ℕ) (hr : ∀ {x y : P}, x < y → r x < r y) (hbound : ∀ x : P, r x < h)
    (U : IncidenceAlgebra K P) (hU : ∀ x, U x x = 1 ∨ U x x = -1) :
    IsProdInvolutions U (2 * Nat.clog 2 h) := by
    by_cases hh2 : h = 2
    · subst hh2
      have hclog : Nat.clog 2 2 = 1 := by decide
      rw [hclog, mul_one]
      let Udiag : IncidenceAlgebra K P := diagonal (fun x ↦ U x x)
      let D : IncidenceAlgebra K P := diagonal (fun x ↦ if r x < 1 then (1 : K) else -1)
      let W : IncidenceAlgebra K P := Udiag * U
      have hUD_sq : (Udiag * D) ^ 2 = 1 := by
        ext x y
        rw [sq, mul_apply]
        by_cases hxy : x = y
        · subst hxy
          rw [Finset.sum_eq_single x]
          · simp only [Udiag, D, diagonal_mul_apply, diagonal_apply, ite_true, one_apply]
            rcases hU x with h1 | hm1
            · split_ifs <;> simp [h1]
            · split_ifs <;> simp [hm1]
          · intro z _ hzx
            dsimp only [Udiag, D]
            rw [diagonal_mul_apply, diagonal_mul_apply]
            have hxz : x ≠ z := fun h ↦ hzx h.symm
            simp [diagonal_apply, hxz]
          · intro hx; exact (hx (Finset.mem_univ x)).elim
        · rw [one_apply, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hxz : x = z
          · subst hxz; simp [Udiag, D, hxy]
          · simp [Udiag, D, hxz]
      have hDW_sq : (D * W) ^ 2 = 1 := by
        ext x y
        by_cases hxy : x = y
        · subst hxy
          rw [sq, mul_apply_diag, one_apply, if_pos rfl]
          simp only [D, W, Udiag, diagonal_mul_apply, mul_apply_diag, diagonal_apply, if_pos rfl]
          rcases hU x with h1 | hm1
          · split_ifs <;> simp [h1]
          · split_ifs <;> simp [hm1]
        · rw [sq, mul_apply, one_apply, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
          by_cases hle : x ≤ y
          · have hlt : x < y := lt_of_le_of_ne hle hxy
            have hrx : r x = 0 := by have := hr hlt; have := hbound y; omega
            have hry : r y = 1 := by have := hr hlt; have := hbound y; omega
            have hcov : x ⋖ y := ⟨hlt, fun z hxz hzy ↦ by
              have := hr hxz; have := hr hzy; omega⟩
            rw [← mul_apply, mul_apply_covBy (D * W) (D * W) hcov]
            simp only [D, W, Udiag, diagonal_mul_apply, diagonal_apply, if_pos rfl,
              hrx, hry]
            have hUxx : U x x * U x x = 1 := by
              rcases hU x with h1 | hm1
              · simp [h1]
              · simp [hm1]
            have hUyy : U y y * U y y = 1 := by
              rcases hU y with h1 | hm1
              · simp [h1]
              · simp [hm1]
            simp only [show (0 : ℕ) < 1 by decide, ite_true, show ¬ (1 : ℕ) < 1 by decide,
              ite_false, hUxx, hUyy]
            ring
          · refine Finset.sum_eq_zero fun z _ ↦ ?_
            by_cases hxz : x ≤ z
            · have hzy : ¬ z ≤ y := fun h ↦ hle (hxz.trans h)
              rw [(D * W).apply_eq_zero_of_not_le hzy, mul_zero]
            · rw [(D * W).apply_eq_zero_of_not_le hxz, zero_mul]
      refine ⟨[Udiag * D, D * W], rfl, ?_, ?_⟩
      · intro A hA
        rcases List.mem_cons.mp hA with rfl | hA
        · exact hUD_sq
        · rw [List.mem_singleton.mp hA]; exact hDW_sq
      · simp only [List.prod_cons, List.prod_nil, mul_one]
        ext x y
        simp only [W, Udiag, D, mul_apply]
        calc U x y
            = (U x x * U x x) * U x y := by
                rcases hU x with h1 | hm1
                · simp [h1]
                · simp [hm1]
          _ = U x x * (if r x < 1 then (1 : K) else -1) *
                ((if r x < 1 then (1 : K) else -1) * (U x x * U x y)) := by
                split_ifs <;> ring
          _ = ∑ z : P, (Udiag * D) x z * (D * (Udiag * U)) z y := by
                rw [Finset.sum_eq_single x]
                · simp [Udiag, D]
                · intro z _ hzx; simp [Udiag, D, hzx.symm]
                · intro hx; exact (hx (Finset.mem_univ x)).elim
    · have hh3 : 3 ≤ h := by omega
      let m := (h + 1) / 2
      have hm_ge2 : 2 ≤ m := by omega
      have hm_lt : m < h := by omega
      have hm_clog : Nat.clog 2 m ≤ Nat.clog 2 h - 1 := by
        have h1 : 1 ≤ Nat.clog 2 h := Nat.clog_pos (b := 2) (by decide) (by omega)
        rw [Nat.clog_le_iff_le_pow (by decide)]
        have hpow : h ≤ 2 ^ Nat.clog 2 h := Nat.le_pow_clog (b := 2) (by decide) h
        have h2pow : 2 ^ Nat.clog 2 h = 2 * 2 ^ (Nat.clog 2 h - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
        omega
      have hsub_ge1 : 1 ≤ h - m := by omega
      have hsub_lt : h - m < h := by omega
      let P₀ := {x : P // r x < m}
      let P₁ := {x : P // m ≤ r x}
      let U₀ : IncidenceAlgebra K P₀ := restrictIncidence U
      let U₁ : IncidenceAlgebra K P₁ := restrictIncidence U
      have hL₀ : IsProdInvolutions U₀ (2 * (Nat.clog 2 h - 1)) := by
        have hih : IsProdInvolutions U₀ (2 * Nat.clog 2 m) :=
          isProdInvolutions_of_rank_bound m hm_ge2 (P := P₀) (K := K) (fun x : P₀ ↦ r x.1) (fun {x y : P₀} hxy ↦ hr hxy)
            (fun x ↦ x.2) U₀ (fun x ↦ hU x.1)
        exact pad_isProdInvolutions hih (Nat.mul_le_mul_left 2 hm_clog)
      have hL₁ : IsProdInvolutions U₁ (2 * (Nat.clog 2 h - 1)) := by
        by_cases h1 : h - m = 1
        · have hanti : ∀ x y : P₁, ¬ x < y := by
            intro x y hxy
            have h1' := hr hxy
            have h2' := hbound y.1
            have hx' := x.2
            omega
          have h1inv := isProdInvolutions_one_of_antichain hanti (U := U₁)
            (fun x ↦ hU x.1)
          have hclog_ge2 : 2 ≤ Nat.clog 2 h := by
            by_contra hc
            have hlt : Nat.clog 2 h ≤ 1 := by omega
            have hpow := Nat.le_pow_clog (b := 2) (by decide) h
            have : 2 ^ Nat.clog 2 h ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hlt
            omega
          exact pad_isProdInvolutions h1inv (by omega)
        · have hsub_ge2 : 2 ≤ h - m := by omega
          have hsub_clog : Nat.clog 2 (h - m) ≤ Nat.clog 2 h - 1 :=
            le_trans (Nat.clog_mono_right 2 (by omega : h - m ≤ m)) hm_clog
          have hih : IsProdInvolutions U₁ (2 * Nat.clog 2 (h - m)) :=
            isProdInvolutions_of_rank_bound (h - m) hsub_ge2 (P := P₁) (K := K) (fun x : P₁ ↦ r x.1 - m)
              (fun {x y : P₁} hxy ↦ by have := hr hxy; have := x.2; omega)
              (fun x ↦ by have := hbound x.1; have := x.2; omega)
              U₁ (fun x ↦ hU x.1)
          exact pad_isProdInvolutions hih (Nat.mul_le_mul_left 2 hsub_clog)
      rcases hL₀ with ⟨L₀, hlen₀, hinv₀, hprod₀⟩
      rcases hL₁ with ⟨L₁, hlen₁, hinv₁, hprod₁⟩
      let Ldiag := List.zipWith (blockDiag r m) L₀ L₁
      have hLdiag_inv : ∀ A ∈ Ldiag, A ^ 2 = 1 := by
        intro A hA
        rw [List.mem_iff_getElem] at hA
        rcases hA with ⟨i, hi, rfl⟩
        simp only [Ldiag, List.length_zipWith] at hi
        rw [List.getElem_zipWith, sq, ← blockDiag_mul r m]
        have hi₀ : L₀[i] ^ 2 = 1 := hinv₀ _ (List.getElem_mem _)
        have hi₁ : L₁[i] ^ 2 = 1 := hinv₁ _ (List.getElem_mem _)
        rw [← sq, ← sq, hi₀, hi₁, blockDiag_one]
      let Udiag : IncidenceAlgebra K P := Ldiag.prod
      let UdiagInv : IncidenceAlgebra K P := Ldiag.reverse.prod
      have hUdiag_eq : Udiag = blockDiag r m U₀ U₁ := by
        dsimp only [Udiag]
        rw [← list_prod_blockDiag r m L₀ L₁ (hlen₀.trans hlen₁.symm), hprod₀, hprod₁]
      let D : IncidenceAlgebra K P := diagonal (fun x ↦ if r x < m then (1 : K) else -1)
      let W : IncidenceAlgebra K P := UdiagInv * U
      have hW_block : ∀ x y : P, (r x < m ↔ r y < m) → W x y = (1 : IncidenceAlgebra K P) x y := by
        intro x y hsame
        have hdiag_inv_eq : ∀ z w : P,
            ∑ u : P, UdiagInv z u * Udiag u w = (1 : IncidenceAlgebra K P) z w := by
          intro z w
          have := list_prod_reverse_mul Ldiag hLdiag_inv
          exact congrFun (congrFun (congrArg IncidenceAlgebra.toFun this) z) w
        have hinv_block : ∀ z w : P, ¬ (r z < m ↔ r w < m) → UdiagInv z w = 0 := by
          have hblock_prod : ∀ (L : List (IncidenceAlgebra K P)),
              (∀ A ∈ L, ∀ z w : P, ¬ (r z < m ↔ r w < m) → A z w = 0) →
              ∀ z w : P, ¬ (r z < m ↔ r w < m) → L.prod z w = 0 := by
            intro L hL z w hzw
            induction L generalizing z w with
            | nil => simp [one_apply]; rintro rfl; exact hzw Iff.rfl
            | cons A t ih =>
              rw [List.prod_cons, mul_apply]
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              by_cases hzu : r z < m ↔ r u < m
              · have huw : ¬ (r u < m ↔ r w < m) := fun h ↦ hzw (hzu.trans h)
                rw [ih (fun B hB ↦ hL B (List.mem_cons_of_mem _ hB)) u w huw, mul_zero]
              · rw [hL A List.mem_cons_self z u hzu, zero_mul]
          refine hblock_prod Ldiag.reverse fun A hA z w hzw ↦ ?_
          rw [List.mem_reverse, List.mem_iff_getElem] at hA
          rcases hA with ⟨i, hi, rfl⟩
          simp only [Ldiag, List.getElem_zipWith, blockDiag]
          split_ifs with hz hw hw'
          · exact (hzw ⟨fun _ ↦ hw, fun _ ↦ hz⟩).elim
          · rfl
          · exact (hzw ⟨fun h ↦ (hz h).elim, fun h ↦ (not_le_of_gt h hw').elim⟩).elim
          · rfl
        simp only [W, mul_apply]
        by_cases hle : x ≤ y
        · have hsame_u : ∀ u : P, UdiagInv x u * U u y = UdiagInv x u * Udiag u y := by
            intro u
            by_cases hxu : r x < m ↔ r u < m
            · have huy : r u < m ↔ r y < m := hxu.symm.trans hsame
              congr 1
              rw [hUdiag_eq]
              by_cases hu : r u < m <;> by_cases hy : r y < m
              · simp [blockDiag, U₀, restrictIncidence, hu, hy]
              · exact (hy (huy.mp hu)).elim
              · exact (hu (huy.mpr hy)).elim
              · simp [blockDiag, U₁, restrictIncidence, hu, hy, not_lt.mp hu, not_lt.mp hy]
            · rw [hinv_block x u hxu, zero_mul, zero_mul]
          simp_rw [hsame_u]
          exact hdiag_inv_eq x y
        · rw [one_apply, ite_eq_right_iff.mpr (fun heq ↦ (hle (le_of_eq heq)).elim)]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          by_cases hxu : x ≤ u
          · have huy : ¬ u ≤ y := fun h ↦ hle (hxu.trans h)
            rw [U.apply_eq_zero_of_not_le huy, mul_zero]
          · rw [UdiagInv.apply_eq_zero_of_not_le hxu, zero_mul]
      have hDW_sq : (D * W) ^ 2 = 1 := by
        ext x y
        rw [sq, mul_apply]
        by_cases hxy : x = y
        · subst hxy
          rw [one_apply, if_pos rfl, ← mul_apply, mul_apply_diag]
          simp only [D, diagonal_mul_apply, diagonal_apply, if_pos rfl, hW_block x x Iff.rfl,
            one_apply, if_pos rfl, mul_one]
          split_ifs <;> ring
        · rw [one_apply, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
          by_cases hsame : r x < m ↔ r y < m
          · refine Finset.sum_eq_zero fun z _ ↦ ?_
            simp only [D, diagonal_mul_apply]
            by_cases hxz : r x < m ↔ r z < m
            · by_cases hxz_eq : x = z
              · subst hxz_eq
                have hWzy := hW_block x y hsame
                simp only [hWzy, one_apply, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim), mul_zero]
              · have hWxz := hW_block x z hxz
                simp only [hWxz, one_apply, ite_eq_right_iff.mpr (fun h ↦ (hxz_eq h).elim),
                  mul_zero, zero_mul]
            · by_cases hxz_le : x ≤ z
              · by_cases hzy_le : z ≤ y
                · exfalso
                  have h1 := hxz_le.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hr h).le)
                  have h2 := hzy_le.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hr h).le)
                  omega
                · rw [W.apply_eq_zero_of_not_le hzy_le, mul_zero, mul_zero]
              · rw [W.apply_eq_zero_of_not_le hxz_le, mul_zero, zero_mul]
          · have hsum_split : ∀ z : P, (D * W) x z * (D * W) z y =
                (if z = x then (D * W) x x * (D * W) x y else 0) +
                (if z = y then (D * W) x y * (D * W) y y else 0) := by
              intro z
              by_cases hzx : z = x <;> by_cases hzy : z = y
              · exact (hxy (hzx.symm.trans hzy)).elim
              · subst hzx; simp [hxy]
              · subst hzy; simp [Ne.symm hxy]
              · simp only [hzx, hzy, ite_false, add_zero]
                dsimp only [D]
                rw [diagonal_mul_apply, diagonal_mul_apply]
                by_cases hxz_same : r x < m ↔ r z < m
                · have hWxz := hW_block x z hxz_same
                  have hne : x ≠ z := fun h ↦ hzx h.symm
                  rw [hWxz, one_apply, if_neg hne, mul_zero, zero_mul]
                · have hzy_same : r z < m ↔ r y < m := by
                    by_cases hrx : r x < m <;> by_cases hry : r y < m <;>
                      by_cases hrz : r z < m
                    · exact ⟨fun _ ↦ hry, fun _ ↦ hrz⟩
                    · exact (hsame ⟨fun _ ↦ hry, fun _ ↦ hrx⟩).elim
                    · exact (hxz_same ⟨fun _ ↦ hrz, fun _ ↦ hrx⟩).elim
                    · exact ⟨fun h ↦ (hrz h).elim, fun h ↦ (hry h).elim⟩
                    · exact ⟨fun _ ↦ hry, fun _ ↦ hrz⟩
                    · exact (hxz_same ⟨fun h ↦ (hrx h).elim, fun h ↦ (hrz h).elim⟩).elim
                    · exact (hsame ⟨fun h ↦ (hrx h).elim, fun h ↦ (hry h).elim⟩).elim
                    · exact ⟨fun h ↦ (hrz h).elim, fun h ↦ (hry h).elim⟩
                  have hWzy := hW_block z y hzy_same
                  rw [hWzy, one_apply, if_neg hzy, mul_zero, mul_zero]
            rw [Finset.sum_congr rfl fun z _ ↦ hsum_split z, Finset.sum_add_distrib]
            rw [Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x)]
            rw [Finset.sum_ite_eq' Finset.univ y, if_pos (Finset.mem_univ y)]
            have hWxx : W x x = 1 := by simpa using hW_block x x Iff.rfl
            have hWyy : W y y = 1 := by simpa using hW_block y y Iff.rfl
            dsimp only [D]
            rw [diagonal_mul_apply, diagonal_mul_apply, diagonal_mul_apply, hWxx, hWyy, mul_one, mul_one]
            by_cases hrx : r x < m
            · have hry' : ¬ r y < m := fun h ↦ hsame ⟨fun _ ↦ h, fun _ ↦ hrx⟩
              simp only [hrx, ite_true, hry', ite_false]
              ring
            · have hry' : r y < m := by
                by_contra h; exact hsame ⟨fun hx ↦ (hrx hx).elim, fun hy ↦ (h hy).elim⟩
              simp only [hrx, ite_false, hry', ite_true]
              ring
      have hD_sq : D ^ 2 = 1 := by
        ext x y
        rw [sq, mul_apply]
        by_cases hxy : x = y
        · subst hxy
          rw [Finset.sum_eq_single x]
          · simp only [D, diagonal_apply, ite_true, one_apply]; split_ifs <;> ring
          · intro z _ hzx; simp [D, hzx]
          · intro hx; exact (hx (Finset.mem_univ x)).elim
        · rw [one_apply, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hxz : x = z
          · subst hxz; simp [Udiag, D, hxy]
          · simp [D, hxz]
      have hlen_total : (Ldiag ++ [D, D * W]).length = 2 * Nat.clog 2 h := by
        have hclog_ge1 : 1 ≤ Nat.clog 2 h := Nat.clog_pos (b := 2) (by decide) (by omega)
        simp only [List.length_append, List.length_cons, List.length_nil, Ldiag,
          List.length_zipWith, hlen₀, hlen₁, min_self]
        omega
      refine ⟨Ldiag ++ [D, D * W], hlen_total, ?_, ?_⟩
      · intro A hA
        rcases List.mem_append.mp hA with hA | hA
        · exact hLdiag_inv A hA
        · rcases List.mem_cons.mp hA with rfl | hA
          · exact hD_sq
          · rw [List.mem_singleton.mp hA]; exact hDW_sq
      · rw [List.prod_append, List.prod_cons, List.prod_singleton]
        calc U = 1 * U := (one_mul U).symm
          _ = (Udiag * UdiagInv) * U := by
                have hrev := list_prod_mul_reverse Ldiag hLdiag_inv
                dsimp only [Udiag, UdiagInv]; rw [hrev]
          _ = Udiag * (D * (D * W)) := by
                have hDD : D * D = 1 := by rw [← sq, hD_sq]
                simp only [W, mul_assoc, ← mul_assoc D D, hDD, one_mul]
termination_by h

end HeightUpperBound

/-! ### 4. Theorem 3: Interval-Order Shift Poset Explicit Unboundedness -/

/-- The interval-order Shift Poset `P_n = { (a, b) ∈ Fin n × Fin n | a < b }`,
ordered by `(a, b) < (c, d) ↔ b ≤ c`. -/
@[ext]
structure ShiftPoset (n : ℕ) where
  fst : Fin n
  snd : Fin n
  lt : fst < snd
  deriving DecidableEq

instance (n : ℕ) : Fintype (ShiftPoset n) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.1 < p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨(p.fst, p.snd), p.lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

instance (n : ℕ) : PartialOrder (ShiftPoset n) where
  le p q := p = q ∨ p.snd ≤ q.fst
  le_refl p := Or.inl rfl
  le_trans p q r hpq hqr := by
    rcases hpq with rfl | hpq
    · exact hqr
    · rcases hqr with rfl | hqr
      · exact Or.inr hpq
      · exact Or.inr (hpq.trans (q.lt.le.trans hqr))
  le_antisymm p q hpq hqp := by
    rcases hpq with rfl | hpq
    · rfl
    · rcases hqp with rfl | hqp
      · rfl
      · exfalso
        have h1 : p.fst.1 < p.snd.1 := p.lt
        have h2 : q.fst.1 < q.snd.1 := q.lt
        have h3 : p.snd.1 ≤ q.fst.1 := hpq
        have h4 : q.snd.1 ≤ p.fst.1 := hqp
        omega

instance (n : ℕ) : DecidableRel (· ≤ · : ShiftPoset n → ShiftPoset n → Prop) :=
  fun p q ↦ inferInstanceAs (Decidable (p = q ∨ p.snd ≤ q.fst))

theorem shiftPoset_lt_iff {n : ℕ} (p q : ShiftPoset n) : p < q ↔ p.snd ≤ q.fst := by
  constructor
  · intro hpq
    rcases hpq.le with rfl | h
    · exact (lt_irrefl p hpq).elim
    · exact h
  · intro h
    refine lt_of_le_of_ne (Or.inr h) ?_
    rintro rfl
    exact (not_le_of_gt p.lt) h

theorem shiftPoset_covBy_iff {n : ℕ} (p q : ShiftPoset n) : p ⋖ q ↔ p.snd = q.fst := by
  constructor
  · intro hcov
    have hle := (shiftPoset_lt_iff p q).mp hcov.1
    by_contra hne
    have hlt : p.snd < q.fst := lt_of_le_of_ne hle hne
    let z : ShiftPoset n := ⟨p.snd, q.fst, hlt⟩
    exact hcov.2 ((shiftPoset_lt_iff p z).mpr le_rfl) ((shiftPoset_lt_iff z q).mpr le_rfl)
  · intro heq
    refine ⟨(shiftPoset_lt_iff p q).mpr heq.le, fun z hpz hzq ↦ ?_⟩
    have h1 := (shiftPoset_lt_iff p z).mp hpz
    have h2 := (shiftPoset_lt_iff z q).mp hzq
    have h3 : z.fst < z.snd := z.lt
    omega

/-- **Erdős–Hajnal Subset-Injection Lower Bound on `Sh₂(n)`**:
Any proper `C`-coloring of `H(ShiftPoset n)` forces `n ≤ 2 ^ Fintype.card C`. -/
theorem shiftPoset_hasse_coloring_bound {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (col : (SimpleGraph.hasse (ShiftPoset n)).Coloring C) :
    n ≤ 2 ^ Fintype.card C := by
  let S : Fin n → Finset C := fun b ↦
    Finset.univ.filter fun c ↦ ∃ (a : Fin n) (h : a < b), col ⟨a, b, h⟩ = c
  have hS_inj : Function.Injective S := by
    intro b₁ b₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · let p : ShiftPoset n := ⟨b₁, b₂, hlt⟩
      have hmem₂ : col p ∈ S b₂ := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b₁, hlt, rfl⟩
      rw [← heq] at hmem₂
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₂
      rcases hmem₂ with ⟨a, ha, hcol⟩
      have hadj : (SimpleGraph.hasse (ShiftPoset n)).Adj ⟨a, b₁, ha⟩ p :=
        SimpleGraph.hasse_adj.mpr (Or.inl ((shiftPoset_covBy_iff ⟨a, b₁, ha⟩ p).mpr rfl))
      exact col.valid hadj hcol
    · let p : ShiftPoset n := ⟨b₂, b₁, hlt⟩
      have hmem₁ : col p ∈ S b₁ := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b₂, hlt, rfl⟩
      rw [heq] at hmem₁
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₁
      rcases hmem₁ with ⟨a, ha, hcol⟩
      have hadj : (SimpleGraph.hasse (ShiftPoset n)).Adj ⟨a, b₂, ha⟩ p :=
        SimpleGraph.hasse_adj.mpr (Or.inl ((shiftPoset_covBy_iff ⟨a, b₂, ha⟩ p).mpr rfl))
      exact col.valid hadj hcol
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Fintype.card (Finset C) := Fintype.card_le_of_injective S hS_inj
    _ = 2 ^ Fintype.card C := Fintype.card_finset

/-- **Theorem 3 (Explicit Unboundedness of Involution Width on `ShiftPoset`)**:
For every `m : ℕ` and field `K` with `(2 : K) ≠ 0`, `zeta K (ShiftPoset (2 ^ (2 ^ m) + 1))`
cannot be written as a product of `m + 1` or fewer involutions. -/
theorem shiftPoset_zeta_involution_lower_bound {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (m k : ℕ) (hk : IsProdInvolutions (zeta K (ShiftPoset (2 ^ (2 ^ m) + 1))) k) :
    m + 2 ≤ k := by
  let n := 2 ^ (2 ^ m) + 1
  have hn3 : 3 ≤ n := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow (n := m)
    have : 2 ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (n := 2) (by decide) this
    omega
  let p0 : ShiftPoset n := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩
  let p1 : ShiftPoset n := ⟨⟨1, by omega⟩, ⟨2, by omega⟩, Fin.mk_lt_mk.mpr Nat.one_lt_two⟩
  have hcov : p0 ⋖ p1 := (shiftPoset_covBy_iff p0 p1).mpr rfl
  obtain ⟨hk1, hcol⟩ := hasse_colorable_of_zeta_isProdInvolutions h2 ⟨p0, p1, hcov⟩ hk
  rcases hcol with ⟨c⟩
  have hbound := shiftPoset_hasse_coloring_bound c
  rw [Fintype.card_fin] at hbound
  by_contra hlt
  have hkm : k - 1 ≤ m := by omega
  have hpow1 : 2 ^ (k - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hkm
  have hpow2 : 2 ^ (2 ^ (k - 1)) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) hpow1
  omega

theorem shiftPoset_zeta_not_isProdInvolutionsLe {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (m : ℕ) :
    ¬ IsProdInvolutionsLe (zeta K (ShiftPoset (2 ^ (2 ^ m) + 1))) (m + 1) := by
  rintro ⟨k, hk, hprod⟩
  have := shiftPoset_zeta_involution_lower_bound h2 m k hprod
  omega

/-! ### 5. Theorem 4: Bidirectional Sharp Separation (Involution vs. Coninvolutory Width) -/

section ConinvolutorySeparation

section ConjDef

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- Entrywise complex conjugation on `IncidenceAlgebra ℂ P`. -/
def conj (f : IncidenceAlgebra ℂ P) : IncidenceAlgebra ℂ P where
  toFun a b := star (f a b)
  eq_zero_of_not_le' hab := by rw [f.apply_eq_zero_of_not_le hab, star_zero]

@[simp]
theorem conj_apply (f : IncidenceAlgebra ℂ P) (a b : P) :
    conj f a b = star (f a b) := rfl

@[simp]
theorem conj_one : conj (1 : IncidenceAlgebra ℂ P) = 1 := by
  ext a b; simp [one_apply]

@[simp]
theorem conj_conj (f : IncidenceAlgebra ℂ P) : conj (conj f) = f := by
  ext a b; simp

theorem conj_mul (f g : IncidenceAlgebra ℂ P) : conj (f * g) = conj f * conj g := by
  ext a b
  simp only [conj_apply, mul_apply, Complex.star_def, map_sum, map_mul]

/-- `g ∈ I(P, ℂ)` is coninvolutory iff `g * conj g = 1`. -/
def IsConinvolutory (g : IncidenceAlgebra ℂ P) : Prop :=
  g * conj g = 1

/-- `f` is a product of `k` coninvolutory elements in `I(P, ℂ)`. -/
def IsProdConinvolutory (f : IncidenceAlgebra ℂ P) (k : ℕ) : Prop :=
  ∃ L : List (IncidenceAlgebra ℂ P), L.length = k ∧ (∀ A ∈ L, IsConinvolutory A) ∧ f = L.prod

/-- `f` is a product of at most `k` coninvolutory elements in `I(P, ℂ)`. -/
def IsProdConinvolutoryLe (f : IncidenceAlgebra ℂ P) (k : ℕ) : Prop :=
  ∃ m ≤ k, IsProdConinvolutory f m

theorem isConinvolutory_diagonal {d : P → ℂ} (hd : ∀ x, d x * star (d x) = 1) :
    IsConinvolutory (diagonal d) := by
  rw [IsConinvolutory]
  ext x y
  rw [mul_apply, one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, Finset.sum_eq_single x]
    · simpa using hd x
    · intro z _ hzx; simp [hzx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : x = z
    · subst hxz; simp [hxy]
    · simp [hxz]

end ConjDef

section UpperBoundThree

private def strictInterval {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] (a b : P) : Finset P :=
  Finset.univ.filter (fun z ↦ (a ≤ z ∧ ¬ z ≤ a) ∧ z ≤ b)

private theorem mem_strictInterval {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] {a b z : P} :
    z ∈ strictInterval a b ↔ a < z ∧ z ≤ b := by
  simp only [strictInterval, Finset.mem_filter, Finset.mem_univ, true_and, lt_iff_le_not_ge]

private theorem strictInterval_card_lt {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] {a b z : P} (haz : a < z) (hzb : z ≤ b) :
    (strictInterval z b).card < (strictInterval a b).card := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro w hw
    rw [mem_strictInterval] at hw ⊢
    exact ⟨haz.trans hw.1, hw.2⟩
  · intro hsub
    have hz_mem : z ∈ strictInterval a b := mem_strictInterval.mpr ⟨haz, hzb⟩
    have hz_mem' := mem_strictInterval.mp (hsub hz_mem)
    exact lt_irrefl z hz_mem'.1

noncomputable def invOfDiagOneFun {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (Q : IncidenceAlgebra ℂ P) (a b : P) : ℂ :=
  if h : a ≤ b then
    if heq : a = b then 1
    else
      - ∑ z ∈ (strictInterval a b).attach, Q a z.1 * invOfDiagOneFun Q z.1 b
  else 0
termination_by (strictInterval a b).card
decreasing_by
  have hz := mem_strictInterval.mp z.2
  exact strictInterval_card_lt hz.1 hz.2

private noncomputable def invOfDiagOne {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (Q : IncidenceAlgebra ℂ P) : IncidenceAlgebra ℂ P where
  toFun := invOfDiagOneFun Q
  eq_zero_of_not_le' {a b} hab := by
    change invOfDiagOneFun Q a b = 0
    unfold invOfDiagOneFun
    simp [hab]

private theorem invOfDiagOne_diag {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (Q : IncidenceAlgebra ℂ P) (a : P) :
    invOfDiagOne Q a a = 1 := by
  change invOfDiagOneFun Q a a = 1
  unfold invOfDiagOneFun
  simp

private theorem mul_invOfDiagOne {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (Q : IncidenceAlgebra ℂ P) (hQ : ∀ x, Q x x = 1) :
    Q * invOfDiagOne Q = 1 := by
  ext a b
  rw [mul_apply, one_apply]
  by_cases hab : a ≤ b
  · by_cases heq : a = b
    · subst heq
      rw [if_pos rfl, ← mul_apply, mul_apply_diag, hQ a, invOfDiagOne_diag, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
      have hsplit : ∑ z : P, Q a z * invOfDiagOne Q z b =
          Q a a * invOfDiagOne Q a b + ∑ z ∈ strictInterval a b, Q a z * invOfDiagOne Q z b := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z ↦ z = a)]
        have h1 : ∑ z ∈ Finset.univ.filter (fun z ↦ z = a), Q a z * invOfDiagOne Q z b =
            Q a a * invOfDiagOne Q a b := by
          rw [Finset.sum_eq_single a]
          · intro z hz hza
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            exact (hza hz).elim
          · intro ha; exfalso; apply ha; simp
        have h2 : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ z = a), Q a z * invOfDiagOne Q z b =
            ∑ z ∈ strictInterval a b, Q a z * invOfDiagOne Q z b := by
          refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)).symm
          · intro z hz
            rw [mem_strictInterval] at hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ne_of_gt hz.1
          · intro z hz
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              mem_strictInterval, not_and] at hz
            by_cases haz : a ≤ z
            · have hlt : a < z := lt_of_le_of_ne haz (Ne.symm hz.1)
              have hzb : ¬ z ≤ b := hz.2 hlt
              rw [(invOfDiagOne Q).apply_eq_zero_of_not_le hzb, mul_zero]
            · rw [Q.apply_eq_zero_of_not_le haz, zero_mul]
        rw [h1, h2]
      rw [hsplit, hQ a, one_mul]
      change invOfDiagOneFun Q a b + ∑ z ∈ strictInterval a b, Q a z * invOfDiagOneFun Q z b = 0
      conv_lhs => lhs; unfold invOfDiagOneFun
      rw [dif_pos hab, dif_neg heq, Finset.sum_attach (strictInterval a b) (fun z ↦ Q a z * invOfDiagOneFun Q z b)]
      ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hab (le_of_eq h)).elim)]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases haz : a ≤ z
    · rw [(invOfDiagOne Q).apply_eq_zero_of_not_le (fun h ↦ hab (haz.trans h)), mul_zero]
    · rw [Q.apply_eq_zero_of_not_le haz, zero_mul]

private theorem invOfDiagOne_mul {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (Q : IncidenceAlgebra ℂ P) (hQ : ∀ x, Q x x = 1) :
    invOfDiagOne Q * Q = 1 := by
  let R := invOfDiagOne (invOfDiagOne Q)
  have h1 : invOfDiagOne Q * R = 1 := mul_invOfDiagOne (invOfDiagOne Q) (invOfDiagOne_diag Q)
  have h2 : Q * invOfDiagOne Q = 1 := mul_invOfDiagOne Q hQ
  calc invOfDiagOne Q * Q
      = invOfDiagOne Q * (Q * 1) := by rw [mul_one]
    _ = invOfDiagOne Q * (Q * (invOfDiagOne Q * R)) := by rw [h1]
    _ = invOfDiagOne Q * ((Q * invOfDiagOne Q) * R) := by simp only [mul_assoc]
    _ = invOfDiagOne Q * R := by rw [h2, one_mul]
    _ = 1 := h1

noncomputable def diagQFun {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (M : IncidenceAlgebra ℂ P) (a b : P) : ℂ :=
  if h : a ≤ b then
    if heq : a = b then 1
    else
      (M b b - M a a)⁻¹ *
        (M a b + ∑ z ∈ (strictInterval a b).attach,
          if z.1 = b then 0 else M a z.1 * diagQFun M z.1 b)
  else 0
termination_by (strictInterval a b).card
decreasing_by
  have hz := mem_strictInterval.mp z.2
  exact strictInterval_card_lt hz.1 hz.2

private noncomputable def diagQ {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (M : IncidenceAlgebra ℂ P) : IncidenceAlgebra ℂ P where
  toFun := diagQFun M
  eq_zero_of_not_le' {a b} hab := by
    change diagQFun M a b = 0
    unfold diagQFun
    simp [hab]

private theorem diagQ_diag {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (M : IncidenceAlgebra ℂ P) (a : P) :
    diagQ M a a = 1 := by
  change diagQFun M a a = 1
  unfold diagQFun
  simp

private theorem mul_diagQ_eq_diagQ_mul {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (M : IncidenceAlgebra ℂ P)
    (hinj : Function.Injective (fun x ↦ M x x)) :
    M * diagQ M = diagQ M * diagonal (fun x ↦ M x x) := by
  ext a b
  rw [mul_diagonal_apply, mul_apply]
  by_cases hab : a ≤ b
  · by_cases heq : a = b
    · subst heq
      rw [← mul_apply, mul_apply_diag, diagQ_diag, mul_one, one_mul]
    · have hne : M b b - M a a ≠ 0 := sub_ne_zero.mpr (fun h ↦ heq (hinj h.symm))
      have hsplit : ∑ z : P, M a z * diagQ M z b =
          M a a * diagQ M a b + M a b * diagQ M b b +
          ∑ z ∈ strictInterval a b, if z = b then 0 else M a z * diagQ M z b := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z ↦ z = a)]
        have ha_sum : ∑ z ∈ Finset.univ.filter (fun z ↦ z = a), M a z * diagQ M z b =
            M a a * diagQ M a b := by
          rw [Finset.sum_eq_single a]
          · intro z hz hza
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            exact (hza hz).elim
          · intro ha; exfalso; apply ha; simp
        have hrest : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ z = a), M a z * diagQ M z b =
            M a b * diagQ M b b +
            ∑ z ∈ strictInterval a b, if z = b then 0 else M a z * diagQ M z b := by
          have hb_mem : b ∈ strictInterval a b :=
            mem_strictInterval.mpr ⟨lt_of_le_of_ne hab heq, le_rfl⟩
          have hsub : strictInterval a b ⊆ Finset.univ.filter (fun z ↦ ¬ z = a) := by
            intro z hz
            rw [mem_strictInterval] at hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ne_of_gt hz.1
          rw [← Finset.sum_subset hsub]
          · rw [← Finset.add_sum_erase (strictInterval a b) (fun z ↦ M a z * diagQ M z b) hb_mem]
            congr 1
            rw [← Finset.sum_filter_add_sum_filter_not (strictInterval a b) (fun z ↦ z = b)]
            have hz1 : ∑ z ∈ (strictInterval a b).filter (fun z ↦ z = b),
                (if z = b then 0 else M a z * diagQ M z b) = 0 := by
              refine Finset.sum_eq_zero fun z hz ↦ ?_
              simp only [Finset.mem_filter] at hz
              simp [hz.2]
            have hz2 : ∑ z ∈ (strictInterval a b).filter (fun z ↦ ¬ z = b),
                (if z = b then 0 else M a z * diagQ M z b) =
                ∑ z ∈ (strictInterval a b).erase b, M a z * diagQ M z b := by
              rw [← Finset.filter_ne' (strictInterval a b) b]
              refine Finset.sum_congr rfl fun z hz ↦ ?_
              simp only [Finset.mem_filter] at hz
              simp [hz.2]
            rw [hz1, zero_add, hz2]
          · intro z hz hzn
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_strictInterval, not_and] at hz hzn
            by_cases haz : a ≤ z
            · by_cases hzb : z ≤ b
              · exact (hzn (lt_of_le_of_ne haz (fun h ↦ hz h.symm)) hzb).elim
              · rw [(diagQ M).apply_eq_zero_of_not_le hzb, mul_zero]
            · rw [M.apply_eq_zero_of_not_le haz, zero_mul]
        rw [ha_sum, hrest, add_assoc]
      rw [hsplit, diagQ_diag, mul_one]
      have hQab : diagQ M a b = (M b b - M a a)⁻¹ *
          (M a b + ∑ z ∈ strictInterval a b, if z = b then 0 else M a z * diagQ M z b) := by
        change diagQFun M a b = _
        conv_lhs => unfold diagQFun
        rw [dif_pos hab, dif_neg heq, Finset.sum_attach (strictInterval a b)
          (fun z ↦ if z = b then 0 else M a z * diagQFun M z b)]
        rfl
      have hmul : (M b b - M a a) * diagQ M a b =
          M a b + ∑ z ∈ strictInterval a b, if z = b then 0 else M a z * diagQ M z b := by
        rw [hQab, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      calc M a a * diagQ M a b + M a b + (∑ z ∈ strictInterval a b, if z = b then 0 else M a z * diagQ M z b)
          = (M a b + ∑ z ∈ strictInterval a b, if z = b then 0 else M a z * diagQ M z b) + M a a * diagQ M a b := by ring
        _ = (M b b - M a a) * diagQ M a b + M a a * diagQ M a b := by rw [hmul]
        _ = diagQ M a b * M b b := by ring
  · rw [(diagQ M).apply_eq_zero_of_not_le hab, zero_mul]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases haz : a ≤ z
    · rw [(diagQ M).apply_eq_zero_of_not_le (fun h ↦ hab (haz.trans h)), mul_zero]
    · rw [M.apply_eq_zero_of_not_le haz, zero_mul]

/-- Any `M ∈ I(P, ℂ)` with pairwise distinct unit-circle diagonal entries is a product of `2`
coninvolutory elements in `I(P, ℂ)`. -/
theorem isProdConinvolutory_two_of_unit_circle_diag_inj {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (M : IncidenceAlgebra ℂ P)
    (hnorm : ∀ x, M x x * star (M x x) = 1)
    (hinj : Function.Injective (fun x ↦ M x x)) :
    IsProdConinvolutory M 2 := by
  let Q := diagQ M
  let Qinv := invOfDiagOne Q
  let D := diagonal (fun x ↦ M x x)
  have hQ_diag : ∀ x, Q x x = 1 := diagQ_diag M
  have hQQinv : Q * Qinv = 1 := mul_invOfDiagOne Q hQ_diag
  have hQinvQ : Qinv * Q = 1 := invOfDiagOne_mul Q hQ_diag
  have hconj_QQinv : conj Q * conj Qinv = 1 := by
    rw [← conj_mul, hQQinv, conj_one]
  have hconj_QinvQ : conj Qinv * conj Q = 1 := by
    rw [← conj_mul, hQinvQ, conj_one]
  let A := Q * D * conj Qinv
  let B := conj Q * Qinv
  have hA : IsConinvolutory A := by
    rw [IsConinvolutory]
    have hD : D * conj D = 1 := isConinvolutory_diagonal hnorm
    calc (Q * D * conj Qinv) * conj (Q * D * conj Qinv)
        = Q * D * (conj Qinv * conj Q) * conj D * Qinv := by
            simp only [conj_mul, conj_conj, mul_assoc]
      _ = Q * (D * conj D) * Qinv := by
            rw [hconj_QinvQ]; simp only [mul_one, mul_assoc]
      _ = Q * Qinv := by rw [hD, mul_one]
      _ = 1 := hQQinv
  have hB : IsConinvolutory B := by
    rw [IsConinvolutory]
    calc (conj Q * Qinv) * conj (conj Q * Qinv)
        = conj Q * (Qinv * Q) * conj Qinv := by
            simp only [conj_mul, conj_conj, mul_assoc]
      _ = conj Q * conj Qinv := by rw [hQinvQ, mul_one]
      _ = 1 := hconj_QQinv
  have hM : M = A * B := by
    have hMQ : M * Q = Q * D := mul_diagQ_eq_diagQ_mul M hinj
    calc M = M * (Q * Qinv) := by rw [hQQinv, mul_one]
      _ = (M * Q) * Qinv := by rw [mul_assoc]
      _ = Q * D * Qinv := by rw [hMQ]
      _ = Q * D * (conj Qinv * conj Q) * Qinv := by
            rw [hconj_QinvQ, mul_one]
      _ = (Q * D * conj Qinv) * (conj Q * Qinv) := by
            simp only [mul_assoc]
  refine ⟨[A, B], rfl, ?_, ?_⟩
  · intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact hA
    · rw [List.mem_singleton.mp hX]; exact hB
  · simpa using hM

private noncomputable def cayley (t : ℚ) : ℂ :=
  (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))

private theorem cayley_denom_ne_zero (t : ℚ) : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.re h
  simp at him

private theorem cayley_mul_star (t : ℚ) : cayley t * star (cayley t) = 1 := by
  have hd : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := cayley_denom_ne_zero t
  have hd' : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.re h
    simp at him
  have hstar : star (cayley t) = (1 - Complex.I * (t : ℂ)) / (1 + Complex.I * (t : ℂ)) := by
    simp only [cayley, star_div₀, map_add, map_sub, map_one, map_mul, Complex.star_def,
      Complex.conj_I, map_ratCast]
    ring
  dsimp only [cayley] at hstar ⊢
  rw [hstar, div_mul_div_comm]
  rw [div_eq_one_iff_eq (mul_ne_zero hd hd')]
  ring

private theorem cayley_injective : Function.Injective cayley := by
  intro t₁ t₂ h
  have hd1 := cayley_denom_ne_zero t₁
  have hd2 := cayley_denom_ne_zero t₂
  simp only [cayley] at h
  rw [div_eq_div_iff hd1 hd2] at h
  have hdiff : (2 : ℂ) * Complex.I * ((t₁ : ℂ) - (t₂ : ℂ)) = 0 := by
    calc (2 : ℂ) * Complex.I * ((t₁ : ℂ) - (t₂ : ℂ))
        = (1 + Complex.I * (t₁ : ℂ)) * (1 - Complex.I * (t₂ : ℂ)) -
          (1 + Complex.I * (t₂ : ℂ)) * (1 - Complex.I * (t₁ : ℂ)) := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hdiff with h2I | hsub
  · exfalso; have := congrArg Complex.im h2I; simp at this
  · exact Rat.cast_injective (sub_eq_zero.mp hsub)

private theorem exists_unit_circle_diag_inj {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (U : IncidenceAlgebra ℂ P)
    (hU : ∀ x, U x x * star (U x x) = 1) :
    ∃ d : P → ℂ, (∀ x, d x * star (d x) = 1) ∧ Function.Injective (fun x ↦ star (d x) * U x x) := by
  have hfin : ∀ (S : Finset P), ∃ d : P → ℂ, (∀ x, d x * star (d x) = 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → star (d x) * U x x ≠ star (d y) * U y y := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 1, fun _ ↦ by simp, fun x hx ↦ by simp at hx⟩
    | @insert a S ha ih =>
      rcases ih with ⟨d, hd, hinj⟩
      let used : Finset ℂ := S.image (fun y ↦ star (d y) * U y y)
      have hcard : used.card ≤ S.card := Finset.card_image_le
      let candidates : Finset ℂ := (Finset.range (S.card + 1)).image (fun k : ℕ ↦ star (cayley k) * U a a)
      have hc_card : candidates.card = S.card + 1 := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range _
        · intro k₁ k₂ hk
          have hUa : U a a ≠ 0 := by
            intro h0; have := hU a; rw [h0, zero_mul] at this; exact one_ne_zero this.symm
          have hstar : star (cayley k₁) = star (cayley k₂) := mul_right_cancel₀ hUa hk
          exact Nat.cast_injective (cayley_injective (star_injective hstar))
      have hdiff : (candidates \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : candidates ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      rcases hdiff with ⟨w, hw⟩
      rw [Finset.mem_sdiff, Finset.mem_image] at hw
      rcases hw with ⟨⟨k, _, rfl⟩, hw_not⟩
      refine ⟨fun x ↦ if x = a then cayley k else d x, ?_, ?_⟩
      · intro x
        by_cases hxa : x = a
        · simpa [hxa] using cayley_mul_star k
        · simpa [hxa] using hd x
      · intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · simp only [ite_true, hxy.symm, ite_false]
          intro heq
          apply hw_not
          rw [heq]
          exact Finset.mem_image_of_mem _ hy
        · simp only [hxy, ite_false, ite_true]
          intro heq
          apply hw_not
          rw [← heq]
          exact Finset.mem_image_of_mem _ hx
        · simp only [ne_of_mem_of_not_mem hx ha, ne_of_mem_of_not_mem hy ha, ite_false]
          exact hinj x hx y hy hxy
  rcases hfin Finset.univ with ⟨d, hd, hinj⟩
  exact ⟨d, hd, fun x y h ↦ by by_contra hxy; exact hinj x (Finset.mem_univ x) y (Finset.mem_univ y) hxy h⟩

/-- **Theorem 4a (Universal Coninvolutory Upper Bound `≤ 3`)**:
For EVERY finite poset `P` and EVERY `U ∈ I(P, ℂ)` with unit-circle diagonal (`∀ x, U x x * star (U x x) = 1`),
`U` is a product of at most `3` coninvolutory elements in `IncidenceAlgebra ℂ P`. -/
theorem isProdConinvolutoryLe_three_of_unit_circle_diag {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (U : IncidenceAlgebra ℂ P)
    (hU : ∀ x, U x x * star (U x x) = 1) :
    IsProdConinvolutoryLe U 3 := by
  obtain ⟨d, hd, hinj⟩ := exists_unit_circle_diag_inj U hU
  let D := diagonal d
  let Dstar := diagonal (fun x ↦ star (d x))
  let M := Dstar * U
  have hD_con : IsConinvolutory D := isConinvolutory_diagonal hd
  have hDDstar : D * Dstar = 1 := by
    ext x y
    rw [mul_apply, one_apply]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, ← mul_apply, mul_apply_diag]; simpa [D, Dstar] using hd x
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hxz : x = z
      · subst hxz; simp [Dstar, hxy]
      · simp [D, hxz]
  have hM_norm : ∀ x, M x x * star (M x x) = 1 := by
    intro x
    simp only [M, Dstar, diagonal_mul_apply]
    calc (star (d x) * U x x) * star (star (d x) * U x x)
        = (d x * star (d x)) * (U x x * star (U x x)) := by
            simp only [star_mul, star_star]; ring
      _ = 1 := by rw [hd x, hU x, mul_one]
  have hM_inj : Function.Injective (fun x ↦ M x x) := by
    intro x y h
    simp only [M, Dstar, diagonal_mul_apply] at h
    exact hinj h
  obtain ⟨L, hlen, hL, hprod⟩ := isProdConinvolutory_two_of_unit_circle_diag_inj M hM_norm hM_inj
  refine ⟨3, le_rfl, D :: L, by simp [hlen], ?_, ?_⟩
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hD_con
    · exact hL A hA
  · rw [List.prod_cons, ← hprod]
    simp only [M, ← mul_assoc, hDDstar, one_mul]

/-- **Theorem 4b (Unbounded Separation `coninvWidth ≤ 3 < m + 2 ≤ invWidth` on `ShiftPoset`)**: -/
theorem shiftPoset_unbounded_separation (m : ℕ) :
    IsProdConinvolutoryLe (zeta ℂ (ShiftPoset (2 ^ (2 ^ m) + 1))) 3 ∧
    ¬ IsProdInvolutionsLe (zeta ℂ (ShiftPoset (2 ^ (2 ^ m) + 1))) (m + 1) :=
  ⟨isProdConinvolutoryLe_three_of_unit_circle_diag (zeta ℂ (ShiftPoset (2 ^ (2 ^ m) + 1)))
      (fun _ ↦ by simp),
   shiftPoset_zeta_not_isProdInvolutionsLe (by norm_num) m⟩

end UpperBoundThree

section CrownSeparation

/-- The 4-crown poset `K_{2,2}`: two minimal elements `bot false, bot true` below two maximal
elements `top false, top true`. -/
inductive Crown22 : Type
  | bot : Bool → Crown22
  | top : Bool → Crown22
  deriving DecidableEq

instance : Fintype Crown22 :=
  Fintype.ofEquiv (Bool ⊕ Bool)
    { toFun := fun x ↦ match x with | Sum.inl b => Crown22.bot b | Sum.inr b => Crown22.top b
      invFun := fun x ↦ match x with | Crown22.bot b => Sum.inl b | Crown22.top b => Sum.inr b
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

def crownLeBool : Crown22 → Crown22 → Bool
  | Crown22.bot i, Crown22.bot j => i == j
  | Crown22.bot _, Crown22.top _ => true
  | Crown22.top _, Crown22.bot _ => false
  | Crown22.top i, Crown22.top j => i == j

def crownLe (a b : Crown22) : Prop := crownLeBool a b = true

instance : PartialOrder Crown22 where
  le := crownLe
  le_refl a := by cases a <;> simp [crownLe, crownLeBool]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [crownLe, crownLeBool]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [crownLe, crownLeBool]

instance : DecidableRel (· ≤ · : Crown22 → Crown22 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (crownLeBool a b = true))

/-- Rank function `Crown22 → ℕ` bounded by `2`. -/
def crownRank : Crown22 → ℕ
  | Crown22.bot _ => 0
  | Crown22.top _ => 1

theorem crownRank_lt_of_lt {x y : Crown22} (h : x < y) : crownRank x < crownRank y := by
  have hle : crownLeBool x y = true := h.le
  have hne : x ≠ y := h.ne
  cases x <;> cases y <;> simp_all [crownLeBool, crownRank]

theorem crownRank_bound (x : Crown22) : crownRank x < 2 := by
  cases x <;> simp [crownRank]

/-- Explicit unitriangular element `uCrown ∈ I(K_{2,2}, ℂ)` with `(1, 1; 1, i)` on the
cross-edges, realizing `invWidth = 2 < 3 = coninvWidth`. -/
def uCrown : IncidenceAlgebra ℂ Crown22 where
  toFun a b :=
    if a = b then 1
    else match a, b with
      | Crown22.bot true, Crown22.top true => Complex.I
      | Crown22.bot _, Crown22.top _ => 1
      | _, _ => 0
  eq_zero_of_not_le' {a b} hab := by
    split_ifs with h
    · exact (hab (h ▸ le_rfl)).elim
    · cases a <;> cases b <;> simp_all [LE.le, crownLe, crownLeBool]

@[simp]
theorem uCrown_diag (x : Crown22) : uCrown x x = 1 := by simp [uCrown]

theorem uCrown_involution_width_eq_two :
    IsProdInvolutions uCrown 2 ∧ ¬ IsProdInvolutionsLe uCrown 1 := by
  refine ⟨?_, ?_⟩
  · have h2 := isProdInvolutions_of_rank_bound 2 (le_refl 2) crownRank crownRank_lt_of_lt
      crownRank_bound uCrown (fun x ↦ Or.inl (uCrown_diag x))
    simpa [show Nat.clog 2 2 = 1 by decide] using h2
  · rintro ⟨m, hm, L, rfl, hL, hprod⟩
    have hm01 : L.length = 0 ∨ L.length = 1 := by omega
    rcases hm01 with h0 | h1
    · rw [List.length_eq_zero_iff] at h0
      subst h0
      have h00 := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hprod)
        (Crown22.bot false)) (Crown22.top false)
      simp [uCrown] at h00
    · rw [List.length_eq_one_iff] at h1
      rcases h1 with ⟨A, rfl⟩
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      have hsq : uCrown ^ 2 = 1 := hprod ▸ hL A List.mem_cons_self
      have hval := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hsq)
        (Crown22.bot false)) (Crown22.top false)
      rw [sq, mul_apply, one_apply] at hval
      have hsum : (∑ z : Crown22, uCrown (Crown22.bot false) z * uCrown z (Crown22.top false)) = 2 := by
        have huniv : (Finset.univ : Finset Crown22) =
            {Crown22.bot false, Crown22.bot true, Crown22.top false, Crown22.top true} := by
          ext z; cases z with | bot b => cases b <;> simp | top b => cases b <;> simp
        rw [huniv]
        simp [uCrown]
        ring
      rw [hsum] at hval
      simp at hval

theorem uCrown_coninvolutory_width_eq_three :
    IsProdConinvolutoryLe uCrown 3 ∧ ¬ IsProdConinvolutoryLe uCrown 2 := by
  refine ⟨isProdConinvolutoryLe_three_of_unit_circle_diag uCrown (fun x ↦ by simp), ?_⟩
  rintro ⟨m, hm, L, rfl, hL, hprod⟩
  have hm012 : L.length = 0 ∨ L.length = 1 ∨ L.length = 2 := by omega
  rcases hm012 with h0 | h1 | h2
  · rw [List.length_eq_zero_iff] at h0
    subst h0
    have h00 := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hprod)
      (Crown22.bot false)) (Crown22.top false)
    simp [uCrown] at h00
  · rw [List.length_eq_one_iff] at h1
    rcases h1 with ⟨A, rfl⟩
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have hcon : uCrown * conj uCrown = 1 := hprod ▸ hL A List.mem_cons_self
    have hval := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hcon)
      (Crown22.bot false)) (Crown22.top false)
    rw [mul_apply, one_apply] at hval
    have hsum : (∑ z : Crown22, uCrown (Crown22.bot false) z * conj uCrown z (Crown22.top false)) = 2 := by
      have huniv : (Finset.univ : Finset Crown22) =
          {Crown22.bot false, Crown22.bot true, Crown22.top false, Crown22.top true} := by
        ext z; cases z with | bot b => cases b <;> simp | top b => cases b <;> simp
      rw [huniv]
      simp [uCrown]
      ring
    rw [hsum] at hval
    simp only [reduceCtorEq, ite_false] at hval
    norm_num at hval
  · rw [List.length_eq_two] at h2
    rcases h2 with ⟨A, B, rfl⟩
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have hA : A * conj A = 1 := hL A List.mem_cons_self
    have hB : B * conj B = 1 := hL B (List.mem_cons_of_mem _ List.mem_cons_self)
    have hdiag_eq : ∀ x : Crown22, B x x = star (A x x) := by
      intro x
      have h1 : A x x * B x x = 1 := by
        have hx := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hprod) x) x
        rw [mul_apply_diag, uCrown_diag] at hx
        exact hx.symm
      have h2' : A x x * star (A x x) = 1 := by
        have hx := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hA) x) x
        rw [mul_apply_diag, conj_apply, one_apply, if_pos rfl] at hx
        exact hx
      have hAne : A x x ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact one_ne_zero h1.symm
      exact mul_left_cancel₀ hAne (h1.trans h2'.symm)
    have hcov_rel : ∀ (i j : Bool),
        star (uCrown (Crown22.bot i) (Crown22.top j)) +
          uCrown (Crown22.bot i) (Crown22.top j) * star (A (Crown22.bot i) (Crown22.bot i)) *
            A (Crown22.top j) (Crown22.top j) = 0 := by
      intro i j
      let x : Crown22 := Crown22.bot i
      let y : Crown22 := Crown22.top j
      have hxy : x ⋖ y := ⟨lt_of_le_of_ne (by simp [x, y, LE.le, crownLe, crownLeBool]) (by simp [x, y]),
        fun z hxz hzy ↦ by
          have h1 : crownLeBool x z = true := hxz.le
          have h2 : crownLeBool z y = true := hzy.le
          have hne1 : x ≠ z := hxz.ne
          have hne2 : z ≠ y := hzy.ne
          cases z <;> simp_all [x, y, crownLeBool]⟩
      have hAB : A x x * B x y + A x y * B y y = uCrown x y := by
        have h := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hprod) x) y
        rw [mul_apply_covBy A B hxy] at h
        exact h.symm
      have hAA : A x x * star (A x y) + A x y * star (A y y) = 0 := by
        have h := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hA) x) y
        rw [mul_apply_covBy A (conj A) hxy, conj_apply, conj_apply, one_apply,
          ite_eq_right_iff.mpr (fun heq ↦ (hxy.ne heq).elim)] at h
        exact h
      have hBB : B x x * star (B x y) + B x y * star (B y y) = 0 := by
        have h := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hB) x) y
        rw [mul_apply_covBy B (conj B) hxy, conj_apply, conj_apply, one_apply,
          ite_eq_right_iff.mpr (fun heq ↦ (hxy.ne heq).elim)] at h
        exact h
      have hAA_norm : A x x * star (A x x) = 1 := by
        have h := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hA) x) x
        rw [mul_apply_diag, conj_apply, one_apply, if_pos rfl] at h
        exact h
      rw [hdiag_eq y] at hAB
      rw [hdiag_eq x, hdiag_eq y, star_star] at hBB
      let u := A x y * star (A y y)
      let v := A x x * B x y
      have huv : u + v = uCrown x y := by
        simp only [u, v]
        rw [← hAB]; ring
      have hu : star u + u * star (A x x) * A y y = 0 := by
        have h1 : star u = star (A x y) * A y y := by simp [u, star_mul, mul_comm]
        have h2' : star (A x x) * (A x x * star (A x y) + A x y * star (A y y)) * A y y = 0 := by
          rw [hAA]; ring
        calc star u + u * star (A x x) * A y y
            = (star (A x x) * A x x) * star (A x y) * A y y +
              A x y * star (A y y) * star (A x x) * A y y := by
                rw [mul_comm (star (A x x)) (A x x), hAA_norm, one_mul, h1]
          _ = star (A x x) * (A x x * star (A x y) + A x y * star (A y y)) * A y y := by ring
          _ = 0 := h2'
      have hv : star v + v * star (A x x) * A y y = 0 := by
        have h1 : star v = star (A x x) * star (B x y) := by dsimp only [v]; rw [star_mul, mul_comm]
        calc star v + v * star (A x x) * A y y
            = star (A x x) * star (B x y) + B x y * (A x x * star (A x x)) * A y y := by
                rw [h1]; dsimp only [v]; ring
          _ = star (A x x) * star (B x y) + B x y * A y y := by rw [hAA_norm, mul_one]
          _ = 0 := hBB
      calc star (uCrown x y) + uCrown x y * star (A x x) * A y y
          = (star u + u * star (A x x) * A y y) + (star v + v * star (A x x) * A y y) := by
              rw [← huv, star_add]; ring
        _ = 0 := by rw [hu, hv, add_zero]
    have h00 := hcov_rel false false
    have h01 := hcov_rel false true
    have h10 := hcov_rel true false
    have h11 := hcov_rel true true
    simp [uCrown, Complex.conj_I] at h00 h01 h10 h11
    simp only [← Complex.star_def] at h00 h01 h10 h11
    have e00 : star (A (Crown22.bot false) (Crown22.bot false)) *
        A (Crown22.top false) (Crown22.top false) = -1 := by
      calc star (A (Crown22.bot false) (Crown22.bot false)) *
            A (Crown22.top false) (Crown22.top false)
          = (1 + star (A (Crown22.bot false) (Crown22.bot false)) *
            A (Crown22.top false) (Crown22.top false)) - 1 := by ring
        _ = 0 - 1 := by rw [h00]
        _ = -1 := by ring
    have e01 : star (A (Crown22.bot false) (Crown22.bot false)) *
        A (Crown22.top true) (Crown22.top true) = -1 := by
      calc star (A (Crown22.bot false) (Crown22.bot false)) *
            A (Crown22.top true) (Crown22.top true)
          = (1 + star (A (Crown22.bot false) (Crown22.bot false)) *
            A (Crown22.top true) (Crown22.top true)) - 1 := by ring
        _ = 0 - 1 := by rw [h01]
        _ = -1 := by ring
    have e10 : star (A (Crown22.bot true) (Crown22.bot true)) *
        A (Crown22.top false) (Crown22.top false) = -1 := by
      calc star (A (Crown22.bot true) (Crown22.bot true)) *
            A (Crown22.top false) (Crown22.top false)
          = (1 + star (A (Crown22.bot true) (Crown22.bot true)) *
            A (Crown22.top false) (Crown22.top false)) - 1 := by ring
        _ = 0 - 1 := by rw [h10]
        _ = -1 := by ring
    have e11 : star (A (Crown22.bot true) (Crown22.bot true)) *
        A (Crown22.top true) (Crown22.top true) = 1 := by
      have h' : Complex.I * (star (A (Crown22.bot true) (Crown22.bot true)) *
          A (Crown22.top true) (Crown22.top true)) = Complex.I := by
        calc Complex.I * (star (A (Crown22.bot true) (Crown22.bot true)) *
              A (Crown22.top true) (Crown22.top true))
            = (-Complex.I + Complex.I * star (A (Crown22.bot true) (Crown22.bot true)) *
              A (Crown22.top true) (Crown22.top true)) + Complex.I := by ring
          _ = 0 + Complex.I := by
              have h11' : -Complex.I + Complex.I * (star (A (Crown22.bot true) (Crown22.bot true)) *
                  A (Crown22.top true) (Crown22.top true)) = 0 := by
                rw [← mul_assoc]
                simpa [Complex.star_def] using h11
              rw [← h11']
              ring
          _ = Complex.I := by ring
      have h'' := congrArg (-Complex.I * ·) h'
      simpa [← mul_assoc, Complex.I_mul_I] using h''
    have hprod_eq :
        (star (A (Crown22.bot false) (Crown22.bot false)) * A (Crown22.top false) (Crown22.top false)) *
          (star (A (Crown22.bot true) (Crown22.bot true)) * A (Crown22.top true) (Crown22.top true)) =
        (star (A (Crown22.bot false) (Crown22.bot false)) * A (Crown22.top true) (Crown22.top true)) *
          (star (A (Crown22.bot true) (Crown22.bot true)) * A (Crown22.top false) (Crown22.top false)) := by
      ring
    rw [e00, e11, e01, e10] at hprod_eq
    norm_num at hprod_eq
    have h0 : (2 : ℂ) = 0 := by
      calc (2 : ℂ) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [hprod_eq]
        _ = 0 := by ring
    exact two_ne_zero h0

end CrownSeparation

end ConinvolutorySeparation

end IncidenceAlgebra

/-! ### 6. Top-Level Non-Degenerate Examples -/

open IncidenceAlgebra

/-- Example 1: `ζ_{P_17}` over `ℚ` requires at least `4` involutions (`P_257` requires `≥ 5`),
refuting Slowik's constant bound `4` on general finite poset incidence algebras. -/
example : ¬ IsProdInvolutionsLe (zeta ℚ (ShiftPoset 17)) 3 := by
  simpa using shiftPoset_zeta_not_isProdInvolutionsLe (K := ℚ) (by norm_num) 2

example : ¬ IsProdInvolutionsLe (zeta ℚ (ShiftPoset 257)) 4 := by
  simpa using shiftPoset_zeta_not_isProdInvolutionsLe (K := ℚ) (by norm_num) 3

/-- Example 2: Bidirectional sharp separation on `K_{2,2}` (`Crown22`):
`uCrown` has involution width `= 2 < 3 = coninvolutory width`. -/
example :
    IsProdInvolutions uCrown 2 ∧ ¬ IsProdInvolutionsLe uCrown 1 ∧
    IsProdConinvolutoryLe uCrown 3 ∧ ¬ IsProdConinvolutoryLe uCrown 2 :=
  ⟨uCrown_involution_width_eq_two.1, uCrown_involution_width_eq_two.2,
   uCrown_coninvolutory_width_eq_three.1, uCrown_coninvolutory_width_eq_three.2⟩

/-- Example 3: Height-2 exact 2-involution decomposition for `ζ_{K_{2,2}}` over `ℚ`. -/
example : IsProdInvolutions (zeta ℚ Crown22) 2 := by
  have h := isProdInvolutions_of_rank_bound 2 (le_refl 2) crownRank crownRank_lt_of_lt
    crownRank_bound (zeta ℚ Crown22) (fun x ↦ Or.inl (by simp))
  simpa [show Nat.clog 2 2 = 1 by decide] using h
