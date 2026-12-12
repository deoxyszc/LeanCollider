import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Order.Interval.Finset.Basic

/-!
# Tight Height Bounds, Bottleneck Rank Obstructions, and Bipartite Dichotomy
# for Involution Width in Finite Poset Incidence Algebras

Self-contained Mathlib 4 formalization of:
1. Tight height upper bound over an arbitrary unital ring `R`:
   - If `P` admits a strict rank function `r : P → Fin (2 ^ m)`, every `U ∈ I(P, R)` with
     `∀ x, U x x ^ 2 = 1` is a product of `m + 1` involutions (`1 + ⌈log₂ h(P)⌉`).
   - In characteristic `2` (`(2 : R) = 0`) with `∀ x, U x x = 1` and `1 ≤ m`, `m` involutions
     suffice (`⌈log₂ h(P)⌉`).
   - Combined with the covering-cut chromatic lower bound, when `2 ^ (m - 1) < χ(H(P))` and
     `h(P) ≤ 2 ^ m` (`m ≥ 1`), the involution width of `ζ_P` over any field of characteristic `≠ 2`
     is *exact* and equals `m + 1` (in particular, exact width `3` on `ShiftPoset 5`).
2. General bottleneck outer-product rank lower bound (strictly generalizing the covering-cut lemma):
   if `S, T, M ⊆ P` with `S ∩ T = ∅`, `S ∩ M = ∅`, `T ∩ M = ∅`, all strict intermediates between
   `S` and `T` lying in `M`, and `k` involutions `A_0, …, A_{k-1} ∈ I(P, K)` (`char K ≠ 2`)
   having constant diagonal signs on `S ∪ T`, then `(A_0 ⋯ A_{k-1})|_{S × T}` admits an outer
   product decomposition of rank `≤ k · |M|`. Paired with the `J - I` rank lemma (`|T₀| ≤ 1 + |ι|`).
3. Refutation of the chromatic upper bound conjecture: via the explicit poset `SplitBlowSub Q d`
   (`d ≥ 2`), for every field `K` with `char K ≠ 2` and every `k : ℕ`, there exists a finite poset
   `P` with bipartite Hasse graph (`χ(H(P)) = 2`) such that `ζ_P ∈ I(P, K)` cannot be written as
   a product of `k` or fewer involutions.
4. Extreme dichotomy inside `χ(H(P)) = 2`:
   - Over any `Ring R`, `(D_ρ * ζ_P)^2 = 1 ↔ ζ_P * (D_ρ * ζ_P * D_ρ) = 1 ↔` Eulerian interval-sum
     vanishing, yielding `invWidth(ζ_P) ≤ 2` on every Eulerian poset.
   - On the Boolean lattice `B_n = Finset (Fin n)` (`n ≥ 1`, `(2 : R) ≠ 0`), height is `n + 1`
     (unbounded), `χ(H(B_n)) = 2`, yet `ζ_{B_n}` has exact constant involution width `2`.
-/

open Finset

/-! ### 1. Inlined Finite Poset Incidence Algebra over an Arbitrary Ring -/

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

private theorem list_prod_reverse_mul {S : Type*} [Ring S] (L : List S)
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

private theorem list_prod_mul_reverse {S : Type*} [Ring S] (L : List S)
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

private theorem list_prod_diag_ring {L : List (IncidenceAlgebra R α)} (x : α) :
    L.prod x x = (L.map (fun A ↦ A x x)).prod := by
  induction L with
  | nil => simp
  | cons A t ih => simp [List.prod_cons, mul_apply_diag, ih]

end RingInst

/-! ### 2. Theorem 1: Tight Height Upper Bound on Arbitrary Rings & Characteristic 2 Strengthening -/

section TightHeightUpperBound

private def restrictIncidence {R P : Type*} [Zero R] [PartialOrder P]
    {Q : P → Prop} (f : IncidenceAlgebra R P) : IncidenceAlgebra R {x : P // Q x} where
  toFun x y := f x.1 y.1
  eq_zero_of_not_le' hab := f.eq_zero_of_not_le' hab

private def blockDiag {R P : Type*} [Zero R] [PartialOrder P] (r : P → ℕ) (m : ℕ)
    (f₀ : IncidenceAlgebra R {x : P // r x < m})
    (f₁ : IncidenceAlgebra R {x : P // m ≤ r x}) : IncidenceAlgebra R P where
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

private theorem blockDiag_one {R P : Type*} [Ring R] [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (r : P → ℕ) (m : ℕ) :
    blockDiag (R := R) r m 1 1 = 1 := by
  ext x y
  simp only [blockDiag, one_apply, Subtype.ext_iff]
  split_ifs with hx hy hxy <;> simp_all <;> omega

private theorem blockDiag_mul {R P : Type*} [Ring R] [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (r : P → ℕ) (m : ℕ)
    (f₀ g₀ : IncidenceAlgebra R {x : P // r x < m})
    (f₁ g₁ : IncidenceAlgebra R {x : P // m ≤ r x}) :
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
      · intro z hz; have hz' : ¬ r z < m := (Finset.mem_filter.mp hz).2
        simp [blockDiag, hx, hy, hz', not_lt.mp hz', not_lt.mp hy]
    rw [h1, h2]
    simp only [blockDiag, hx, hy, dite_false, mul_apply, zero_add, not_lt.mp hy]
    rfl

private theorem list_prod_blockDiag {R P : Type*} [Ring R] [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (r : P → ℕ) (m : ℕ)
    (L₀ : List (IncidenceAlgebra R {x : P // r x < m}))
    (L₁ : List (IncidenceAlgebra R {x : P // m ≤ r x}))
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

private theorem blockDiag_list_reverse_off_block {R P : Type*} [Ring R] [PartialOrder P]
    [Fintype P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (r : P → ℕ) (m : ℕ)
    (L₀ : List (IncidenceAlgebra R {x : P // r x < m}))
    (L₁ : List (IncidenceAlgebra R {x : P // m ≤ r x}))
    {z w : P} (hzw : ¬ (r z < m ↔ r w < m)) :
    (List.zipWith (blockDiag r m) L₀ L₁).reverse.prod z w = 0 := by
  have hblock_prod : ∀ (L : List (IncidenceAlgebra R P)),
      (∀ A ∈ L, ∀ a b : P, ¬ (r a < m ↔ r b < m) → A a b = 0) →
      ∀ a b : P, ¬ (r a < m ↔ r b < m) → L.prod a b = 0 := by
    intro L hL a b hab
    induction L generalizing a b with
    | nil =>
      by_cases h : a = b
      · subst h; exact (hab Iff.rfl).elim
      · simp [one_apply, h]
    | cons A t ih =>
      rw [List.prod_cons, mul_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hau : r a < m ↔ r u < m
      · have hub : ¬ (r u < m ↔ r b < m) := fun h ↦ hab (hau.trans h)
        rw [ih (fun B hB ↦ hL B (List.mem_cons_of_mem _ hB)) u b hub, mul_zero]
      · rw [hL A List.mem_cons_self a u hau, zero_mul]
  refine hblock_prod _ (fun A hA a b hab ↦ ?_) z w hzw
  rw [List.mem_reverse, List.mem_iff_getElem] at hA
  rcases hA with ⟨i, hi, rfl⟩
  simp only [List.getElem_zipWith, blockDiag]
  split_ifs with ha hb hb'
  · exact (hab ⟨fun _ ↦ hb, fun _ ↦ ha⟩).elim
  · rfl
  · exact (hab ⟨fun h ↦ (ha h).elim, fun h ↦ (not_le_of_gt h hb').elim⟩).elim
  · rfl

/-- **Theorem 1a (Tight Height Upper Bound on Arbitrary Unital Rings)**:
Let `P` be a finite poset with a strictly monotone rank function `r : P → Fin (2 ^ m)` (height
`≤ 2 ^ m`) and let `R` be *any* unital ring (`Ring R`, no commutativity, field, or `char ≠ 2`
assumption). Then every `U ∈ I(P, R)` with `∀ x, U x x ^ 2 = 1` is a product of `m + 1`
involutions. -/
theorem isProdInvolutions_of_fin_pow_two_rank :
    ∀ (m : ℕ) {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)] {R : Type*} [Ring R]
      (r : P → Fin (2 ^ m)), (∀ {x y : P}, x < y → r x < r y) →
      ∀ (U : IncidenceAlgebra R P), (∀ x, U x x ^ 2 = 1) →
      IsProdInvolutions U (m + 1)
  | 0, P, _, _, _, _, R, _, r, hr, U, hU => by
    refine ⟨[U], rfl, ?_, by simp⟩
    intro A hA
    rw [List.mem_singleton.mp hA]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [sq, mul_apply_diag, one_apply, if_pos rfl]
      simpa [sq] using hU x
    · have hlt_false : ∀ a b : P, ¬ a < b := fun a b hab ↦ by
        have h1 : (r a).val < (r b).val := hr hab
        have h2 : (r b).val < 1 := (r b).isLt
        omega
      have hle : ¬ x ≤ y := fun h ↦ hlt_false x y (lt_of_le_of_ne h hxy)
      rw [sq, mul_apply, one_apply, if_neg hxy]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hxz : x = z
      · subst hxz; rw [U.apply_eq_zero_of_not_le hle, mul_zero]
      · have hxz_le : ¬ x ≤ z := fun h ↦ hlt_false x z (lt_of_le_of_ne h hxz)
        rw [U.apply_eq_zero_of_not_le hxz_le, zero_mul]
  | m + 1, P, _, _, _, _, R, _, r, hr, U, hU => by
    let cut := 2 ^ m
    let rv : P → ℕ := fun x ↦ (r x).val
    let P₀ := {x : P // rv x < cut}
    let P₁ := {x : P // cut ≤ rv x}
    let r₀ : P₀ → Fin (2 ^ m) := fun x ↦ ⟨rv x.1, x.2⟩
    let r₁ : P₁ → Fin (2 ^ m) := fun x ↦ ⟨rv x.1 - cut, by
      have hlt : rv x.1 < 2 ^ (m + 1) := (r x.1).isLt
      have hge : cut ≤ rv x.1 := x.2
      have hpow : 2 ^ (m + 1) = 2 * cut := by rw [pow_succ']
      omega⟩
    have hr₀ : ∀ {x y : P₀}, x < y → r₀ x < r₀ y := fun hxy ↦ hr hxy
    have hr₁ : ∀ {x y : P₁}, x < y → r₁ x < r₁ y := fun {x y} hxy ↦ by
      change rv x.1 - cut < rv y.1 - cut
      have h1 : rv x.1 < rv y.1 := hr hxy
      have hx : cut ≤ rv x.1 := x.2
      omega
    let U₀ : IncidenceAlgebra R P₀ := restrictIncidence U
    let U₁ : IncidenceAlgebra R P₁ := restrictIncidence U
    obtain ⟨L₀, hlen₀, hinv₀, hprod₀⟩ :=
      isProdInvolutions_of_fin_pow_two_rank m r₀ hr₀ U₀ (fun x ↦ hU x.1)
    obtain ⟨L₁, hlen₁, hinv₁, hprod₁⟩ :=
      isProdInvolutions_of_fin_pow_two_rank m r₁ hr₁ U₁ (fun x ↦ hU x.1)
    have hne₁ : L₁ ≠ [] := by intro h; simp [h] at hlen₁
    let L₁' : List (IncidenceAlgebra R P₁) := L₁.dropLast ++ [- L₁.getLast hne₁]
    have hlen₁' : L₁'.length = m + 1 := by
      simp only [L₁', List.length_append, List.length_dropLast, List.length_singleton, hlen₁]
      omega
    have hinv₁' : ∀ B ∈ L₁', B ^ 2 = 1 := by
      intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact hinv₁ B (List.dropLast_subset L₁ hB)
      · rw [List.mem_singleton.mp hB]
        have hlast : (L₁.getLast hne₁) ^ 2 = 1 := hinv₁ _ (List.getLast_mem hne₁)
        rw [sq] at hlast ⊢
        exact (neg_mul_neg _ _).trans hlast
    have hprod₁' : L₁'.prod = - U₁ := by
      dsimp only [L₁']
      rw [List.prod_append, List.prod_singleton]
      have hmul : L₁.dropLast.prod * -L₁.getLast hne₁ = -(L₁.dropLast.prod * L₁.getLast hne₁) :=
        mul_neg _ _
      have h1 : [L₁.getLast hne₁].prod = L₁.getLast hne₁ := List.prod_singleton
      rw [hmul, ← h1, ← List.prod_append, List.dropLast_append_getLast hne₁, hprod₁]
    let Ldiag := List.zipWith (blockDiag rv cut) L₀ L₁'
    have hLdiag_len : Ldiag.length = m + 1 := by
      simp [Ldiag, hlen₀, hlen₁']
    have hLdiag_inv : ∀ A ∈ Ldiag, A ^ 2 = 1 := by
      intro A hA
      rw [List.mem_iff_getElem] at hA
      rcases hA with ⟨i, hi, rfl⟩
      simp only [Ldiag, List.length_zipWith] at hi
      rw [List.getElem_zipWith, sq, ← blockDiag_mul rv cut]
      have hi₀ : L₀[i] ^ 2 = 1 := hinv₀ _ (List.getElem_mem _)
      have hi₁ : L₁'[i] ^ 2 = 1 := hinv₁' _ (List.getElem_mem _)
      rw [← sq, ← sq, hi₀, hi₁, blockDiag_one]
    let Udiag : IncidenceAlgebra R P := Ldiag.prod
    let UdiagInv : IncidenceAlgebra R P := Ldiag.reverse.prod
    have hUdiag_eq : Udiag = blockDiag rv cut U₀ (- U₁) := by
      dsimp only [Udiag]
      rw [← list_prod_blockDiag rv cut L₀ L₁' (hlen₀.trans hlen₁'.symm), hprod₀, hprod₁']
    let M : IncidenceAlgebra R P := UdiagInv * U
    have hM_block₀ : ∀ x y : P, rv x < cut → rv y < cut →
        M x y = (1 : IncidenceAlgebra R P) x y := by
      intro x y hx hy
      have hdiag_inv_eq : ∑ u : P, UdiagInv x u * Udiag u y = (1 : IncidenceAlgebra R P) x y := by
        have := list_prod_reverse_mul Ldiag hLdiag_inv
        exact congrFun (congrFun (congrArg IncidenceAlgebra.toFun this) x) y
      rw [← hdiag_inv_eq]
      simp only [M, mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : rv u < cut
      · congr 1
        rw [hUdiag_eq]
        simp [blockDiag, U₀, restrictIncidence, hu, hy]
      · have hxu : ¬ (rv x < cut ↔ rv u < cut) := fun h ↦ hu (h.mp hx)
        rw [blockDiag_list_reverse_off_block rv cut L₀ L₁' hxu, zero_mul, zero_mul]
    have hM_block₁ : ∀ x y : P, cut ≤ rv x → cut ≤ rv y →
        M x y = (- (1 : IncidenceAlgebra R P)) x y := by
      intro x y hx hy
      have hdiag_inv_eq : ∑ u : P, UdiagInv x u * Udiag u y = (1 : IncidenceAlgebra R P) x y := by
        have := list_prod_reverse_mul Ldiag hLdiag_inv
        exact congrFun (congrFun (congrArg IncidenceAlgebra.toFun this) x) y
      rw [neg_apply, ← hdiag_inv_eq, ← Finset.sum_neg_distrib]
      simp only [M, mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : cut ≤ rv u
      · rw [← mul_neg]
        congr 1
        rw [hUdiag_eq]
        have hu' : ¬ rv u < cut := not_lt_of_ge hu
        have hy' : ¬ rv y < cut := not_lt_of_ge hy
        simp [blockDiag, U₁, restrictIncidence, hu', hy', hu, hy]
      · have hxu : ¬ (rv x < cut ↔ rv u < cut) := fun h ↦ (not_lt_of_ge hx) (h.mpr (not_le.mp hu))
        rw [blockDiag_list_reverse_off_block rv cut L₀ L₁' hxu, zero_mul, zero_mul, neg_zero]
    have hM_lower : ∀ x y : P, cut ≤ rv x → rv y < cut → M x y = 0 := by
      intro x y hx hy
      apply M.apply_eq_zero_of_not_le
      intro hle
      have hrv : rv x ≤ rv y := hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hr h).le)
      omega
    have hM_sq : M ^ 2 = 1 := by
      ext x y
      rw [sq, mul_apply]
      by_cases hx : rv x < cut <;> by_cases hy : rv y < cut
      · rw [Finset.sum_eq_single x]
        · rw [hM_block₀ x x hx hx, one_apply, if_pos rfl, one_mul, hM_block₀ x y hx hy]
        · intro z _ hzx
          by_cases hz : rv z < cut
          · rw [hM_block₀ x z hx hz, one_apply, if_neg (Ne.symm hzx), zero_mul]
          · rw [hM_lower z y (not_lt.mp hz) hy, mul_zero]
        · intro h; exact (h (Finset.mem_univ x)).elim
      · have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
        rw [one_apply, if_neg hxy]
        have hsplit : ∀ z : P, M x z * M z y =
            (if z = x then M x y else 0) + (if z = y then - M x y else 0) := by
          intro z
          by_cases hzx : z = x <;> by_cases hzy : z = y
          · exact (hxy (hzx.symm.trans hzy)).elim
          · rw [hzx, if_pos rfl, if_neg (hzx ▸ hzy), add_zero, hM_block₀ x x hx hx, one_apply,
              if_pos rfl, one_mul]
          · rw [hzy, if_neg (hzy ▸ hzx), if_pos rfl, zero_add,
              hM_block₁ y y (not_lt.mp hy) (not_lt.mp hy), neg_apply, one_apply, if_pos rfl,
              mul_neg_one]
          · rw [if_neg hzx, if_neg hzy, add_zero]
            by_cases hz : rv z < cut
            · rw [hM_block₀ x z hx hz, one_apply, if_neg (Ne.symm hzx), zero_mul]
            · rw [hM_block₁ z y (not_lt.mp hz) (not_lt.mp hy), neg_apply, one_apply, if_neg hzy,
                neg_zero, mul_zero]
        rw [Finset.sum_congr rfl fun z _ ↦ hsplit z, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x)]
        rw [Finset.sum_ite_eq' Finset.univ y, if_pos (Finset.mem_univ y)]
        exact add_neg_cancel (M x y)
      · have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
        rw [one_apply, if_neg hxy]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : rv z < cut
        · rw [hM_lower x z (not_lt.mp hx) hz, zero_mul]
        · rw [hM_lower z y (not_lt.mp hz) hy, mul_zero]
      · rw [Finset.sum_eq_single x]
        · rw [hM_block₁ x x (not_lt.mp hx) (not_lt.mp hx),
            hM_block₁ x y (not_lt.mp hx) (not_lt.mp hy), neg_apply, neg_apply, one_apply,
            if_pos rfl, neg_mul_neg, one_mul]
        · intro z _ hzx
          by_cases hz : rv z < cut
          · rw [hM_lower x z (not_lt.mp hx) hz, zero_mul]
          · rw [hM_block₁ x z (not_lt.mp hx) (not_lt.mp hz), neg_apply, one_apply,
              if_neg (Ne.symm hzx), neg_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ x)).elim
    refine ⟨Ldiag ++ [M], by simp [hLdiag_len], ?_, ?_⟩
    · intro A hA
      rcases List.mem_append.mp hA with hA | hA
      · exact hLdiag_inv A hA
      · rw [List.mem_singleton.mp hA]; exact hM_sq
    · rw [List.prod_append, List.prod_singleton]
      dsimp only [M, UdiagInv]
      rw [← mul_assoc, list_prod_mul_reverse Ldiag hLdiag_inv, one_mul]

/-- **Theorem 1b (Characteristic 2 Strengthening)**:
In any unital ring `R` with `(2 : R) = 0`, if `P` has a strictly monotone rank function
`r : P → Fin (2 ^ m)` (`1 ≤ m`) and `U ∈ I(P, R)` satisfies `∀ x, U x x = 1`, then `U` is a
product of `m` involutions (`⌈log₂ h(P)⌉`). -/
theorem isProdInvolutions_of_fin_pow_two_rank_char_two :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)] {R : Type*} [Ring R],
        (2 : R) = 0 →
        ∀ (r : P → Fin (2 ^ m)), (∀ {x y : P}, x < y → r x < r y) →
        ∀ (U : IncidenceAlgebra R P), (∀ x, U x x = 1) →
        IsProdInvolutions U m
  | 0, hm, _, _, _, _, _, _, _, _, _, _, _, _ => (Nat.not_succ_le_zero 0 hm).elim
  | 1, _, P, _, _, _, _, R, _, h2, r, hr, U, hU => by
    have hadd_self : ∀ a : R, a + a = 0 := fun a ↦ by
      calc a + a = (1 + 1) * a := by rw [add_mul, one_mul]
        _ = (2 : R) * a := by rw [one_add_one_eq_two]
        _ = 0 := by rw [h2, zero_mul]
    refine ⟨[U], rfl, ?_, by simp⟩
    intro A hA
    rw [List.mem_singleton.mp hA]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [sq, mul_apply_diag, one_apply, if_pos rfl, hU x, mul_one]
    · rw [sq, one_apply, if_neg hxy]
      by_cases hle : x ≤ y
      · have hlt : x < y := lt_of_le_of_ne hle hxy
        have hcov : x ⋖ y := ⟨hlt, fun z hxz hzy ↦ by
          have h1 : (r x).val < (r z).val := hr hxz
          have h2' : (r z).val < (r y).val := hr hzy
          have h3 : (r y).val < 2 := (r y).isLt
          omega⟩
        rw [mul_apply_covBy U U hcov, hU x, hU y, one_mul, mul_one]
        exact hadd_self (U x y)
      · rw [mul_apply]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hxz : x ≤ z
        · have hzy : ¬ z ≤ y := fun h ↦ hle (hxz.trans h)
          rw [U.apply_eq_zero_of_not_le hzy, mul_zero]
        · rw [U.apply_eq_zero_of_not_le hxz, zero_mul]
  | m + 2, _, P, _, _, _, _, R, _, h2, r, hr, U, hU => by
    have hadd_self : ∀ a : R, a + a = 0 := fun a ↦ by
      calc a + a = (1 + 1) * a := by rw [add_mul, one_mul]
        _ = (2 : R) * a := by rw [one_add_one_eq_two]
        _ = 0 := by rw [h2, zero_mul]
    let cut := 2 ^ (m + 1)
    let rv : P → ℕ := fun x ↦ (r x).val
    let P₀ := {x : P // rv x < cut}
    let P₁ := {x : P // cut ≤ rv x}
    let r₀ : P₀ → Fin (2 ^ (m + 1)) := fun x ↦ ⟨rv x.1, x.2⟩
    let r₁ : P₁ → Fin (2 ^ (m + 1)) := fun x ↦ ⟨rv x.1 - cut, by
      have hlt : rv x.1 < 2 ^ (m + 2) := (r x.1).isLt
      have hge : cut ≤ rv x.1 := x.2
      have hpow : 2 ^ (m + 2) = 2 * cut := by rw [pow_succ']
      omega⟩
    have hr₀ : ∀ {x y : P₀}, x < y → r₀ x < r₀ y := fun hxy ↦ hr hxy
    have hr₁ : ∀ {x y : P₁}, x < y → r₁ x < r₁ y := fun {x y} hxy ↦ by
      change rv x.1 - cut < rv y.1 - cut
      have h1 : rv x.1 < rv y.1 := hr hxy
      have hx : cut ≤ rv x.1 := x.2
      omega
    let U₀ : IncidenceAlgebra R P₀ := restrictIncidence U
    let U₁ : IncidenceAlgebra R P₁ := restrictIncidence U
    obtain ⟨L₀, hlen₀, hinv₀, hprod₀⟩ :=
      isProdInvolutions_of_fin_pow_two_rank_char_two (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        h2 r₀ hr₀ U₀ (fun x ↦ hU x.1)
    obtain ⟨L₁, hlen₁, hinv₁, hprod₁⟩ :=
      isProdInvolutions_of_fin_pow_two_rank_char_two (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        h2 r₁ hr₁ U₁ (fun x ↦ hU x.1)
    let Ldiag := List.zipWith (blockDiag rv cut) L₀ L₁
    have hLdiag_len : Ldiag.length = m + 1 := by simp [Ldiag, hlen₀, hlen₁]
    have hLdiag_inv : ∀ A ∈ Ldiag, A ^ 2 = 1 := by
      intro A hA
      rw [List.mem_iff_getElem] at hA
      rcases hA with ⟨i, hi, rfl⟩
      simp only [Ldiag, List.length_zipWith] at hi
      rw [List.getElem_zipWith, sq, ← blockDiag_mul rv cut]
      have hi₀ : L₀[i] ^ 2 = 1 := hinv₀ _ (List.getElem_mem _)
      have hi₁ : L₁[i] ^ 2 = 1 := hinv₁ _ (List.getElem_mem _)
      rw [← sq, ← sq, hi₀, hi₁, blockDiag_one]
    let Udiag : IncidenceAlgebra R P := Ldiag.prod
    let UdiagInv : IncidenceAlgebra R P := Ldiag.reverse.prod
    have hUdiag_eq : Udiag = blockDiag rv cut U₀ U₁ := by
      dsimp only [Udiag]
      rw [← list_prod_blockDiag rv cut L₀ L₁ (hlen₀.trans hlen₁.symm), hprod₀, hprod₁]
    let M : IncidenceAlgebra R P := UdiagInv * U
    have hM_block : ∀ x y : P, (rv x < cut ↔ rv y < cut) →
        M x y = (1 : IncidenceAlgebra R P) x y := by
      intro x y hsame
      have hdiag_inv_eq : ∑ u : P, UdiagInv x u * Udiag u y = (1 : IncidenceAlgebra R P) x y := by
        have := list_prod_reverse_mul Ldiag hLdiag_inv
        exact congrFun (congrFun (congrArg IncidenceAlgebra.toFun this) x) y
      rw [← hdiag_inv_eq]
      simp only [M, mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hxu : rv x < cut ↔ rv u < cut
      · have huy : rv u < cut ↔ rv y < cut := hxu.symm.trans hsame
        congr 1
        rw [hUdiag_eq]
        by_cases hu : rv u < cut <;> by_cases hy : rv y < cut
        · simp [blockDiag, U₀, restrictIncidence, hu, hy]
        · exact (hy (huy.mp hu)).elim
        · exact (hu (huy.mpr hy)).elim
        · simp [blockDiag, U₁, restrictIncidence, hu, hy, not_lt.mp hu, not_lt.mp hy]
      · rw [blockDiag_list_reverse_off_block rv cut L₀ L₁ hxu, zero_mul, zero_mul]
    have hM_lower : ∀ x y : P, cut ≤ rv x → rv y < cut → M x y = 0 := by
      intro x y hx hy
      apply M.apply_eq_zero_of_not_le
      intro hle
      have hrv : rv x ≤ rv y := hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hr h).le)
      omega
    have hM_sq : M ^ 2 = 1 := by
      ext x y
      rw [sq, mul_apply]
      by_cases hx : rv x < cut <;> by_cases hy : rv y < cut
      · rw [Finset.sum_eq_single x]
        · rw [hM_block x x Iff.rfl, one_apply, if_pos rfl, one_mul,
            hM_block x y ⟨fun _ ↦ hy, fun _ ↦ hx⟩]
        · intro z _ hzx
          by_cases hz : rv z < cut
          · rw [hM_block x z ⟨fun _ ↦ hz, fun _ ↦ hx⟩, one_apply, if_neg (Ne.symm hzx), zero_mul]
          · rw [hM_lower z y (not_lt.mp hz) hy, mul_zero]
        · intro h; exact (h (Finset.mem_univ x)).elim
      · have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
        rw [one_apply, if_neg hxy]
        have hsplit : ∀ z : P, M x z * M z y =
            (if z = x then M x y else 0) + (if z = y then M x y else 0) := by
          intro z
          by_cases hzx : z = x <;> by_cases hzy : z = y
          · exact (hxy (hzx.symm.trans hzy)).elim
          · rw [hzx, if_pos rfl, if_neg (hzx ▸ hzy), add_zero, hM_block x x Iff.rfl, one_apply,
              if_pos rfl, one_mul]
          · rw [hzy, if_neg (hzy ▸ hzx), if_pos rfl, zero_add, hM_block y y Iff.rfl, one_apply,
              if_pos rfl, mul_one]
          · rw [if_neg hzx, if_neg hzy, add_zero]
            by_cases hz : rv z < cut
            · rw [hM_block x z ⟨fun _ ↦ hz, fun _ ↦ hx⟩, one_apply, if_neg (Ne.symm hzx), zero_mul]
            · rw [hM_block z y ⟨fun h ↦ (hz h).elim, fun h ↦ (hy h).elim⟩, one_apply, if_neg hzy,
                mul_zero]
        rw [Finset.sum_congr rfl fun z _ ↦ hsplit z, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x)]
        rw [Finset.sum_ite_eq' Finset.univ y, if_pos (Finset.mem_univ y)]
        exact hadd_self (M x y)
      · have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
        rw [one_apply, if_neg hxy]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : rv z < cut
        · rw [hM_lower x z (not_lt.mp hx) hz, zero_mul]
        · rw [hM_lower z y (not_lt.mp hz) hy, mul_zero]
      · rw [Finset.sum_eq_single x]
        · rw [hM_block x x Iff.rfl, one_apply, if_pos rfl, one_mul,
            hM_block x y ⟨fun h ↦ (hx h).elim, fun h ↦ (hy h).elim⟩]
        · intro z _ hzx
          by_cases hz : rv z < cut
          · rw [hM_lower x z (not_lt.mp hx) hz, zero_mul]
          · rw [hM_block x z ⟨fun h ↦ (hx h).elim, fun h ↦ (hz h).elim⟩, one_apply,
              if_neg (Ne.symm hzx), zero_mul]
        · intro h; exact (h (Finset.mem_univ x)).elim
    refine ⟨Ldiag ++ [M], by simp [hLdiag_len], ?_, ?_⟩
    · intro A hA
      rcases List.mem_append.mp hA with hA | hA
      · exact hLdiag_inv A hA
      · rw [List.mem_singleton.mp hA]; exact hM_sq
    · rw [List.prod_append, List.prod_singleton]
      dsimp only [M, UdiagInv]
      rw [← mul_assoc, list_prod_mul_reverse Ldiag hLdiag_inv, one_mul]

end TightHeightUpperBound

/-! ### 3. Theorem 2: General Bottleneck Outer-Product Rank Lower Bound & `J - I` Rank Lemma -/

section BottleneckRankBound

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
  rw [mul_apply_diag, one_apply, if_pos rfl] at h
  exact sq_eq_one_iff.mp (by simpa [sq] using h)

private theorem mul_apply_bottleneck (f g : IncidenceAlgebra K P) {M : Finset P} {x y : P}
    (hxy : x ≠ y) (hxM : x ∉ M) (hyM : y ∉ M)
    (hM : ∀ z : P, x < z → z < y → z ∈ M) :
    (f * g) x y = f x x * g x y + f x y * g y y + ∑ m ∈ M, f x m * g m y := by
  rw [mul_apply]
  have hsub : insert x (insert y M) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [hxy, hxM]), Finset.sum_insert hyM]
    ring
  · intro z _ hz
    simp only [Finset.mem_insert, not_or] at hz
    rcases hz with ⟨hzx, hzy, hzM⟩
    by_cases hxz : x ≤ z
    · by_cases hzy_le : z ≤ y
      · exfalso
        exact hzM (hM z (lt_of_le_of_ne hxz (Ne.symm hzx)) (lt_of_le_of_ne hzy_le hzy))
      · rw [g.apply_eq_zero_of_not_le hzy_le, mul_zero]
    · rw [f.apply_eq_zero_of_not_le hxz, zero_mul]

private theorem involution_bottleneck_entry {A : IncidenceAlgebra K P} (hA : A ^ 2 = 1)
    (h2 : (2 : K) ≠ 0) {M : Finset P} {x y : P}
    (hxy : x ≠ y) (hxM : x ∉ M) (hyM : y ∉ M)
    (hM : ∀ z : P, x < z → z < y → z ∈ M)
    {s : K} (hs : s ^ 2 = 1) (hx : A x x = s) (hy : A y y = s) :
    A x y = - (s * (2 : K)⁻¹) * ∑ m ∈ M, A x m * A m y := by
  have hsq : (A * A) x y = 0 := by
    rw [← sq, hA, one_apply, if_neg hxy]
  rw [mul_apply_bottleneck A A hxy hxM hyM hM, hx, hy] at hsq
  have h2s : (2 : K) * s ≠ 0 := mul_ne_zero h2 (fun hs0 ↦ by rw [hs0] at hs; simp at hs)
  have h1 : (2 * s) * A x y = - ∑ m ∈ M, A x m * A m y := by
    calc (2 * s) * A x y = s * A x y + A x y * s := by ring
      _ = - ∑ m ∈ M, A x m * A m y := eq_neg_of_add_eq_zero_left hsq
  have hinv : (s * (2 : K)⁻¹) * (2 * s) = 1 := by
    calc (s * (2 : K)⁻¹) * (2 * s) = s ^ 2 * ((2 : K)⁻¹ * 2) := by ring
      _ = 1 * 1 := by rw [hs, inv_mul_cancel₀ h2]
      _ = 1 := mul_one 1
  calc A x y = 1 * A x y := (one_mul _).symm
    _ = ((s * (2 : K)⁻¹) * (2 * s)) * A x y := by rw [hinv]
    _ = (s * (2 : K)⁻¹) * ((2 * s) * A x y) := by rw [mul_assoc]
    _ = (s * (2 : K)⁻¹) * (- ∑ m ∈ M, A x m * A m y) := by rw [h1]
    _ = - (s * (2 : K)⁻¹) * ∑ m ∈ M, A x m * A m y := by ring

/-- **Theorem 2 (General Bottleneck Outer-Product Rank Lower Bound)**:
If `A : Fin k → IncidenceAlgebra K P` are involutions over a field `K` (`char K ≠ 2`),
`S, T, M ⊆ P` satisfy `S ∩ T = ∅`, `Disjoint S M`, `Disjoint T M`, all strict intermediates
between `S` and `T` lie in `M`, and each `A i` has a common diagonal sign `s i` on `S ∪ T`,
then `(List.ofFn A).prod` restricted to `S × T` has an outer-product decomposition of rank at
most `k * |M|`. -/
theorem bottleneck_outer_product_decomposition
    (h2 : (2 : K) ≠ 0) {S T M : Finset P}
    (hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y) (hSM : Disjoint S M) (hTM : Disjoint T M)
    (hM : ∀ x ∈ S, ∀ y ∈ T, ∀ z : P, x < z → z < y → z ∈ M) :
    ∀ (k : ℕ) (A : Fin k → IncidenceAlgebra K P) (s : Fin k → K),
      (∀ i, (A i) ^ 2 = 1) →
      (∀ i, s i ^ 2 = 1) →
      (∀ i, (∀ x ∈ S, A i x x = s i) ∧ (∀ y ∈ T, A i y y = s i)) →
      ∃ (p q : (Fin k × {m : P // m ∈ M}) → P → K),
        ∀ x ∈ S, ∀ y ∈ T,
          (List.ofFn A).prod x y = ∑ r : Fin k × {m : P // m ∈ M}, p r x * q r y
  | 0, A, s, _, _, _ => by
    refine ⟨fun r _ ↦ Fin.elim0 r.1, fun r _ ↦ Fin.elim0 r.1, ?_⟩
    intro x hx y hy
    simp [one_apply, hST x hx y hy]
  | k + 1, A, s, hA, hs, hdiag => by
    let A' : Fin k → IncidenceAlgebra K P := A ∘ Fin.castSucc
    let s' : Fin k → K := s ∘ Fin.castSucc
    obtain ⟨p', q', hpq'⟩ := bottleneck_outer_product_decomposition h2 hST hSM hTM hM k A' s'
      (fun i ↦ hA i.castSucc) (fun i ↦ hs i.castSucc) (fun i ↦ hdiag i.castSucc)
    let P_k : IncidenceAlgebra K P := (List.ofFn A').prod
    let A_last : IncidenceAlgebra K P := A (Fin.last k)
    let s_last : K := s (Fin.last k)
    let c_k : K := (List.ofFn s').prod
    have hPk_diag : ∀ x ∈ S, P_k x x = c_k := by
      intro x hx
      dsimp only [P_k, c_k]
      rw [list_prod_diag_ring, List.map_ofFn]
      congr 1
      congr 1
      funext i
      exact (hdiag i.castSucc).1 x hx
    let p : (Fin (k + 1) × {m : P // m ∈ M}) → P → K := fun ⟨i, m⟩ x ↦
      Fin.lastCases
        (P_k x m.1 - c_k * s_last * (2 : K)⁻¹ * A_last x m.1)
        (fun j ↦ s_last * p' (j, m) x)
        i
    let q : (Fin (k + 1) × {m : P // m ∈ M}) → P → K := fun ⟨i, m⟩ y ↦
      Fin.lastCases
        (A_last m.1 y)
        (fun j ↦ q' (j, m) y)
        i
    refine ⟨p, q, ?_⟩
    intro x hx y hy
    have hxy : x ≠ y := hST x hx y hy
    have hxM : x ∉ M := Finset.disjoint_left.mp hSM hx
    have hyM : y ∉ M := Finset.disjoint_left.mp hTM hy
    have hprod_step : (List.ofFn A).prod = P_k * A_last := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      rfl
    rw [hprod_step, mul_apply_bottleneck P_k A_last hxy hxM hyM (hM x hx y hy)]
    rw [hPk_diag x hx, (hdiag (Fin.last k)).2 y hy]
    have hAxy := involution_bottleneck_entry (hA (Fin.last k)) h2 hxy hxM hyM (hM x hx y hy)
      (hs (Fin.last k)) ((hdiag (Fin.last k)).1 x hx) ((hdiag (Fin.last k)).2 y hy)
    rw [hAxy, hpq' x hx y hy]
    have hsum_split :
        ∑ r : Fin (k + 1) × {m : P // m ∈ M}, p r x * q r y =
          (∑ j : Fin k, ∑ m : {m : P // m ∈ M}, s_last * p' (j, m) x * q' (j, m) y) +
          (∑ m : {m : P // m ∈ M},
            (P_k x m.1 - c_k * s_last * (2 : K)⁻¹ * A_last x m.1) * A_last m.1 y) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      simp [p, q]
    rw [hsum_split]
    have hfirst :
        (∑ r : Fin k × {m : P // m ∈ M}, p' r x * q' r y) * s_last =
          ∑ j : Fin k, ∑ m : {m : P // m ∈ M}, s_last * p' (j, m) x * q' (j, m) y := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hsecond :
        c_k * (- (s_last * (2 : K)⁻¹) * ∑ m ∈ M, A_last x m * A_last m y) +
          ∑ m ∈ M, P_k x m * A_last m y =
        ∑ m : {m : P // m ∈ M},
          (P_k x m.1 - c_k * s_last * (2 : K)⁻¹ * A_last x m.1) * A_last m.1 y := by
      rw [← Finset.sum_attach M (fun m ↦ A_last x m * A_last m y),
        ← Finset.sum_attach M (fun m ↦ P_k x m * A_last m y)]
      simp only [Finset.univ_eq_attach]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    calc c_k * (-(s_last * (2 : K)⁻¹) * ∑ m ∈ M, A_last x m * A_last m y) +
          (∑ r : Fin k × {m : P // m ∈ M}, p' r x * q' r y) * s_last +
          ∑ m ∈ M, P_k x m * A_last m y
        = (∑ r : Fin k × {m : P // m ∈ M}, p' r x * q' r y) * s_last +
          (c_k * (-(s_last * (2 : K)⁻¹) * ∑ m ∈ M, A_last x m * A_last m y) +
            ∑ m ∈ M, P_k x m * A_last m y) := by ring
      _ = _ := by rw [hfirst, hsecond]

/-- **Elementary `J - I` Rank Lemma**:
If the off-diagonal indicator matrix `1 - δ_{t, t'}` on `T₀ × T₀` over a field `K` admits an
outer-product decomposition indexed by `ι`, then `|T₀| ≤ 1 + |ι|`. -/
theorem card_le_one_add_of_offDiag_outer_product
    {T₀ ι : Type*} [Fintype T₀] [DecidableEq T₀] [Fintype ι]
    {p q : ι → T₀ → K}
    (hpq : ∀ t t' : T₀, (if t = t' then (0 : K) else 1) = ∑ r : ι, p r t * q r t') :
    Fintype.card T₀ ≤ 1 + Fintype.card ι := by
  let Φ : (T₀ → K) →ₗ[K] K × (ι → K) :=
    { toFun := fun w ↦ (∑ t' : T₀, w t', fun r ↦ ∑ t' : T₀, q r t' * w t')
      map_add' := fun w₁ w₂ ↦
        Prod.ext (by simp [Finset.sum_add_distrib])
          (funext fun r ↦ by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      map_smul' := fun c w ↦
        Prod.ext (by simp [Finset.mul_sum])
          (funext fun r ↦ by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]) }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hsum0 : ∑ t' : T₀, w t' = 0 := congrArg Prod.fst hw
    have hq0 : ∀ r : ι, ∑ t' : T₀, q r t' * w t' = 0 := fun r ↦ congrFun (congrArg Prod.snd hw) r
    funext t
    have hcalc : (0 : K) = - w t := by
      calc (0 : K)
          = ∑ r : ι, p r t * (∑ t' : T₀, q r t' * w t') := by
              symm; refine Finset.sum_eq_zero fun r _ ↦ by rw [hq0 r, mul_zero]
        _ = ∑ r : ι, ∑ t' : T₀, p r t * (q r t' * w t') := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum ..
        _ = ∑ t' : T₀, ∑ r : ι, p r t * (q r t' * w t') := Finset.sum_comm
        _ = ∑ t' : T₀, (∑ r : ι, p r t * q r t') * w t' := by
              refine Finset.sum_congr rfl fun t' _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ t' : T₀, (if t = t' then (0 : K) else 1) * w t' := by
              refine Finset.sum_congr rfl fun t' _ ↦ by rw [← hpq t t']
        _ = ∑ t' : T₀, (w t' - if t = t' then w t' else 0) := by
              refine Finset.sum_congr rfl fun t' _ ↦ by split_ifs <;> ring
        _ = (∑ t' : T₀, w t') - ∑ t' : T₀, (if t = t' then w t' else 0) :=
              Finset.sum_sub_distrib _ _
        _ = 0 - w t := by simp [hsum0]
        _ = - w t := zero_sub _
    exact neg_eq_zero.mp hcalc.symm
  have hle : Module.finrank K (T₀ → K) ≤ Module.finrank K (K × (ι → K)) := by
    rw [← LinearMap.finrank_range_of_inj hΦ_inj]
    exact Submodule.finrank_le _
  rw [Module.finrank_pi K, Module.finrank_prod, Module.finrank_self, Module.finrank_pi K] at hle
  exact hle

end BottleneckRankBound

/-! ### 4. Covering-Cut Chromatic Lower Bound, `ShiftPoset`, and Exact Width Match -/

section ChromaticAndShift

variable {K P : Type*} [Field K] [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

private theorem list_prod_ne_zero {L : List K} (h : ∀ r ∈ L, r ≠ 0) : L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

private theorem list_prod_last_eq_of_init_eq {L : List (IncidenceAlgebra K P)} (hle : 1 ≤ L.length)
    (x y : P) (hprod : (L.map (fun A ↦ A x x)).prod = (L.map (fun A ↦ A y y)).prod)
    (hne_zero : ∀ A ∈ L, A x x ≠ 0)
    (hinit : ∀ (j : ℕ) (hj : j < L.length - 1), L[j] x x = L[j] y y) :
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

/-- Covering-cut chromatic lower bound (now derived as the `M = ∅` specialization of Theorem 2). -/
theorem hasse_colorable_of_zeta_isProdInvolutions
    (h2 : (2 : K) ≠ 0) (hedge : ∃ x y : P, x ⋖ y) {k : ℕ}
    (hk : IsProdInvolutions (zeta K P) k) :
    1 ≤ k ∧ (SimpleGraph.hasse P).Colorable (2 ^ (k - 1)) := by
  classical
  rcases hk with ⟨L, rfl, hL, hzeta⟩
  have hne : L ≠ [] := by
    rintro rfl
    rcases hedge with ⟨x, y, hxy⟩
    have h1 : (zeta K P) x y = (1 : IncidenceAlgebra K P) x y := by rw [hzeta]; rfl
    simp [hxy.le, hxy.ne] at h1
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
        rw [← list_prod_diag_ring, ← list_prod_diag_ring, ← hzeta]; simp
      have hne_zero : ∀ A ∈ L, A x x ≠ 0 := by
        intro A hA
        rcases involution_diag_sq_eq_one (hL A hA) x with h1 | hm1
        · rw [h1]; exact one_ne_zero
        · rw [hm1]; exact neg_ne_zero.mpr one_ne_zero
      have hlast := list_prod_last_eq_of_init_eq hlen x y hprod_eq hne_zero hagree_init
      let A : Fin L.length → IncidenceAlgebra K P := fun i ↦ L[i.1]
      let s : Fin L.length → K := fun i ↦ L[i.1] x x
      have hagree_all : ∀ i : Fin L.length, A i x x = s i ∧ A i y y = s i := by
        intro i
        refine ⟨rfl, ?_⟩
        by_cases hi : i.1 < L.length - 1
        · exact (hagree_init i.1 hi).symm
        · have hi_eq : i.1 = L.length - 1 := by omega
          simp only [A, s, hi_eq]
          exact hlast.symm
      obtain ⟨p, q, hpq⟩ := bottleneck_outer_product_decomposition (K := K) (P := P) h2
        (S := {x}) (T := {y}) (M := ∅)
        (fun a ha b hb ↦ by simp only [Finset.mem_singleton] at ha hb; subst ha hb; exact hxy.ne)
        (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
        (fun a ha b hb z haz hzb ↦ by
          simp only [Finset.mem_singleton] at ha hb; subst ha hb
          exact (hxy.2 haz hzb).elim)
        L.length A s
        (fun i ↦ hL _ (List.getElem_mem _))
        (fun i ↦ by
          rcases involution_diag_sq_eq_one (hL (L[i.1]'i.2) (List.getElem_mem i.2)) x with h1 | hm1
          · simp [s, h1]
          · simp [s, hm1])
        (fun i ↦ ⟨fun a ha ↦ by rw [Finset.mem_singleton.mp ha],
                  fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact (hagree_all i).2⟩)
      have hofFn : List.ofFn A = L := List.ofFn_getElem
      have hval := hpq x (Finset.mem_singleton_self x) y (Finset.mem_singleton_self y)
      rw [hofFn, ← hzeta, zeta_apply, if_pos hxy.le] at hval
      have hempty : IsEmpty (Fin L.length × {m : P // m ∈ (∅ : Finset P)}) :=
        ⟨fun r ↦ Finset.notMem_empty r.2.1 r.2.2⟩
      rw [Fintype.sum_empty] at hval
      exact one_ne_zero hval
    intro x y hadj
    rcases SimpleGraph.hasse_adj.mp hadj with hxy | hyx
    · exact hcov_neq hxy
    · exact (hcov_neq hyx).symm
  let e : (Fin (L.length - 1) → Bool) ≃ Fin (2 ^ (L.length - 1)) :=
    Fintype.equivFinOfCardEq (by simp)
  exact ⟨SimpleGraph.Coloring.mk (fun x ↦ e (col x)) fun hadj ↦
    e.injective.ne (hvalid hadj)⟩

/-- **Corollary 1c (Exact Involution Width under Chromatic–Height Match)**:
If `2 ^ (m - 1) < χ(H(P))` and `h(P) ≤ 2 ^ m` (`m ≥ 1`), then over any field `K` of characteristic
`≠ 2`, `zeta K P` has *exact* involution width `m + 1`. -/
theorem exact_involution_width_of_chromatic_height_match
    (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (r : P → Fin (2 ^ m)) (hr : ∀ {x y : P}, x < y → r x < r y)
    (hedge : ∃ x y : P, x ⋖ y)
    (hnotcol : ¬ (SimpleGraph.hasse P).Colorable (2 ^ (m - 1))) :
    IsProdInvolutions (zeta K P) (m + 1) ∧ ¬ IsProdInvolutionsLe (zeta K P) m := by
  refine ⟨isProdInvolutions_of_fin_pow_two_rank m r hr (zeta K P) (fun x ↦ by simp), ?_⟩
  rintro ⟨k, hkm, hk⟩
  obtain ⟨_, hcol⟩ := hasse_colorable_of_zeta_isProdInvolutions h2 hedge hk
  have hpow : 2 ^ (k - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hnotcol (hcol.mono hpow)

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

/-- Erdős–Hajnal subset-injection lower bound on `H(ShiftPoset n)`:
any proper `C`-coloring forces `n ≤ 2 ^ |C|`. -/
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

/-- Exact involution width `3` on `ShiftPoset 5` over any field of characteristic `≠ 2`. -/
theorem shiftPoset_five_exact_involution_width (h2 : (2 : K) ≠ 0) :
    IsProdInvolutions (zeta K (ShiftPoset 5)) 3 ∧
      ¬ IsProdInvolutionsLe (zeta K (ShiftPoset 5)) 2 := by
  let r : ShiftPoset 5 → Fin (2 ^ 2) := fun p ↦ ⟨p.fst.val, by have := p.lt; omega⟩
  have hr : ∀ {p q : ShiftPoset 5}, p < q → r p < r q := fun {p q} hpq ↦ by
    have h1 := (shiftPoset_lt_iff p q).mp hpq
    have h2' : p.fst < p.snd := p.lt
    exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le h2' h1)
  let p0 : ShiftPoset 5 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
  let p1 : ShiftPoset 5 := ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩
  have hedge : ∃ x y : ShiftPoset 5, x ⋖ y := ⟨p0, p1, (shiftPoset_covBy_iff p0 p1).mpr rfl⟩
  have hnotcol : ¬ (SimpleGraph.hasse (ShiftPoset 5)).Colorable (2 ^ (2 - 1)) := by
    rintro ⟨c⟩
    have hb := shiftPoset_hasse_coloring_bound c
    simp at hb
  exact exact_involution_width_of_chromatic_height_match h2 (m := 2) (by decide) r hr hedge hnotcol

end ChromaticAndShift

/-! ### 5. Theorem 3: Refuting the Chromatic Upper Bound (`SplitBlowSub Q d`) -/

section BipartiteCounterexample

/-- The split-blowup subdivision poset `SplitBlowSub Q d`:
vertices are copies `vert u s` (`u ∈ Q`, `s : Fin d → Bool`) and subdivision nodes
`mid e i b` (`e = (u ⋖ v)`, `i : Fin d`, `b : Bool`). -/
inductive SplitBlowSub (Q : Type*) [PartialOrder Q] (d : ℕ) where
  | vert (u : Q) (s : Fin d → Bool) : SplitBlowSub Q d
  | mid (e : {e : Q × Q // e.1 ⋖ e.2}) (i : Fin d) (b : Bool) : SplitBlowSub Q d

namespace SplitBlowSub

section OrderDef

variable {Q : Type*} [PartialOrder Q] {d : ℕ}

def toSumEquiv (Q : Type*) [PartialOrder Q] (d : ℕ) :
    SplitBlowSub Q d ≃ (Q × (Fin d → Bool)) ⊕ ({e : Q × Q // e.1 ⋖ e.2} × Fin d × Bool) where
  toFun
    | vert u s => Sum.inl (u, s)
    | mid e i b => Sum.inr (e, i, b)
  invFun
    | Sum.inl (u, s) => vert u s
    | Sum.inr (e, i, b) => mid e i b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨u, s⟩ | ⟨e, i, b⟩ <;> rfl

noncomputable instance instFintype [Fintype Q] : Fintype (SplitBlowSub Q d) :=
  letI : DecidablePred (fun e : Q × Q ↦ e.1 ⋖ e.2) := Classical.decPred _
  Fintype.ofEquiv _ (toSumEquiv Q d).symm

/-- Strict order relation on `SplitBlowSub Q d`. -/
def ltRel : SplitBlowSub Q d → SplitBlowSub Q d → Prop
  | vert u s, vert v t => (u < v ∧ ¬ (u ⋖ v)) ∨ (u ⋖ v ∧ s ≠ t)
  | vert u s, mid e i b => u < e.1.1 ∨ (u = e.1.1 ∧ s i = b)
  | mid e i b, vert v t => e.1.2 < v ∨ (e.1.2 = v ∧ t i ≠ b)
  | mid e i b, mid e' j c => e.1.2 < e'.1.1 ∨ (e.1.2 = e'.1.1 ∧ (i, b) ≠ (j, c))

private theorem ltRel_irrefl (x : SplitBlowSub Q d) : ¬ ltRel x x := by
  cases x with
  | vert u s =>
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact lt_irrefl u h
    · exact lt_irrefl u h.1
  | mid e i b =>
    rintro (h | ⟨h, _⟩)
    · exact lt_irrefl e.1.1 (e.2.1.trans h)
    · exact lt_irrefl e.1.1 (h ▸ e.2.1)

private theorem ltRel_trans {x y z : SplitBlowSub Q d} (hxy : ltRel x y) (hyz : ltRel y z) :
    ltRel x z := by
  cases x with
  | vert u s =>
    cases y with
    | vert v t =>
      cases z with
      | vert w r =>
        have huv : u < v := hxy.elim And.left (fun h ↦ h.1.1)
        have hvw : v < w := hyz.elim And.left (fun h ↦ h.1.1)
        exact Or.inl ⟨huv.trans hvw, fun hcov ↦ hcov.2 huv hvw⟩
      | mid e₂ i₂ b₂ =>
        have huv : u < v := hxy.elim And.left (fun h ↦ h.1.1)
        have hve : v ≤ e₂.1.1 := hyz.elim le_of_lt (fun h ↦ h.1.le)
        exact Or.inl (lt_of_lt_of_le huv hve)
    | mid e₁ i₁ b₁ =>
      cases z with
      | vert w r =>
        rcases hxy with hu_lt | ⟨rfl, hs⟩
        · have h1 : e₁.1.2 ≤ w := hyz.elim le_of_lt (fun h ↦ h.1.le)
          have h2 : u < e₁.1.2 := hu_lt.trans e₁.2.1
          exact Or.inl ⟨lt_of_lt_of_le h2 h1, fun hcov ↦ hcov.2 hu_lt (lt_of_lt_of_le e₁.2.1 h1)⟩
        · rcases hyz with he_lt | ⟨rfl, hr⟩
          · exact Or.inl ⟨e₁.2.1.trans he_lt, fun hcov ↦ hcov.2 e₁.2.1 he_lt⟩
          · exact Or.inr ⟨e₁.2, fun hsr ↦ hr (hsr ▸ hs)⟩
      | mid e₂ i₂ b₂ =>
        have hu : u ≤ e₁.1.1 := hxy.elim le_of_lt (fun h ↦ h.1.le)
        have he : e₁.1.2 ≤ e₂.1.1 := hyz.elim le_of_lt (fun h ↦ h.1.le)
        exact Or.inl (lt_of_le_of_lt hu (lt_of_lt_of_le e₁.2.1 he))
  | mid e i b =>
    cases y with
    | vert v t =>
      cases z with
      | vert w r =>
        have he : e.1.2 ≤ v := hxy.elim le_of_lt (fun h ↦ h.1.le)
        have hvw : v < w := hyz.elim And.left (fun h ↦ h.1.1)
        exact Or.inl (lt_of_le_of_lt he hvw)
      | mid e₂ i₂ b₂ =>
        rcases hxy with he_lt | ⟨rfl, ht⟩
        · have hve : v ≤ e₂.1.1 := hyz.elim le_of_lt (fun h ↦ h.1.le)
          exact Or.inl (lt_of_lt_of_le he_lt hve)
        · rcases hyz with hv_lt | ⟨hv_eq, hti₂⟩
          · exact Or.inl hv_lt
          · refine Or.inr ⟨hv_eq, fun hpair ↦ ?_⟩
            rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            exact ht hti₂
    | mid e₁ i₁ b₁ =>
      cases z with
      | vert w r =>
        have h1 : e.1.2 ≤ e₁.1.1 := hxy.elim le_of_lt (fun h ↦ h.1.le)
        have h2 : e₁.1.2 ≤ w := hyz.elim le_of_lt (fun h ↦ h.1.le)
        exact Or.inl (lt_of_le_of_lt h1 (lt_of_lt_of_le e₁.2.1 h2))
      | mid e₂ i₂ b₂ =>
        have h1 : e.1.2 ≤ e₁.1.1 := hxy.elim le_of_lt (fun h ↦ h.1.le)
        have h2 : e₁.1.2 ≤ e₂.1.1 := hyz.elim le_of_lt (fun h ↦ h.1.le)
        exact Or.inl (lt_of_le_of_lt h1 (lt_of_lt_of_le e₁.2.1 h2))

instance : PartialOrder (SplitBlowSub Q d) where
  le x y := x = y ∨ ltRel x y
  lt x y := ltRel x y
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (ltRel_trans hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact (ltRel_irrefl x (ltRel_trans hxy hyx)).elim
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hyx)
      · exact ltRel_irrefl _ h
      · exact ltRel_irrefl _ (ltRel_trans h hyx)
    · rintro ⟨rfl | h, hnyx⟩
      · exact (hnyx (Or.inl rfl)).elim
      · exact h

theorem lt_iff (x y : SplitBlowSub Q d) : x < y ↔ ltRel x y := Iff.rfl

private theorem exists_ne_two_bool_fun (hd : 2 ≤ d) (s t : Fin d → Bool) :
    ∃ r : Fin d → Bool, r ≠ s ∧ r ≠ t := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let r : Fin d → Bool := fun i ↦ if i = i0 then !s i0 else if i = i1 then !t i1 else false
  refine ⟨r, ?_, ?_⟩
  · intro hrs
    have h := congrFun hrs i0
    simp [r] at h
  · intro hrt
    have h := congrFun hrt i1
    simp [r, h01.symm] at h

/-- Every covering edge in `SplitBlowSub Q d` (`d ≥ 2`) crosses between `vert` and `mid`,
so `H(SplitBlowSub Q d)` is `2`-colorable. -/
theorem hasse_colorable_two (hd : 2 ≤ d) :
    (SimpleGraph.hasse (SplitBlowSub Q d)).Colorable 2 := by
  let col : SplitBlowSub Q d → Fin 2
    | vert _ _ => 0
    | mid _ _ _ => 1
  have hnot_cov_vert : ∀ (u v : Q) (s t : Fin d → Bool),
      ¬ (vert u s ⋖ vert v t) := by
    intro u v s t hcov
    have hlt : ltRel (vert u s) (vert v t) := hcov.1
    rcases hlt with ⟨huv, hncov⟩ | ⟨huv_cov, hst⟩
    · have hmid : ∃ w : Q, u < w ∧ w < v := by
        by_contra h
        exact hncov ⟨huv, fun w huw hwv ↦ h ⟨w, huw, hwv⟩⟩
      rcases hmid with ⟨w, huw, hwv⟩
      obtain ⟨r, hrs, hrt⟩ := exists_ne_two_bool_fun hd s t
      have h1 : vert u s < vert w r := by
        by_cases h : u ⋖ w
        · exact Or.inr ⟨h, hrs.symm⟩
        · exact Or.inl ⟨huw, h⟩
      have h2 : vert w r < vert v t := by
        by_cases h : w ⋖ v
        · exact Or.inr ⟨h, hrt⟩
        · exact Or.inl ⟨hwv, h⟩
      exact hcov.2 h1 h2
    · have hne_coord : ∃ i : Fin d, s i ≠ t i := by
        by_contra h
        exact hst (funext fun i ↦ by by_contra hi; exact h ⟨i, hi⟩)
      rcases hne_coord with ⟨i, hi⟩
      let e : {e : Q × Q // e.1 ⋖ e.2} := ⟨(u, v), huv_cov⟩
      have h1 : vert u s < mid e i (s i) := Or.inr ⟨rfl, rfl⟩
      have h2 : mid e i (s i) < vert v t := Or.inr ⟨rfl, hi.symm⟩
      exact hcov.2 h1 h2
  have hnot_cov_mid : ∀ (e e' : {e : Q × Q // e.1 ⋖ e.2}) (i j : Fin d) (b c : Bool),
      ¬ (mid e i b ⋖ mid e' j c) := by
    intro e e' i j b c hcov
    have hlt : ltRel (mid e i b) (mid e' j c) := hcov.1
    rcases hlt with he_lt | ⟨he_eq, hpair⟩
    · let t : Fin d → Bool := fun _ ↦ !b
      have h1 : mid e i b < vert e.1.2 t := Or.inr ⟨rfl, by simp [t]⟩
      have h2 : vert e.1.2 t < mid e' j c := Or.inl he_lt
      exact hcov.2 h1 h2
    · let t : Fin d → Bool := fun k ↦ if k = j then c else !b
      have hti : t i ≠ b := by
        by_cases hij : i = j
        · subst hij
          simp only [t, ite_true]
          intro hcb
          exact hpair (Prod.ext rfl hcb.symm)
        · simp [t, hij]
      have htj : t j = c := by simp [t]
      have h1 : mid e i b < vert e.1.2 t := Or.inr ⟨rfl, hti⟩
      have h2 : vert e.1.2 t < mid e' j c := Or.inr ⟨he_eq, htj⟩
      exact hcov.2 h1 h2
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hadj
  have hcov_ne : ∀ {a b : SplitBlowSub Q d}, a ⋖ b → col a ≠ col b := by
    intro a b hab
    cases a with
    | vert u s =>
      cases b with
      | vert v t => exact (hnot_cov_vert u v s t hab).elim
      | mid e' j c => change (0 : Fin 2) ≠ 1; decide
    | mid e i b' =>
      cases b with
      | vert v t => change (1 : Fin 2) ≠ 0; decide
      | mid e' j c => exact (hnot_cov_mid e e' i j b' c hab).elim
  rcases SimpleGraph.hasse_adj.mp hadj with hxy | hyx
  · exact hcov_ne hxy
  · exact (hcov_ne hyx).symm

/-- If `Q` has a covering edge and `1 ≤ d`, then `SplitBlowSub Q d` has a covering edge,
so `H(SplitBlowSub Q d)` is not `1`-colorable (hence `χ = 2`). -/
theorem exists_covBy (hd : 1 ≤ d) (hedge : ∃ u v : Q, u ⋖ v) :
    ∃ x y : SplitBlowSub Q d, x ⋖ y := by
  rcases hedge with ⟨u, v, huv⟩
  let e : {e : Q × Q // e.1 ⋖ e.2} := ⟨(u, v), huv⟩
  let s : Fin d → Bool := fun _ ↦ false
  let i0 : Fin d := ⟨0, by omega⟩
  refine ⟨vert u s, mid e i0 false, Or.inr ⟨rfl, rfl⟩, ?_⟩
  intro z hxz hzy
  cases z with
  | vert w r =>
    have huw : u < w := hxz.elim And.left (fun h ↦ h.1.1)
    have hwu : w ≤ u := hzy.elim le_of_lt (fun h ↦ h.1.le)
    exact not_lt_of_ge hwu huw
  | mid e' j c =>
    have hue' : u ≤ e'.1.1 := hxz.elim le_of_lt (fun h ↦ h.1.le)
    have he'u : e'.1.2 ≤ u := hzy.elim le_of_lt (fun h ↦ h.1.le)
    exact lt_irrefl u (lt_of_le_of_lt hue' (lt_of_lt_of_le e'.2.1 he'u))

theorem hasse_not_colorable_one (hd : 1 ≤ d) (hedge : ∃ u v : Q, u ⋖ v) :
    ¬ (SimpleGraph.hasse (SplitBlowSub Q d)).Colorable 1 := by
  rintro ⟨c⟩
  rcases exists_covBy (d := d) hd hedge with ⟨x, y, hxy⟩
  have hadj : (SimpleGraph.hasse (SplitBlowSub Q d)).Adj x y :=
    SimpleGraph.hasse_adj.mpr (Or.inl hxy)
  exact c.valid hadj (Subsingleton.elim _ _)

/-- For any covering edge `e = (u ⋖ v)` of `Q`, every strict intermediate between
`vert u s` and `vert v t` in `SplitBlowSub Q d` lies in the `2d`-element bottleneck
`{ mid e i b | (i, b) ∈ Fin d × Bool }`. -/
theorem bottleneck_between_covBy (e : {e : Q × Q // e.1 ⋖ e.2}) (s t : Fin d → Bool)
    (z : SplitBlowSub Q d)
    (h1 : vert e.1.1 s < z)
    (h2 : z < vert e.1.2 t) :
    ∃ p : Fin d × Bool, z = mid e p.1 p.2 := by
  cases z with
  | vert w r =>
    have huw : e.1.1 < w := h1.elim And.left (fun h ↦ h.1.1)
    have hwv : w < e.1.2 := h2.elim And.left (fun h ↦ h.1.1)
    exact (e.2.2 huw hwv).elim
  | mid e' i b =>
    have hle1 : e.1.1 ≤ e'.1.1 := h1.elim le_of_lt (fun h ↦ h.1.le)
    have hle2 : e'.1.2 ≤ e.1.2 := h2.elim le_of_lt (fun h ↦ h.1.le)
    have heq1 : e'.1.1 = e.1.1 := by
      by_contra hne
      have hlt1 : e.1.1 < e'.1.1 := lt_of_le_of_ne hle1 (Ne.symm hne)
      exact e.2.2 hlt1 (lt_of_lt_of_le e'.2.1 hle2)
    have heq2 : e'.1.2 = e.1.2 := by
      by_contra hne
      have hlt2 : e'.1.2 < e.1.2 := lt_of_le_of_ne hle2 hne
      exact e.2.2 (lt_of_le_of_lt hle1 e'.2.1) hlt2
    have he_eq : e' = e := Subtype.ext (Prod.ext heq1 heq2)
    exact ⟨(i, b), by subst he_eq; rfl⟩

end OrderDef

end SplitBlowSub

private theorem sq_lt_two_pow : ∀ d : ℕ, 5 ≤ d → d * d < 2 ^ d
  | 0, hd => by omega
  | 1, hd => by omega
  | 2, hd => by omega
  | 3, hd => by omega
  | 4, hd => by omega
  | 5, _ => by decide
  | d + 6, _ => by
    have hd5 : 5 ≤ d + 5 := by omega
    have ih := sq_lt_two_pow (d + 5) hd5
    have h5d : 5 * (d + 5) ≤ (d + 5) * (d + 5) := Nat.mul_le_mul_right (d + 5) hd5
    have hlin : 2 * (d + 5) + 1 < (d + 5) * (d + 5) := by
      calc 2 * (d + 5) + 1 < 5 * (d + 5) := by omega
        _ ≤ (d + 5) * (d + 5) := h5d
    calc (d + 6) * (d + 6) = (d + 5) * (d + 5) + (2 * (d + 5) + 1) := by ring
      _ < (d + 5) * (d + 5) + (d + 5) * (d + 5) := Nat.add_lt_add_left hlin _
      _ = 2 * ((d + 5) * (d + 5)) := by ring
      _ < 2 * 2 ^ (d + 5) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (d + 6) := (pow_succ' 2 (d + 5)).symm

section SplitBlowSubMain
open scoped Classical

/-- **Theorem 3a (Explicit Lower Bound on `SplitBlowSub Q d`)**:
If `Q` is a finite poset whose Hasse graph is not `2 ^ (k - 1)`-colorable (`k ≥ 1`), and
`d = max 5 (|E(Q)| * 2 ^ (k - 1) * (2 * k + 1) + 1)`, then over any field `K` with `char K ≠ 2`,
`zeta K (SplitBlowSub Q d)` cannot be written as a product of `k` involutions. -/
theorem splitBlowSub_zeta_not_isProdInvolutions
    {K Q : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [Fintype Q] [PartialOrder Q] [DecidableEq Q] [DecidableRel (· ≤ · : Q → Q → Prop)]
    (k : ℕ) (hk1 : 1 ≤ k)
    (hnotcol : ¬ (SimpleGraph.hasse Q).Colorable (2 ^ (k - 1))) :
    ¬ IsProdInvolutions
      (zeta K (SplitBlowSub Q
        (max 5 (Fintype.card {e : Q × Q // e.1 ⋖ e.2} * 2 ^ (k - 1) * (2 * k + 1) + 1)))) k := by
  let E := {e : Q × Q // e.1 ⋖ e.2}
  let d := max 5 (Fintype.card E * 2 ^ (k - 1) * (2 * k + 1) + 1)
  let P := SplitBlowSub Q d
  let B := Fin d → Bool
  intro hprod
  rcases hprod with ⟨L, hlen, hL, hzeta⟩
  have hlen1 : 1 ≤ L.length := by omega
  let σ : P → (Fin (k - 1) → Bool) := fun x i ↦
    decide ((L[i.1]'(by omega)) x x = 1)
  -- Step 1: For each `s : B`, `u ↦ σ (vert u s)` is not a proper coloring of `H(Q)`.
  have hex_edge : ∀ s : B, ∃ e : E, σ (SplitBlowSub.vert e.1.1 s) = σ (SplitBlowSub.vert e.1.2 s) := by
    intro s
    by_contra h
    let eFin : (Fin (k - 1) → Bool) ≃ Fin (2 ^ (k - 1)) :=
      Fintype.equivFinOfCardEq (by simp)
    apply hnotcol
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ eFin (σ (SplitBlowSub.vert u s))) ?_⟩
    intro u v hadj
    rcases SimpleGraph.hasse_adj.mp hadj with huv | hvu
    · exact eFin.injective.ne (fun heq ↦ h ⟨⟨(u, v), huv⟩, heq⟩)
    · exact eFin.injective.ne (fun heq ↦ h ⟨⟨(v, u), hvu⟩, heq.symm⟩)
  choose eOf heOf using hex_edge
  let γOf : B → (Fin (k - 1) → Bool) := fun s ↦ σ (SplitBlowSub.vert (eOf s).1.1 s)
  let f : B → E × (Fin (k - 1) → Bool) := fun s ↦ (eOf s, γOf s)
  -- Step 2: Pigeonhole over `E × (Fin (k - 1) → Bool)`.
  have hcard_bound :
      Fintype.card (E × (Fin (k - 1) → Bool)) * (1 + 2 * k * d) < Fintype.card B := by
    have hd5 : 5 ≤ d := le_max_left _ _
    have hdC : Fintype.card E * 2 ^ (k - 1) * (2 * k + 1) + 1 ≤ d := le_max_right _ _
    have hcard_cod : Fintype.card (E × (Fin (k - 1) → Bool)) = Fintype.card E * 2 ^ (k - 1) := by
      simp [Fintype.card_prod]
    have hcard_B : Fintype.card B = 2 ^ d := by simp [B]
    rw [hcard_cod, hcard_B]
    have h1 : 1 + 2 * k * d ≤ (2 * k + 1) * d := by
      calc 1 + 2 * k * d ≤ d + 2 * k * d := Nat.add_le_add_right (by omega) _
        _ = (2 * k + 1) * d := by ring
    have h2' : Fintype.card E * 2 ^ (k - 1) * (1 + 2 * k * d) ≤
        Fintype.card E * 2 ^ (k - 1) * ((2 * k + 1) * d) :=
      Nat.mul_le_mul_left _ h1
    have h3 : Fintype.card E * 2 ^ (k - 1) * ((2 * k + 1) * d) =
        (Fintype.card E * 2 ^ (k - 1) * (2 * k + 1)) * d := by ring
    have h4 : (Fintype.card E * 2 ^ (k - 1) * (2 * k + 1)) * d < d * d :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h5 : d * d < 2 ^ d := sq_lt_two_pow d hd5
    omega
  have hex_fiber :
      ∃ y : E × (Fin (k - 1) → Bool),
        1 + 2 * k * d < (Finset.univ.filter (fun s : B ↦ f s = y)).card := by
    by_contra h'
    push_neg at h'
    have hsum : Fintype.card B =
        ∑ y : E × (Fin (k - 1) → Bool), (Finset.univ.filter (fun s : B ↦ f s = y)).card := by
      simpa [Finset.card_univ] using
        (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset B))
          (t := (Finset.univ : Finset (E × (Fin (k - 1) → Bool)))) (f := f)
          (fun _ _ ↦ Finset.mem_univ _))
    have hle : ∑ y : E × (Fin (k - 1) → Bool),
        (Finset.univ.filter (fun s : B ↦ f s = y)).card ≤
        ∑ _y : E × (Fin (k - 1) → Bool), (1 + 2 * k * d) :=
      Finset.sum_le_sum (fun y _ ↦ h' y)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  obtain ⟨⟨e₀, γ₀⟩, hT₀_card⟩ := hex_fiber
  let T₀ : Finset B := Finset.univ.filter (fun s : B ↦ f s = (e₀, γ₀))
  have hT₀_gt : 1 + 2 * k * d < T₀.card := by
    simpa [T₀] using hT₀_card
  -- Step 3: All elements of `S` and `T` share identical diagonal signs for every `A_i`.
  let S : Finset P := T₀.image (fun s ↦ SplitBlowSub.vert e₀.1.1 s)
  let T : Finset P := T₀.image (fun s ↦ SplitBlowSub.vert e₀.1.2 s)
  let M : Finset P := Finset.univ.image (fun p : Fin d × Bool ↦ SplitBlowSub.mid e₀ p.1 p.2)
  have hT₀_nonempty : T₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hT₀_nonempty
  let x₀ : P := SplitBlowSub.vert e₀.1.1 s₀
  let A : Fin k → IncidenceAlgebra K P := fun i ↦ L[i.1]'(by omega)
  let sSign : Fin k → K := fun i ↦ A i x₀ x₀
  have hσ_eq_of_mem : ∀ x : P, σ x = γ₀ → ∀ i : Fin k, A i x x = sSign i := by
    intro x hσx
    have hσx₀ : σ x₀ = γ₀ := by
      have hf₀ : f s₀ = (e₀, γ₀) := (Finset.mem_filter.mp hs₀).2
      have he₀ : eOf s₀ = e₀ := congrArg Prod.fst hf₀
      have hγ₀ : γOf s₀ = γ₀ := congrArg Prod.snd hf₀
      simpa [x₀, γOf, he₀] using hγ₀
    have hinit : ∀ (j : ℕ) (hj : j < L.length - 1), L[j] x x = L[j] x₀ x₀ := by
      intro j hj
      have hj' : j < k - 1 := by omega
      have hcolj := congrFun (hσx.trans hσx₀.symm) ⟨j, hj'⟩
      simp only [σ, decide_eq_decide] at hcolj
      rcases involution_diag_sq_eq_one (hL _ (List.getElem_mem _)) x with hx1 | hxm1 <;>
      rcases involution_diag_sq_eq_one (hL _ (List.getElem_mem _)) x₀ with hx01 | hx0m1
      · rw [hx1, hx01]
      · exfalso; have := hcolj.mp hx1; rw [this] at hx0m1
        exact one_ne_neg_one_of_two_ne_zero h2 hx0m1
      · exfalso; have := hcolj.mpr hx01; rw [this] at hxm1
        exact one_ne_neg_one_of_two_ne_zero h2 hxm1
      · rw [hxm1, hx0m1]
    have hprod_eq : (L.map (fun B' ↦ B' x x)).prod = (L.map (fun B' ↦ B' x₀ x₀)).prod := by
      rw [← list_prod_diag_ring, ← list_prod_diag_ring, ← hzeta]; simp
    have hne_zero : ∀ B' ∈ L, B' x x ≠ 0 := by
      intro B' hB'
      rcases involution_diag_sq_eq_one (hL B' hB') x with h1 | hm1
      · rw [h1]; exact one_ne_zero
      · rw [hm1]; exact neg_ne_zero.mpr one_ne_zero
    have hlast := list_prod_last_eq_of_init_eq hlen1 x x₀ hprod_eq hne_zero hinit
    intro i
    by_cases hi : i.1 < L.length - 1
    · exact hinit i.1 hi
    · have hi_eq : i.1 = L.length - 1 := by omega
      simp only [A, sSign, hi_eq]
      exact hlast
  have hdiag : ∀ i : Fin k, (∀ x ∈ S, A i x x = sSign i) ∧ (∀ y ∈ T, A i y y = sSign i) := by
    intro i
    constructor
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      have hfs : f s = (e₀, γ₀) := (Finset.mem_filter.mp hs).2
      have hes : eOf s = e₀ := congrArg Prod.fst hfs
      have hγs : γOf s = γ₀ := congrArg Prod.snd hfs
      exact hσ_eq_of_mem _ (by simpa [γOf, hes] using hγs) i
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      have hfs : f s = (e₀, γ₀) := (Finset.mem_filter.mp hs).2
      have hes : eOf s = e₀ := congrArg Prod.fst hfs
      have hγs : γOf s = γ₀ := congrArg Prod.snd hfs
      have hσy : σ (SplitBlowSub.vert e₀.1.2 s) = γ₀ := by
        calc σ (SplitBlowSub.vert e₀.1.2 s) = σ (SplitBlowSub.vert (eOf s).1.2 s) := by rw [hes]
          _ = σ (SplitBlowSub.vert (eOf s).1.1 s) := (heOf s).symm
          _ = γ₀ := hγs
      exact hσ_eq_of_mem _ hσy i
  -- Step 4: Apply Theorem 2 (bottleneck rank bound) and the `J - I` rank lemma.
  have hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact e₀.2.ne (SplitBlowSub.vert.inj hxy).1
  have hSM : Disjoint S M := by
    rw [Finset.disjoint_left]
    intro x hx hxM
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hxM with ⟨p, _, hp⟩
    cases hp
  have hTM : Disjoint T M := by
    rw [Finset.disjoint_left]
    intro y hy hyM
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    rcases Finset.mem_image.mp hyM with ⟨p, _, hp⟩
    cases hp
  have hM : ∀ x ∈ S, ∀ y ∈ T, ∀ z : P, x < z → z < y → z ∈ M := by
    intro x hx y hy z hxz hzy
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    obtain ⟨p, rfl⟩ := SplitBlowSub.bottleneck_between_covBy e₀ s t z hxz hzy
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  obtain ⟨p, q, hpq⟩ := bottleneck_outer_product_decomposition (K := K) (P := P) h2
    hST hSM hTM hM k A sSign
    (fun i ↦ hL _ (List.getElem_mem _))
    (fun i ↦ by
      rcases involution_diag_sq_eq_one (hL (L[i.1]'(by omega)) (List.getElem_mem (by omega))) x₀ with h1 | hm1
      · simp [sSign, A, h1]
      · simp [sSign, A, hm1])
    hdiag
  have hofFn : List.ofFn A = L := by
    refine List.ext_getElem (by simp [hlen]) ?_
    intro j hj1 hj2
    simp [A]
  have hJI : ∀ s t : {s : B // s ∈ T₀},
      (if s = t then (0 : K) else 1) =
        ∑ r : Fin k × {m : P // m ∈ M},
          p r (SplitBlowSub.vert e₀.1.1 s.1) * q r (SplitBlowSub.vert e₀.1.2 t.1) := by
    intro s t
    have hval := hpq (SplitBlowSub.vert e₀.1.1 s.1) (Finset.mem_image_of_mem _ s.2)
      (SplitBlowSub.vert e₀.1.2 t.1) (Finset.mem_image_of_mem _ t.2)
    rw [hofFn, ← hzeta, zeta_apply] at hval
    rw [← hval]
    by_cases hst : s = t
    · subst hst
      rw [if_pos rfl, if_neg]
      rintro (heq | hlt)
      · exact e₀.2.ne (SplitBlowSub.vert.inj heq).1
      · rcases hlt with ⟨_, hncov⟩ | ⟨_, hne⟩
        · exact hncov e₀.2
        · exact hne rfl
    · have hst_val : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
      have hle_st : SplitBlowSub.vert e₀.1.1 s.1 ≤ SplitBlowSub.vert e₀.1.2 t.1 :=
        Or.inr (Or.inr ⟨e₀.2, hst_val⟩)
      rw [if_neg hst, if_pos hle_st]
  have hrank := card_le_one_add_of_offDiag_outer_product (K := K) hJI
  have hcard_T₀ : Fintype.card {s : B // s ∈ T₀} = T₀.card := Fintype.card_coe T₀
  have hcard_M : M.card ≤ 2 * d := by
    calc M.card ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_image_le
      _ = d * 2 := by simp [Fintype.card_prod]
      _ = 2 * d := mul_comm d 2
  have hcard_idx : Fintype.card (Fin k × {m : P // m ∈ M}) ≤ 2 * k * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    calc k * M.card ≤ k * (2 * d) := Nat.mul_le_mul_left k hcard_M
      _ = 2 * k * d := by ring
  rw [hcard_T₀] at hrank
  omega

/-- **Theorem 3b (Unbounded Involution Width on Bipartite Hasse Graphs)**:
For every field `K` with `char K ≠ 2` and every `k : ℕ`, there exists a finite poset `P` whose
Hasse graph has chromatic number `2` (`Colorable 2 ∧ ¬ Colorable 1`) yet `zeta K P ∈ I(P, K)`
cannot be written as a product of `k` or fewer involutions. -/
theorem bipartite_hasse_involution_width_unbounded
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop)),
      (SimpleGraph.hasse P).Colorable 2 ∧
      ¬ (SimpleGraph.hasse P).Colorable 1 ∧
      ¬ IsProdInvolutionsLe (zeta K P) k := by
  let m := max 1 k
  let n := 2 ^ (2 ^ (m - 1)) + 1
  let Q := ShiftPoset n
  let E := {e : Q × Q // e.1 ⋖ e.2}
  let d := max 5 (Fintype.card E * 2 ^ (m - 1) * (2 * m + 1) + 1)
  let P := SplitBlowSub Q d
  have hm1 : 1 ≤ m := le_max_left 1 k
  have hkm : k ≤ m := le_max_right 1 k
  have hd5 : 5 ≤ d := le_max_left _ _
  have hn3 : 3 ≤ n := by
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have h2' : 2 ≤ 2 ^ (2 ^ (m - 1)) := Nat.pow_le_pow_right (n := 2) (by decide) h1
    omega
  have hQ_edge : ∃ u v : Q, u ⋖ v := by
    let p0 : Q := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩
    let p1 : Q := ⟨⟨1, by omega⟩, ⟨2, by omega⟩, Fin.mk_lt_mk.mpr Nat.one_lt_two⟩
    exact ⟨p0, p1, (shiftPoset_covBy_iff p0 p1).mpr rfl⟩
  have hQ_notcol : ¬ (SimpleGraph.hasse Q).Colorable (2 ^ (m - 1)) := by
    rintro ⟨c⟩
    have hb := shiftPoset_hasse_coloring_bound c
    rw [Fintype.card_fin] at hb
    omega
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    SplitBlowSub.hasse_colorable_two (by omega),
    SplitBlowSub.hasse_not_colorable_one (by omega) hQ_edge, ?_⟩
  rintro ⟨r, hrk, hrprod⟩
  have hrm : r ≤ m := le_trans hrk hkm
  rcases hrprod with ⟨L, rfl, hL, hzeta⟩
  -- Pad `L` with `m - L.length` copies of `1` to obtain a product of `m` involutions.
  have hmprod : IsProdInvolutions (zeta K P) m := by
    refine ⟨L ++ List.replicate (m - L.length) 1, by simp [hrm], ?_, ?_⟩
    · intro A hA
      rcases List.mem_append.mp hA with hA | hA
      · exact hL A hA
      · rw [List.eq_of_mem_replicate hA]; exact one_pow 2
    · simp [hzeta]
  exact splitBlowSub_zeta_not_isProdInvolutions h2 m hm1 hQ_notcol hmprod

end SplitBlowSubMain

end BipartiteCounterexample

/-! ### 6. Theorem 4: Extreme Dichotomy inside `χ(H(P)) = 2` (Eulerian Posets & Boolean Lattice `B_n`) -/

section EulerianAndBoolean

section EulerianChar

variable {R P : Type*} [Ring R] [PartialOrder P] [Fintype P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- Parity sign diagonal `D_ρ(x, x) = (-1)^(ρ x)`. -/
def parityDiag (R : Type*) [Ring R] (ρ : P → ℕ) : IncidenceAlgebra R P :=
  diagonal (fun x ↦ (-1 : R) ^ (ρ x))

private theorem neg_one_pow_mul_self {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, sq, neg_one_mul, neg_neg, one_pow]

theorem parityDiag_sq (ρ : P → ℕ) : (parityDiag R ρ) ^ 2 = 1 := by
  ext x y
  rw [sq, parityDiag, diagonal_mul_apply, diagonal_apply, one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, if_pos rfl, neg_one_pow_mul_self]
  · rw [if_neg hxy, if_neg hxy, mul_zero]

/-- **Theorem 4a (Algebraic & Interval-Sum Eulerian Characterization)**:
Over any unital ring `R` and rank/parity function `ρ : P → ℕ`, the following are equivalent:
1. `(D_ρ * ζ_P) ^ 2 = 1`;
2. `ζ_P * (D_ρ * ζ_P * D_ρ) = 1` (i.e. `μ_P(x, y) = (-1)^(ρ x + ρ y)`);
3. For every `a < b`, `∑_{a ≤ x ≤ b} (-1)^(ρ x) = 0`. -/
theorem eulerian_involution_iff_zeta_inv (ρ : P → ℕ) :
    (parityDiag R ρ * zeta R P) ^ 2 = 1 ↔
      zeta R P * (parityDiag R ρ * zeta R P * parityDiag R ρ) = 1 := by
  have hDD : parityDiag R ρ * parityDiag R ρ = 1 := by rw [← sq, parityDiag_sq]
  constructor
  · intro h
    have h' : parityDiag R ρ * zeta R P * parityDiag R ρ * zeta R P = 1 := by
      simpa [sq, mul_assoc] using h
    calc zeta R P * (parityDiag R ρ * zeta R P * parityDiag R ρ)
        = (parityDiag R ρ * parityDiag R ρ) * zeta R P *
            (parityDiag R ρ * zeta R P * parityDiag R ρ) := by rw [hDD, one_mul]
      _ = parityDiag R ρ * (parityDiag R ρ * zeta R P * parityDiag R ρ * zeta R P) *
            parityDiag R ρ := by simp only [mul_assoc]
      _ = parityDiag R ρ * 1 * parityDiag R ρ := by rw [h']
      _ = 1 := by rw [mul_one, hDD]
  · intro h
    calc (parityDiag R ρ * zeta R P) ^ 2
        = parityDiag R ρ * (zeta R P * (parityDiag R ρ * zeta R P * parityDiag R ρ)) *
            parityDiag R ρ := by
              rw [sq]; simp only [mul_assoc, hDD, mul_one]
      _ = parityDiag R ρ * 1 * parityDiag R ρ := by rw [h]
      _ = 1 := by rw [mul_one, hDD]

theorem eulerian_involution_iff_interval_sum (ρ : P → ℕ) :
    (parityDiag R ρ * zeta R P) ^ 2 = 1 ↔
      ∀ a b : P, a < b → ∑ x ∈ Finset.univ.filter (fun x ↦ a ≤ x ∧ x ≤ b), (-1 : R) ^ ρ x = 0 := by
  rw [eulerian_involution_iff_zeta_inv]
  have hentry : ∀ a b : P,
      (zeta R P * (parityDiag R ρ * zeta R P * parityDiag R ρ)) a b =
        (∑ x ∈ Finset.univ.filter (fun x ↦ a ≤ x ∧ x ≤ b), (-1 : R) ^ ρ x) * (-1 : R) ^ ρ b := by
    intro a b
    rw [mul_apply, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [mul_diagonal_apply, parityDiag, diagonal_mul_apply, zeta_apply]
    by_cases hax : a ≤ x <;> by_cases hxb : x ≤ b <;> simp [hax, hxb]
  have hunit : ∀ (c : R) (k : ℕ), c * (-1 : R) ^ k = 0 ↔ c = 0 := by
    intro c k
    constructor
    · intro h
      have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := neg_one_pow_mul_self k
      calc c = c * 1 := (mul_one c).symm
        _ = c * ((-1 : R) ^ k * (-1 : R) ^ k) := by rw [hsq]
        _ = (c * (-1 : R) ^ k) * (-1 : R) ^ k := (mul_assoc _ _ _).symm
        _ = 0 := by rw [h, zero_mul]
    · intro h; rw [h, zero_mul]
  constructor
  · intro h a b hab
    have heq := congrFun (congrFun (congrArg IncidenceAlgebra.toFun h) a) b
    rw [hentry, one_apply, if_neg (ne_of_lt hab)] at heq
    exact (hunit _ _).mp heq
  · intro hsum
    ext a b
    rw [hentry, one_apply]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      have hfilt : Finset.univ.filter (fun x : P ↦ a ≤ x ∧ x ≤ a) = {a} := by
        ext x; simp [le_antisymm_iff, and_comm]
      rw [hfilt, Finset.sum_singleton, neg_one_pow_mul_self]
    · rw [if_neg hab]
      by_cases hle : a ≤ b
      · rw [hsum a b (lt_of_le_of_ne hle hab), zero_mul]
      · have hfilt : Finset.univ.filter (fun x : P ↦ a ≤ x ∧ x ≤ b) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hax hxb; exact hle (hax.trans hxb)
        rw [hfilt, Finset.sum_empty, zero_mul]

/-- Every Eulerian poset satisfies `IsProdInvolutions (zeta R P) 2` over any unital ring `R`. -/
theorem isProdInvolutions_two_of_eulerian (ρ : P → ℕ)
    (heul : ∀ a b : P, a < b →
      ∑ x ∈ Finset.univ.filter (fun x ↦ a ≤ x ∧ x ≤ b), (-1 : R) ^ ρ x = 0) :
    IsProdInvolutions (zeta R P) 2 := by
  have h1 : (parityDiag R ρ) ^ 2 = 1 := parityDiag_sq ρ
  have h2 : (parityDiag R ρ * zeta R P) ^ 2 = 1 :=
    (eulerian_involution_iff_interval_sum ρ).mpr heul
  refine ⟨[parityDiag R ρ, parityDiag R ρ * zeta R P], rfl, ?_, ?_⟩
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact h1
    · rw [List.mem_singleton.mp hA]; exact h2
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    have hDD : parityDiag R ρ * parityDiag R ρ = 1 := by rw [← sq, h1]
    rw [hDD, one_mul]

end EulerianChar

section BooleanLattice

private theorem sum_powerset_neg_one_pow_card {R α : Type*} [Ring R] [DecidableEq α]
    {t : Finset α} (ht : t.Nonempty) :
    ∑ s ∈ t.powerset, (-1 : R) ^ s.card = 0 := by
  rcases ht with ⟨u, hu⟩
  let t' := t.erase u
  have hu' : u ∉ t' := Finset.notMem_erase u t
  have hpow : t.powerset = t'.powerset ∪ t'.powerset.image (insert u) := by
    rw [← Finset.insert_erase hu, Finset.powerset_insert]
  have hdisj : Disjoint t'.powerset (t'.powerset.image (insert u)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_powerset] at hs1
    rcases Finset.mem_image.mp hs2 with ⟨s', _, rfl⟩
    exact hu' (hs1 (Finset.mem_insert_self u s'))
  rw [hpow, Finset.sum_union hdisj, Finset.sum_image]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hus : u ∉ s := fun h ↦ hu' (Finset.mem_powerset.mp hs h)
    rw [Finset.card_insert_of_notMem hus, pow_succ, mul_neg_one, add_neg_cancel]
  · intro s₁ hs₁ s₂ hs₂ heq
    have hu₁ : u ∉ s₁ := fun h ↦ hu' (Finset.mem_powerset.mp hs₁ h)
    have hu₂ : u ∉ s₂ := fun h ↦ hu' (Finset.mem_powerset.mp hs₂ h)
    calc s₁ = (insert u s₁).erase u := (Finset.erase_insert hu₁).symm
      _ = (insert u s₂).erase u := by rw [heq]
      _ = s₂ := Finset.erase_insert hu₂

private theorem finset_covBy_card {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⋖ t) :
    t.card = s.card + 1 := by
  have hss : s ⊂ t := h.1
  obtain ⟨a, hat, has⟩ := Finset.exists_of_ssubset hss
  have h1 : s < insert a s := Finset.ssubset_insert has
  have h2 : insert a s ⊆ t := Finset.insert_subset_iff.mpr ⟨hat, hss.subset⟩
  have heq : insert a s = t := by
    by_contra hne
    exact h.2 h1 (lt_of_le_of_ne h2 hne)
  rw [← heq, Finset.card_insert_of_notMem has]

/-- **Theorem 4b (Boolean Lattice `B_n` Constant Involution Width 2)**:
For every `n ≥ 1` and every unital ring `R` with `(2 : R) ≠ 0`, the Boolean lattice
`B_n = Finset (Fin n)` has:
1. A strict chain of length `n + 1` (unbounded height);
2. Bipartite Hasse graph (`χ(H(B_n)) = 2`);
3. Exact constant involution width `2` for `zeta R (Finset (Fin n))` — contrasting sharply with
   Theorem 3 inside the same class `χ(H(P)) = 2`. -/
theorem booleanLattice_eulerian_exact_width_two
    {R : Type*} [Ring R] (h2 : (2 : R) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (∃ c : Fin (n + 1) → Finset (Fin n), StrictMono c) ∧
    (SimpleGraph.hasse (Finset (Fin n))).Colorable 2 ∧
    ¬ (SimpleGraph.hasse (Finset (Fin n))).Colorable 1 ∧
    IsProdInvolutions (zeta R (Finset (Fin n))) 2 ∧
    ¬ IsProdInvolutionsLe (zeta R (Finset (Fin n))) 1 := by
  -- 1. Strict chain of length `n + 1`.
  let chain : Fin (n + 1) → Finset (Fin n) := fun k ↦
    Finset.univ.filter (fun j : Fin n ↦ j.val < k.val)
  have hchain : StrictMono chain := by
    intro a b hab
    change chain a ⊂ chain b
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · simp only [chain, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_trans hx hab
    · let j : Fin n := ⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
      have hjb : j ∈ chain b := by simp [chain, j, hab]
      rw [← heq] at hjb
      simp [chain, j] at hjb
  -- 2. Bipartite Hasse graph (`χ = 2`).
  have hcol2 : (SimpleGraph.hasse (Finset (Fin n))).Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun s : Finset (Fin n) ↦ ⟨s.card % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro s t hadj heq
    have hmod : s.card % 2 = t.card % 2 := congrArg Fin.val heq
    rcases SimpleGraph.hasse_adj.mp hadj with hst | hts
    · have hc := finset_covBy_card hst; omega
    · have hc := finset_covBy_card hts; omega
  let e0 : Fin n := ⟨0, hn⟩
  have hcov0 : (∅ : Finset (Fin n)) ⋖ {e0} := by
    refine ⟨Finset.empty_ssubset.mpr (Finset.singleton_nonempty e0), fun z h1 h2 ↦ ?_⟩
    have hc1 : 0 < z.card := by simpa using Finset.card_lt_card h1
    have hc2 : z.card < 1 := by simpa using Finset.card_lt_card h2
    omega
  have hnotcol1 : ¬ (SimpleGraph.hasse (Finset (Fin n))).Colorable 1 := by
    rintro ⟨c⟩
    have hadj : (SimpleGraph.hasse (Finset (Fin n))).Adj ∅ {e0} :=
      SimpleGraph.hasse_adj.mpr (Or.inl hcov0)
    exact c.valid hadj (Subsingleton.elim _ _)
  -- 3. Eulerian condition ⇒ `IsProdInvolutions (zeta R B_n) 2`.
  have heul : ∀ a b : Finset (Fin n), a < b →
      ∑ x ∈ Finset.univ.filter (fun x ↦ a ≤ x ∧ x ≤ b), (-1 : R) ^ x.card = 0 := by
    intro a b hab
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) ↦ a ≤ x ∧ x ≤ b), (-1 : R) ^ x.card =
          ∑ s ∈ (b \ a).powerset, (-1 : R) ^ a.card * (-1 : R) ^ s.card := by
      refine Finset.sum_bij (fun x _ ↦ x \ a) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hx.2 Subset.rfl
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        calc x₁ = a ∪ (x₁ \ a) := (Finset.union_sdiff_of_subset hx₁.1).symm
          _ = a ∪ (x₂ \ a) := by rw [heq]
          _ = x₂ := Finset.union_sdiff_of_subset hx₂.1
      · intro s hs
        rw [Finset.mem_powerset] at hs
        refine ⟨a ∪ s, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Finset.subset_union_left, Finset.union_subset hab.le (hs.trans Finset.sdiff_subset)⟩
        · have hdisj : Disjoint s a :=
            Disjoint.mono_left hs Finset.sdiff_disjoint
          rw [Finset.union_sdiff_cancel_left hdisj.symm]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hdisj : Disjoint a (x \ a) := Finset.disjoint_sdiff
        have hcard : x.card = a.card + (x \ a).card := by
          rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hx.1]
        rw [hcard, pow_add]
    rw [hbij, ← Finset.mul_sum, sum_powerset_neg_one_pow_card (Finset.sdiff_nonempty.mpr hab.not_ge),
      mul_zero]
  have hwidth2 : IsProdInvolutions (zeta R (Finset (Fin n))) 2 :=
    isProdInvolutions_two_of_eulerian Finset.card heul
  -- 4. Not a product of ≤ 1 involution when `(2 : R) ≠ 0`.
  have hnot1 : ¬ IsProdInvolutionsLe (zeta R (Finset (Fin n))) 1 := by
    rintro ⟨m, hm1, L, rfl, hL, hzeta⟩
    match L with
    | [] =>
      have h := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hzeta) ∅) {e0}
      simp only [List.prod_nil, zeta_apply, one_apply, Finset.empty_subset, ite_true] at h
      have hne : (∅ : Finset (Fin n)) ≠ {e0} := hcov0.ne
      rw [if_neg hne] at h
      exact h2 (by rw [← one_add_one_eq_two, h, add_zero])
    | [A] =>
      have hA : A ^ 2 = 1 := hL A List.mem_cons_self
      simp only [List.prod_cons, List.prod_nil, mul_one] at hzeta
      rw [← hzeta, sq] at hA
      have h := congrFun (congrFun (congrArg IncidenceAlgebra.toFun hA) ∅) {e0}
      rw [mul_apply_covBy _ _ hcov0, one_apply, if_neg hcov0.ne] at h
      simp only [zeta_apply, le_refl, Finset.empty_subset, ite_true, mul_one, one_mul] at h
      rw [one_add_one_eq_two] at h
      exact h2 h
    | _ :: _ :: _ => simp at hm1
  exact ⟨⟨chain, hchain⟩, hcol2, hnotcol1, hwidth2, hnot1⟩

end BooleanLattice

end EulerianAndBoolean

end IncidenceAlgebra

/-! ### 7. Non-Degenerate Top-Level Examples -/

/-- Example 1: On `ShiftPoset 5` over `ℚ`, `ζ` has exact involution width `3`
(tight match between Theorem 1a's `1 + ⌈log₂ 4⌉ = 3` and the chromatic lower bound `3`). -/
example :
    IncidenceAlgebra.IsProdInvolutions (IncidenceAlgebra.zeta ℚ (IncidenceAlgebra.ShiftPoset 5)) 3 ∧
    ¬ IncidenceAlgebra.IsProdInvolutionsLe (IncidenceAlgebra.zeta ℚ (IncidenceAlgebra.ShiftPoset 5)) 2 :=
  IncidenceAlgebra.shiftPoset_five_exact_involution_width (K := ℚ) (by norm_num)

/-- Example 2: Explicit bipartite Hasse counterexample for `k = 4` over `ℚ`:
there exists a finite poset `P` with `χ(H(P)) = 2` whose zeta function cannot be factored
into `4` or fewer involutions. -/
example :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop)),
      (SimpleGraph.hasse P).Colorable 2 ∧
      ¬ (SimpleGraph.hasse P).Colorable 1 ∧
      ¬ IncidenceAlgebra.IsProdInvolutionsLe (IncidenceAlgebra.zeta ℚ P) 4 :=
  IncidenceAlgebra.bipartite_hasse_involution_width_unbounded (K := ℚ) (by norm_num) 4

/-- Example 3: On the Boolean lattice `B_5 = Finset (Fin 5)` over the non-field ring `ℤ`,
the poset has height `6`, `χ(H(B_5)) = 2`, and `ζ_{B_5}` has exact constant involution width `2`. -/
example :
    (∃ c : Fin 6 → Finset (Fin 5), StrictMono c) ∧
    (SimpleGraph.hasse (Finset (Fin 5))).Colorable 2 ∧
    ¬ (SimpleGraph.hasse (Finset (Fin 5))).Colorable 1 ∧
    IncidenceAlgebra.IsProdInvolutions (IncidenceAlgebra.zeta ℤ (Finset (Fin 5))) 2 ∧
    ¬ IncidenceAlgebra.IsProdInvolutionsLe (IncidenceAlgebra.zeta ℤ (Finset (Fin 5))) 1 :=
  IncidenceAlgebra.booleanLattice_eulerian_exact_width_two (R := ℤ) (by decide) (n := 5) (by decide)
