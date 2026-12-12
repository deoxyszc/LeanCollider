import HelperD005_1
import HelperD005_2
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Exact Dichotomy for Involution Width of Noncommutative Incidence Algebras:
# Matrix-Ring Collapse, Morita Non-Invariance, All-Characteristic Commutator-Trace Obstruction,
# and Universal Finite-Ring Unboundedness

Pure-Mathlib formalization building incrementally on `HelperD005_1` (`D-005.1`) and
`HelperD005_2` (`D-005.2`):
1. **All-characteristic commutator-trace 2-path obstruction** (`commutator_trace_two_path_obstruction`,
   `uniqLineGraph_colorable_of_constUpper_isProdInvolutions`,
   `involution_width_unbounded_matrix_finite_field`): over any unital ring `R` equipped with a
   cyclic additive homomorphism `τ : R →+ M` (`τ (a * b) = τ (b * a)`) and an idempotent `e ∈ R`
   with `τ e ≠ 0`, any product of `k` involutions equaling `constUpper e` yields a proper
   `|R|^(3k)`-coloring of `uniqLineGraph P`; in particular, `I₁(P, M_n(K))` has unbounded
   involution width for every finite field `K` (including `char K = 2`) and every `n ≥ 1`.
2. **Universal unboundedness over all nontrivial finite unital rings**
   (`involution_width_unbounded_finite_ring`): removing the `CommRing` assumption entirely, via
   maximal two-sided ideal quotient + Wedderburn–Artin + Wedderburn's Little Theorem + functorial
   pushforward, every nontrivial finite unital ring `R` has unbounded involution width over finite
   posets.
3. **Constant involution-width collapse over matrix rings with infinite center**
   (`matrix_involution_width_le_four_even`, `matrix_involution_width_le_six_odd`,
   `matrix_involution_width_le_six`): for every division ring `D` with `Infinite (Subring.center D)`
   (covering all infinite fields of any characteristic, including `char = 2`, and infinite-center
   division rings such as `ℍ`) and every `n ≥ 2`, every unit-diagonal `U ∈ I₁(P, M_n(D))` is a
   product of `≤ 4` involutions (even `n`) and `≤ 6` involutions (odd `n`), via disjoint-spectrum
   Sylvester diagonalization and an all-characteristic division-by-2-free 3-involution factorization.
4. **Unboundedness and exact extremal height functions over arbitrary division rings**
   (`extremal_involution_width_of_height_divisionRing_char_ne_two`,
   `extremal_involution_width_of_height_divisionRing_char_two`,
   `involution_width_unbounded_divisionRing`): exact height functions `1 + ⌈log₂ h⌉` (`char ≠ 2`)
   and `⌈log₂ h⌉` (`char = 2`), establishing unboundedness for `n = 1` over every division ring.
5. **Intrinsic `↔` dichotomy for finite-dimensional simple algebras, Morita non-invariance, and
   sharp field-extension collapse** (`simple_finiteDim_involution_width_bounded_iff`,
   `morita_non_invariance_involution_width`, `field_extension_involution_width_collapse`):
   for a finite-dimensional simple `K`-algebra `A`, uniform boundedness of involution width across
   all finite posets holds **if and only if** `Infinite A ∧ ¬ IsDomain A`.
-/

open Finset

namespace IncidenceAlgebra

/-! ### 1. All-Characteristic Commutator-Trace 2-Path Obstruction -/

section CommutatorTraceObstruction

/-- The unit-diagonal incidence algebra element with constant off-diagonal entry `e` on `x < y`. -/
def constUpper {R P : Type*} [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] [Zero R] [One R] (e : R) :
    IncidenceAlgebra R P where
  toFun a b := if a = b then 1 else if a ≤ b then e else 0
  eq_zero_of_not_le' {a b} hab := by
    have hne : a ≠ b := fun h ↦ hab (h ▸ le_rfl)
    simp [hne, hab]

@[simp]
theorem constUpper_diag {R P : Type*} [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] [Zero R] [One R] (e : R) (x : P) :
    constUpper (P := P) e x x = 1 := by
  simp [constUpper]

theorem constUpper_lt {R P : Type*} [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] [Zero R] [One R] (e : R) {x y : P} (hxy : x < y) :
    constUpper (P := P) e x y = e := by
  simp [constUpper, ne_of_lt hxy, le_of_lt hxy]

theorem mapRingHom_constUpper {R S P : Type*} [Ring R] [Ring S] [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (f : R →+* S) (e : R) :
    mapRingHom (P := P) f (constUpper e) = constUpper (f e) := by
  ext a b
  by_cases h1 : a = b
  · simp [mapRingHom, constUpper, h1]
  · by_cases h2 : a ≤ b <;> simp [mapRingHom, constUpper, h1, h2]

private theorem list_prod_reverse_mul_ring {R : Type*} [Ring R]
    (L : List R) (hL : ∀ a ∈ L, a * a = 1) :
    L.reverse.prod * L.prod = 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      mul_assoc, ← mul_assoc a a, hL a List.mem_cons_self, one_mul]
    exact ih (fun b hb ↦ hL b (List.mem_cons_of_mem _ hb))

private theorem list_prod_mul_reverse_ring {R : Type*} [Ring R]
    (L : List R) (hL : ∀ a ∈ L, a * a = 1) :
    L.prod * L.reverse.prod = 1 := by
  have h := list_prod_reverse_mul_ring L.reverse (fun a ha ↦ hL a (List.mem_reverse.mp ha))
  simpa [List.reverse_reverse] using h

private theorem list_prod_diag_eq_map_prod
    {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (L : List (IncidenceAlgebra R P)) (x : P) :
    L.prod x x = (L.map (fun A ↦ A x x)).prod := by
  induction L with
  | nil => simp
  | cons A t ih =>
    rw [List.prod_cons, mul_apply_diag, ih, List.map_cons, List.prod_cons]

private theorem mul_apply_unique_mid
    {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (f g : IncidenceAlgebra R P) {x y z : P} (hxy : x ⋖ y) (hyz : y ⋖ z)
    (huniq : ∀ w : P, x < w → w < z → w = y) :
    (f * g) x z = f x x * g x z + f x y * g y z + f x z * g z z := by
  rw [mul_apply]
  have hxz : x < z := lt_trans hxy.lt hyz.lt
  have hsub : ({x, y, z} : Finset P) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hxy_ne : x ≠ y := hxy.ne
    have hxz_ne : x ≠ z := ne_of_lt hxz
    have hyz_ne : y ≠ z := hyz.ne
    rw [Finset.sum_insert (by simp [hxy_ne, hxz_ne]),
      Finset.sum_insert (by simp [hyz_ne]), Finset.sum_singleton, add_assoc]
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    by_cases hxw : x ≤ w
    · by_cases hwz : w ≤ z
      · exfalso
        exact hw.2.1 (huniq w (lt_of_le_of_ne hxw (Ne.symm hw.1))
          (lt_of_le_of_ne hwz hw.2.2))
      · rw [g.apply_eq_zero_of_not_le hwz, mul_zero]
    · rw [f.apply_eq_zero_of_not_le hxw, zero_mul]

private theorem list_prod_apply_covBy_general
    {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (L : List (IncidenceAlgebra R P)) {x y : P} (hxy : x ⋖ y) :
    L.prod x y = ∑ i : Fin L.length,
      ((L.take i.1).map (fun A ↦ A x x)).prod * L[i] x y *
      ((L.drop (i.1 + 1)).map (fun A ↦ A y y)).prod := by
  induction L with
  | nil => simp [hxy.ne]
  | cons A t ih =>
    rw [List.prod_cons, mul_apply_covBy _ _ hxy, ih, list_prod_diag_eq_map_prod t y]
    conv_rhs =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.take_zero, List.map_nil, List.prod_nil, one_mul,
      Fin.getElem_fin, List.getElem_cons_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.map_cons, List.prod_cons, List.getElem_cons_succ, Finset.mul_sum,
      mul_assoc]
    rw [add_comm]

private theorem list_prod_apply_unique_mid_general
    {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (L : List (IncidenceAlgebra R P)) {x y z : P} (hxy : x ⋖ y) (hyz : y ⋖ z)
    (huniq : ∀ w : P, x < w → w < z → w = y) :
    L.prod x z =
      (∑ i : Fin L.length,
        ((L.take i.1).map (fun A ↦ A x x)).prod * L[i] x z *
        ((L.drop (i.1 + 1)).map (fun A ↦ A z z)).prod) +
      (∑ i : Fin L.length, ∑ j : Fin L.length,
        if i.1 < j.1 then
          ((L.take i.1).map (fun A ↦ A x x)).prod * L[i] x y *
          (((L.drop (i.1 + 1)).take (j.1 - (i.1 + 1))).map (fun A ↦ A y y)).prod *
          L[j] y z * ((L.drop (j.1 + 1)).map (fun A ↦ A z z)).prod
        else 0) := by
  induction L with
  | nil =>
    have hxz : x ≠ z := ne_of_lt (lt_trans hxy.lt hyz.lt)
    simp [hxz]
  | cons A t ih =>
    rw [List.prod_cons, mul_apply_unique_mid _ _ hxy hyz huniq, ih,
      list_prod_apply_covBy_general t hyz, list_prod_diag_eq_map_prod t z]
    have hsum1 :
        ∑ i : Fin (A :: t).length,
          (((A :: t).take i.1).map (fun B ↦ B x x)).prod * (A :: t)[i] x z *
          (((A :: t).drop (i.1 + 1)).map (fun B ↦ B z z)).prod =
        A x z * (t.map (fun B ↦ B z z)).prod +
        A x x * ∑ i : Fin t.length,
          ((t.take i.1).map (fun B ↦ B x x)).prod * t[i] x z *
          ((t.drop (i.1 + 1)).map (fun B ↦ B z z)).prod := by
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Fin.getElem_fin, List.take_zero, List.map_nil,
        List.prod_nil, one_mul, List.getElem_cons_zero, Nat.zero_add, List.drop_succ_cons,
        List.drop_zero, List.take_succ_cons, List.map_cons, List.prod_cons,
        List.getElem_cons_succ, Finset.mul_sum, mul_assoc]
    have hsum2 :
        ∑ i : Fin (A :: t).length, ∑ j : Fin (A :: t).length,
          (if i.1 < j.1 then
            (((A :: t).take i.1).map (fun B ↦ B x x)).prod * (A :: t)[i] x y *
            ((((A :: t).drop (i.1 + 1)).take (j.1 - (i.1 + 1))).map (fun B ↦ B y y)).prod *
            (A :: t)[j] y z * (((A :: t).drop (j.1 + 1)).map (fun B ↦ B z z)).prod
          else 0) =
        A x y * (∑ j : Fin t.length,
          ((t.take j.1).map (fun B ↦ B y y)).prod * t[j] y z *
          ((t.drop (j.1 + 1)).map (fun B ↦ B z z)).prod) +
        A x x * (∑ i : Fin t.length, ∑ j : Fin t.length,
          if i.1 < j.1 then
            ((t.take i.1).map (fun B ↦ B x x)).prod * t[i] x y *
            (((t.drop (i.1 + 1)).take (j.1 - (i.1 + 1))).map (fun B ↦ B y y)).prod *
            t[j] y z * ((t.drop (j.1 + 1)).map (fun B ↦ B z z)).prod
          else 0) := by
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
          Fin.getElem_fin, Nat.zero_lt_succ, List.take_zero, List.map_nil, List.prod_nil, one_mul,
          List.getElem_cons_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero,
          Nat.add_sub_cancel, List.getElem_cons_succ, Finset.mul_sum, mul_assoc]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, Fin.getElem_fin, Nat.not_lt_zero, ↓reduceIte,
          zero_add, Nat.succ_lt_succ_iff, List.take_succ_cons, List.map_cons, List.prod_cons,
          List.getElem_cons_succ, List.drop_succ_cons, Nat.add_sub_add_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i.1 < j.1 <;> simp [hij, mul_assoc]
    rw [hsum1, hsum2, mul_add]
    abel

/-- **Theorem 1a (All-Characteristic Commutator-Trace 2-Path Obstruction)**:
Over any unital ring `R` equipped with a cyclic additive map `τ : R →+ M` and an idempotent
`e ∈ R` with `τ e ≠ 0`, if `constUpper e = L.prod` is a product of involutions and `x ⋖ y ⋖ z`
has unique intermediate `y`, then the triples `(A x x, A y y, A x y)` and `(A y y, A z z, A y z)`
cannot agree for all `A ∈ L`. -/
theorem commutator_trace_two_path_obstruction
    {R M P : Type*} [Ring R] [AddCommGroup M]
    (τ : R →+ M) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {e : R} (he : e * e = e) (hτe : τ e ≠ 0)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    {L : List (IncidenceAlgebra R P)} (hL : ∀ A ∈ L, A ^ 2 = 1)
    (hprod : L.prod = constUpper e)
    {x y z : P} (hxy : x ⋖ y) (hyz : y ⋖ z)
    (huniq : ∀ w : P, x < w → w < z → w = y) :
    ¬ (∀ i : Fin L.length,
        (L[i] x x, L[i] y y, L[i] x y) = (L[i] y y, L[i] z z, L[i] y z)) := by
  intro hmatch
  let D : Fin L.length → R := fun i ↦ L[i] x x
  let X : Fin L.length → R := fun i ↦ L[i] x y
  let Y : Fin L.length → R := fun i ↦ L[i] x z
  have hDy : ∀ i : Fin L.length, L[i] y y = D i := fun i ↦ (Prod.mk.inj (hmatch i)).1.symm
  have hDz : ∀ i : Fin L.length, L[i] z z = D i := fun i ↦ by
    have h1 := (Prod.mk.inj (hmatch i)).1
    have h2 := (Prod.mk.inj (Prod.mk.inj (hmatch i)).2).1
    exact h2.symm.trans h1.symm
  have hXy : ∀ i : Fin L.length, L[i] y z = X i := fun i ↦
    (Prod.mk.inj (Prod.mk.inj (hmatch i)).2).2.symm
  have hD_sq : ∀ i : Fin L.length, D i * D i = 1 := fun i ↦ by
    have h := congrArg (fun f : IncidenceAlgebra R P ↦ f x x) (hL L[i] (List.getElem_mem _))
    rw [sq, mul_apply_diag, one_apply, if_pos rfl] at h
    exact h
  have hD_list_sq : ∀ d ∈ L.map (fun A ↦ A x x), d * d = 1 := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨A, hA, rfl⟩
    have h := congrArg (fun f : IncidenceAlgebra R P ↦ f x x) (hL A hA)
    rw [sq, mul_apply_diag, one_apply, if_pos rfl] at h
    exact h
  have hDX : ∀ i : Fin L.length, D i * X i + X i * D i = 0 := fun i ↦ by
    have h := congrArg (fun f : IncidenceAlgebra R P ↦ f x y) (hL L[i] (List.getElem_mem _))
    rw [sq, mul_apply_covBy _ _ hxy, one_apply, if_neg hxy.ne, hDy i] at h
    exact h
  have hDY : ∀ i : Fin L.length, D i * Y i + Y i * D i + X i * X i = 0 := fun i ↦ by
    have h := congrArg (fun f : IncidenceAlgebra R P ↦ f x z) (hL L[i] (List.getElem_mem _))
    have hxz : x ≠ z := ne_of_lt (lt_trans hxy.lt hyz.lt)
    rw [sq, mul_apply_unique_mid _ _ hxy hyz huniq, one_apply, if_neg hxz, hDz i, hXy i] at h
    calc D i * Y i + Y i * D i + X i * X i
        = D i * Y i + X i * X i + Y i * D i := by abel
      _ = 0 := h
  let Lp : Fin L.length → R := fun i ↦ ((L.take i.1).map (fun A ↦ A x x)).prod
  let Rp : Fin L.length → R := fun i ↦ ((L.drop (i.1 + 1)).map (fun A ↦ A x x)).prod
  have hLp_eq_all : ∀ i : Fin L.length, Lp i * D i * Rp i = 1 := fun i ↦ by
    have hsplit : L = L.take i.1 ++ [L[i]] ++ L.drop (i.1 + 1) := by
      rw [List.append_assoc, List.singleton_append, Fin.getElem_fin,
        ← List.drop_eq_getElem_cons i.2, List.take_append_drop]
    have h1 : (L.map (fun A ↦ A x x)).prod = 1 := by
      rw [← list_prod_diag_eq_map_prod L x, hprod, constUpper_diag]
    rw [← h1]
    conv_rhs => rw [hsplit]
    simp only [Lp, Rp, D, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hRp_unit : ∀ i : Fin L.length,
      Rp i * ((L.drop (i.1 + 1)).map (fun A ↦ A x x)).reverse.prod = 1 := fun i ↦
    list_prod_mul_reverse_ring _ fun d hd ↦
      hD_list_sq d (by
        rcases List.mem_map.mp hd with ⟨A, hA, rfl⟩
        exact List.mem_map_of_mem (List.mem_of_mem_drop hA))
  have hRpLp : ∀ i : Fin L.length, Rp i * Lp i = D i := fun i ↦ by
    set Rinv := ((L.drop (i.1 + 1)).map (fun A ↦ A x x)).reverse.prod
    have h1 : Rp i * Lp i * D i = 1 := by
      calc Rp i * Lp i * D i
          = Rp i * Lp i * D i * (Rp i * Rinv) := by rw [hRp_unit i, mul_one]
        _ = Rp i * (Lp i * D i * Rp i) * Rinv := by simp only [mul_assoc]
        _ = Rp i * 1 * Rinv := by rw [hLp_eq_all i]
        _ = Rp i * Rinv := by rw [mul_one]
        _ = 1 := hRp_unit i
    calc Rp i * Lp i
        = (Rp i * Lp i) * (D i * D i) := by rw [hD_sq i, mul_one]
      _ = (Rp i * Lp i * D i) * D i := by simp only [mul_assoc]
      _ = 1 * D i := by rw [h1]
      _ = D i := one_mul _
  have hRpLj : ∀ {i j : Fin L.length}, i.1 < j.1 →
      Rp i * Lp j = (((L.drop (i.1 + 1)).take (j.1 - (i.1 + 1))).map (fun A ↦ A x x)).prod := by
    intro i j hij
    have htake : L.take j.1 =
        L.take i.1 ++ [L[i]] ++ (L.drop (i.1 + 1)).take (j.1 - (i.1 + 1)) := by
      have h1 : L.take (i.1 + 1) = L.take i.1 ++ [L[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem i.2]; rfl
      rw [← h1]
      have h2 : j.1 = (i.1 + 1) + (j.1 - (i.1 + 1)) := by omega
      conv_lhs => rw [h2, List.take_add]
    have hLj : Lp j = Lp i * D i *
        (((L.drop (i.1 + 1)).take (j.1 - (i.1 + 1))).map (fun A ↦ A x x)).prod := by
      dsimp only [Lp, D]
      rw [htake]
      simp [mul_assoc]
    rw [hLj, ← mul_assoc, ← mul_assoc, hRpLp i, hD_sq i, one_mul]
  let Z : Fin L.length → R := fun i ↦ Lp i * X i * Rp i
  let W : Fin L.length → R := fun i ↦ Lp i * Y i * Rp i
  have hmap_y : ∀ s : List (IncidenceAlgebra R P), (∀ A ∈ s, A y y = A x x) →
      s.map (fun A ↦ A y y) = s.map (fun A ↦ A x x) := fun s hs ↦
    List.map_congr_left hs
  have hall_y : ∀ A ∈ L, A y y = A x x := by
    intro A hA
    rw [List.mem_iff_getElem] at hA
    rcases hA with ⟨idx, hidx, rfl⟩
    exact hDy ⟨idx, hidx⟩
  have hall_z : ∀ A ∈ L, A z z = A x x := by
    intro A hA
    rw [List.mem_iff_getElem] at hA
    rcases hA with ⟨idx, hidx, rfl⟩
    exact hDz ⟨idx, hidx⟩
  have hsumZ : ∑ i : Fin L.length, Z i = e := by
    have h1 := list_prod_apply_covBy_general L hxy
    rw [hprod, constUpper_lt e hxy.lt] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmy : (L.drop (i.1 + 1)).map (fun A ↦ A y y) = (L.drop (i.1 + 1)).map (fun A ↦ A x x) :=
      List.map_congr_left fun A hA ↦ hall_y A (List.mem_of_mem_drop hA)
    simp only [Z, Lp, Rp, X, hmy]
  have hsumW : (∑ i : Fin L.length, W i) +
      (∑ i : Fin L.length, ∑ j : Fin L.length, if i.1 < j.1 then Z i * Z j else 0) = e := by
    have h1 := list_prod_apply_unique_mid_general L hxy hyz huniq
    rw [hprod, constUpper_lt e (lt_trans hxy.lt hyz.lt)] at h1
    rw [h1]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmz : (L.drop (i.1 + 1)).map (fun A ↦ A z z) = (L.drop (i.1 + 1)).map (fun A ↦ A x x) :=
        List.map_congr_left fun A hA ↦ hall_z A (List.mem_of_mem_drop hA)
      simp only [W, Lp, Rp, Y, hmz]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · have hmy : ((L.drop (i.1 + 1)).take (j.1 - (i.1 + 1))).map (fun A ↦ A y y) =
            ((L.drop (i.1 + 1)).take (j.1 - (i.1 + 1))).map (fun A ↦ A x x) :=
          List.map_congr_left fun A hA ↦
            hall_y A (List.mem_of_mem_drop (List.mem_of_mem_take hA))
        have hmz : (L.drop (j.1 + 1)).map (fun A ↦ A z z) =
            (L.drop (j.1 + 1)).map (fun A ↦ A x x) :=
          List.map_congr_left fun A hA ↦ hall_z A (List.mem_of_mem_drop hA)
        rw [hmy, hmz, hXy j]
        dsimp only [Z, Lp, Rp, X]
        rw [← hRpLj hij]
        simp only [Lp, Rp, mul_assoc]
      · rfl
  have hτZ2 : ∀ i : Fin L.length, τ (Z i * Z i) = τ (W i) + τ (W i) := fun i ↦ by
    have hXDi : X i * D i = -(D i * X i) := eq_neg_of_add_eq_zero_right (hDX i)
    have hnegX2 : -(X i * X i) = D i * Y i + Y i * D i :=
      (eq_neg_of_add_eq_zero_left (hDY i)).symm
    have hZ2 : Z i * Z i = W i + Lp i * D i * Y i * D i * Rp i := by
      calc Z i * Z i
          = Lp i * X i * (Rp i * Lp i) * X i * Rp i := by simp only [Z, mul_assoc]
        _ = Lp i * (X i * D i) * X i * Rp i := by rw [hRpLp i]; simp only [mul_assoc]
        _ = Lp i * (-(D i * X i)) * X i * Rp i := by rw [hXDi]
        _ = Lp i * D i * (-(X i * X i)) * Rp i := by simp only [mul_neg, neg_mul, mul_assoc]
        _ = Lp i * D i * (D i * Y i + Y i * D i) * Rp i := by rw [hnegX2]
        _ = Lp i * (D i * D i) * Y i * Rp i + Lp i * D i * Y i * D i * Rp i := by
            simp only [mul_add, add_mul, mul_assoc]
        _ = W i + Lp i * D i * Y i * D i * Rp i := by rw [hD_sq i, mul_one]
    have hτ2 : τ (Lp i * D i * Y i * D i * Rp i) = τ (W i) := by
      calc τ (Lp i * D i * Y i * D i * Rp i)
          = τ ((Lp i * D i) * (Y i * D i * Rp i)) := by simp only [mul_assoc]
        _ = τ ((Y i * D i * Rp i) * (Lp i * D i)) := hτ _ _
        _ = τ (Y i * D i * (Rp i * Lp i) * D i) := by simp only [mul_assoc]
        _ = τ (Y i * (D i * D i) * D i) := by rw [hRpLp i]; simp only [mul_assoc]
        _ = τ (Y i * D i) := by rw [hD_sq i, mul_one]
        _ = τ (Y i * (Rp i * Lp i)) := by rw [hRpLp i]
        _ = τ ((Y i * Rp i) * Lp i) := by simp only [mul_assoc]
        _ = τ (Lp i * (Y i * Rp i)) := hτ _ _
        _ = τ (W i) := by simp only [W, mul_assoc]
    rw [hZ2, map_add, hτ2]
  have hτ_double : τ e = τ e + τ e := by
    have h1 : τ e = ∑ i : Fin L.length, ∑ j : Fin L.length, τ (Z i * Z j) := by
      calc τ e = τ (e * e) := by rw [he]
        _ = τ ((∑ i : Fin L.length, Z i) * (∑ j : Fin L.length, Z j)) := by rw [hsumZ]
        _ = τ (∑ i : Fin L.length, ∑ j : Fin L.length, Z i * Z j) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ i : Fin L.length, ∑ j : Fin L.length, τ (Z i * Z j) := by
            simp only [map_sum]
    have hsplit : ∀ i j : Fin L.length,
        τ (Z i * Z j) =
          (if i = j then τ (Z i * Z i) else 0) +
          (if i.1 < j.1 then τ (Z i * Z j) else 0) +
          (if j.1 < i.1 then τ (Z j * Z i) else 0) := by
      intro i j
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
        simp [hne, hlt, not_lt.mpr (le_of_lt hlt)]
      · have hij : i = j := Fin.ext heq
        subst hij
        simp
      · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hgt
        simp [hne, hgt, not_lt.mpr (le_of_lt hgt), hτ (Z i) (Z j)]
    have hdiag_sum :
        ∑ i : Fin L.length, ∑ j : Fin L.length, (if i = j then τ (Z i * Z i) else 0) =
        ∑ i : Fin L.length, (τ (W i) + τ (W i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ i (fun _ ↦ τ (Z i * Z i)), if_pos (Finset.mem_univ i)]
      exact hτZ2 i
    have hswap_sum :
        ∑ i : Fin L.length, ∑ j : Fin L.length, (if j.1 < i.1 then τ (Z j * Z i) else 0) =
        ∑ i : Fin L.length, ∑ j : Fin L.length, (if i.1 < j.1 then τ (Z i * Z j) else 0) :=
      Finset.sum_comm
    have h2 :
        ∑ i : Fin L.length, ∑ j : Fin L.length, τ (Z i * Z j) =
        (∑ i : Fin L.length, τ (W i) +
          ∑ i : Fin L.length, ∑ j : Fin L.length, if i.1 < j.1 then τ (Z i * Z j) else 0) +
        (∑ i : Fin L.length, τ (W i) +
          ∑ i : Fin L.length, ∑ j : Fin L.length, if i.1 < j.1 then τ (Z i * Z j) else 0) := by
      calc ∑ i : Fin L.length, ∑ j : Fin L.length, τ (Z i * Z j)
          = ∑ i : Fin L.length, ∑ j : Fin L.length,
              ((if i = j then τ (Z i * Z i) else 0) +
               (if i.1 < j.1 then τ (Z i * Z j) else 0) +
               (if j.1 < i.1 then τ (Z j * Z i) else 0)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
        _ = (∑ i : Fin L.length, ∑ j : Fin L.length, (if i = j then τ (Z i * Z i) else 0)) +
            (∑ i : Fin L.length, ∑ j : Fin L.length, (if i.1 < j.1 then τ (Z i * Z j) else 0)) +
            (∑ i : Fin L.length, ∑ j : Fin L.length, (if j.1 < i.1 then τ (Z j * Z i) else 0)) := by
            simp only [Finset.sum_add_distrib]
        _ = (∑ i : Fin L.length, (τ (W i) + τ (W i))) +
            (∑ i : Fin L.length, ∑ j : Fin L.length, (if i.1 < j.1 then τ (Z i * Z j) else 0)) +
            (∑ i : Fin L.length, ∑ j : Fin L.length, (if i.1 < j.1 then τ (Z i * Z j) else 0)) := by
            rw [hdiag_sum, hswap_sum]
        _ = _ := by
            simp only [Finset.sum_add_distrib]
            abel
    have h3 :
        ∑ i : Fin L.length, τ (W i) +
          ∑ i : Fin L.length, ∑ j : Fin L.length, (if i.1 < j.1 then τ (Z i * Z j) else 0) =
        τ e := by
      rw [← hsumW, map_add, map_sum]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    calc τ e = ∑ i : Fin L.length, ∑ j : Fin L.length, τ (Z i * Z j) := h1
      _ = (∑ i : Fin L.length, τ (W i) +
            ∑ i : Fin L.length, ∑ j : Fin L.length, if i.1 < j.1 then τ (Z i * Z j) else 0) +
          (∑ i : Fin L.length, τ (W i) +
            ∑ i : Fin L.length, ∑ j : Fin L.length, if i.1 < j.1 then τ (Z i * Z j) else 0) := h2
      _ = τ e + τ e := by rw [h3]
  have hzero : τ e = 0 := by
    have hsub := congrArg (fun m ↦ m - τ e) hτ_double
    simpa using hsub.symm
  exact hτe hzero

/-- **Theorem 1b (`uniqLineGraph` Chromatic Bound from Commutator-Trace Obstruction)**:
If `R` is finite and admits a cyclic trace `τ : R →+ M` and an idempotent `e` with `τ e ≠ 0`,
then `IsProdInvolutions (constUpper e : IncidenceAlgebra R P) k` implies `uniqLineGraph P` is
`|R|^(3k)`-colorable. -/
theorem uniqLineGraph_colorable_of_constUpper_isProdInvolutions
    {R M P : Type*} [Ring R] [Fintype R] [AddCommGroup M]
    (τ : R →+ M) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {e : R} (he : e * e = e) (hτe : τ e ≠ 0)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    {k : ℕ} (hk : IsProdInvolutions (constUpper (P := P) e) k) :
    (uniqLineGraph P).Colorable (Fintype.card R ^ (3 * k)) := by
  classical
  rcases hk with ⟨L, rfl, hL, hprod⟩
  let col : {p : P × P // p.1 ⋖ p.2} → (Fin L.length → R × R × R) :=
    fun p i ↦ (L[i] p.1.1 p.1.1, L[i] p.1.2 p.1.2, L[i] p.1.1 p.1.2)
  have hvalid : ∀ {p₁ p₂ : {p : P × P // p.1 ⋖ p.2}},
      (uniqLineGraph P).Adj p₁ p₂ → col p₁ ≠ col p₂ := by
    intro p₁ p₂ hadj heq
    rcases hadj with ⟨hjoin, huniq⟩ | ⟨hjoin, huniq⟩
    · rcases p₁ with ⟨⟨x, y⟩, hxy⟩
      rcases p₂ with ⟨⟨y', z⟩, hyz⟩
      dsimp only at hjoin huniq
      subst hjoin
      exact commutator_trace_two_path_obstruction τ hτ he hτe hL hprod.symm hxy hyz huniq
        (fun i ↦ congrFun heq i)
    · rcases p₁ with ⟨⟨y', z⟩, hyz⟩
      rcases p₂ with ⟨⟨x, y⟩, hxy⟩
      dsimp only at hjoin huniq
      subst hjoin
      exact commutator_trace_two_path_obstruction τ hτ he hτe hL hprod.symm hxy hyz huniq
        (fun i ↦ (congrFun heq i).symm)
  have hcol : (uniqLineGraph P).Colorable (Fintype.card (Fin L.length → R × R × R)) :=
    ⟨SimpleGraph.Coloring.mk (fun p ↦ (Fintype.equivFin _ (col p))) fun hadj h ↦
      hvalid hadj ((Fintype.equivFin _).injective h)⟩
  have hcard : Fintype.card (Fin L.length → R × R × R) = Fintype.card R ^ (3 * L.length) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    rw [← pow_three, ← pow_mul]
  rwa [hcard] at hcol

/-- **Theorem 1c (Unbounded Involution Width over Matrix Rings over Any Finite Field)**:
For every finite field `K` (of arbitrary characteristic, including `char K = 2`), every `n ≥ 1`,
and every `k : ℕ`, there exists a finite poset `P` and `U ∈ I₁(P, M_n(K))` that is not a product
of `≤ k` involutions. -/
theorem involution_width_unbounded_matrix_finite_field
    (K : Type*) [Field K] [Finite K] (n : ℕ) [NeZero n] (k : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop))
      (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) K) P),
      (∀ x : P, U x x = 1) ∧ ¬ IsProdInvolutionsLe U k := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let N := 2 ^ (Fintype.card (Matrix (Fin n) (Fin n) K) ^ (3 * k))
  let e : Matrix (Fin n) (Fin n) K := Matrix.single (0 : Fin n) (0 : Fin n) 1
  have he : e * e = e := by
    simp [e, Matrix.single_mul_single_same]
  let τ : Matrix (Fin n) (Fin n) K →+ K := (Matrix.traceLinearMap (Fin n) K K).toAddMonoidHom
  have hτ : ∀ A B : Matrix (Fin n) (Fin n) K, τ (A * B) = τ (B * A) := fun A B ↦
    Matrix.trace_mul_comm A B
  have hτe : τ e ≠ 0 := by
    change Matrix.trace (Matrix.single (0 : Fin n) (0 : Fin n) (1 : K)) ≠ 0
    simp [Matrix.trace, Matrix.diag, Matrix.single]
  refine ⟨ZykovPoset N, inferInstance, inferInstance, inferInstance, inferInstance,
    constUpper e, fun x ↦ constUpper_diag e x, ?_⟩
  rintro ⟨j, hjk, hj⟩
  have hline : (uniqLineGraph (ZykovPoset N)).Colorable
      (Fintype.card (Matrix (Fin n) (Fin n) K) ^ (3 * j)) :=
    uniqLineGraph_colorable_of_constUpper_isProdInvolutions τ hτ he hτe hj
  have hhasse : (SimpleGraph.hasse (ZykovPoset N)).Colorable
      (2 ^ (Fintype.card (Matrix (Fin n) (Fin n) K) ^ (3 * j))) :=
    hasse_colorable_two_pow_of_uniqLineGraph_colorable
      (ZykovPoset.hasUniqueTwoPathIntermediate N) hline
  have hcard_pos : 0 < Fintype.card (Matrix (Fin n) (Fin n) K) := Fintype.card_pos
  have hpow : 2 ^ (Fintype.card (Matrix (Fin n) (Fin n) K) ^ (3 * j)) ≤ N :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right hcard_pos (Nat.mul_le_mul_left 3 hjk))
  exact ZykovPoset.hasse_not_colorable N (hhasse.mono hpow)

end CommutatorTraceObstruction

/-! ### 2. Universal Unboundedness over All Nontrivial Finite Unital Rings -/

section FiniteRingUnboundedness

/-- **Theorem 2 (Universal Unboundedness over All Nontrivial Finite Unital Rings)**:
For every nontrivial finite unital associative ring `R` (not necessarily commutative, arbitrary
characteristic, possibly with zero divisors or nilpotents) and every `k : ℕ`, there exists a
finite poset `P` and a unit-diagonal element `U ∈ I₁(P, R)` that cannot be written as a product
of `≤ k` involutions. -/
theorem involution_width_unbounded_finite_ring
    (R : Type*) [Ring R] [Nontrivial R] [Finite R] (k : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop))
      (U : IncidenceAlgebra R P),
      (∀ x : P, U x x = 1) ∧ ¬ IsProdInvolutionsLe U k := by
  classical
  have hfin_ts : Finite (TwoSidedIdeal R) :=
    Finite.of_injective (fun I : TwoSidedIdeal R ↦ (I : Set R)) (fun I J h ↦ SetLike.coe_injective h)
  let S : Set (TwoSidedIdeal R) := {I | I ≠ ⊤}
  have hS_ne : S.Nonempty := ⟨⊥, fun h ↦ by
    have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ trivial
    exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using h1)⟩
  rcases (Set.toFinite S).exists_maximal hS_ne with ⟨M, hM_mem, hM_max⟩
  let Q := M.ringCon.Quotient
  let π : R →+* Q := M.ringCon.mk'
  have hπ_surj : Function.Surjective π := M.ringCon.mk'_surjective
  haveI : Finite Q := Finite.of_surjective π hπ_surj
  have : Nontrivial Q := by
    refine ⟨⟨π 1, π 0, fun h ↦ hM_mem ?_⟩⟩
    have h1 : (1 : R) ∈ M := (M.mem_iff 1).mpr (Quotient.exact h)
    exact eq_top_iff.mpr fun r _ ↦ by simpa using M.mul_mem_left r 1 h1
  have : IsArtinianRing Q := inferInstance
  have : IsSimpleRing Q := by
    refine IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ ?_
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      have hle : M ≤ J.comap π := by
        intro r hr
        show π r ∈ J
        have hzero : π r = 0 := by
          change M.ringCon.mk' r = M.ringCon.mk' 0
          exact Quotient.sound ((M.mem_iff r).mp hr)
        rw [hzero]
        exact J.zero_mem
      have hne : M ≠ J.comap π := by
        intro heq
        apply hJ
        ext q
        constructor
        · intro hq
          rcases hπ_surj q with ⟨r, rfl⟩
          have hr : r ∈ M := heq ▸ hq
          have hzero : π r = 0 := by
            change M.ringCon.mk' r = M.ringCon.mk' 0
            exact Quotient.sound ((M.mem_iff r).mp hr)
          rw [hzero]
          exact TwoSidedIdeal.zero_mem ⊥
        · intro hq
          exact (bot_le : ⊥ ≤ J) hq
      have htop : J.comap π = ⊤ := by
        by_contra hnt
        exact hne (le_antisymm hle (hM_max hnt hle))
      have h1 : (1 : R) ∈ J.comap π := htop ▸ trivial
      have h1J : (1 : Q) ∈ J := by
        have h1' : π 1 ∈ J := h1
        simpa [π] using h1'
      exact eq_top_iff.mpr fun q _ ↦ by simpa using J.mul_mem_left q 1 h1J
  rcases IsSimpleRing.exists_ringEquiv_matrix_divisionRing Q with ⟨n, hn, D, hD, ⟨eQ⟩⟩
  letI : NeZero n := hn
  letI : DivisionRing D := hD
  haveI : Finite D := by
    refine Finite.of_injective (fun d : D ↦ eQ.symm (Matrix.single (0 : Fin n) (0 : Fin n) d)) ?_
    intro d₁ d₂ h
    have h' := congrArg (fun M ↦ M 0 0) (eQ.symm.injective h)
    simpa [Matrix.single] using h'
  letI : Fintype D := Fintype.ofFinite D
  letI : Field D := (Finite.isDomain_to_isField D).toField
  let φ : R →+* Matrix (Fin n) (Fin n) D := eQ.toRingHom.comp π
  have hφ_surj : Function.Surjective φ := eQ.surjective.comp hπ_surj
  rcases hφ_surj (Matrix.single (0 : Fin n) (0 : Fin n) (1 : D)) with ⟨r₀, hr₀⟩
  let N := 2 ^ (Fintype.card (Matrix (Fin n) (Fin n) D) ^ (3 * k))
  let e : Matrix (Fin n) (Fin n) D := Matrix.single (0 : Fin n) (0 : Fin n) 1
  have he : e * e = e := by simp [e, Matrix.single_mul_single_same]
  let τ : Matrix (Fin n) (Fin n) D →+ D := (Matrix.traceLinearMap (Fin n) D D).toAddMonoidHom
  have hτ : ∀ A B : Matrix (Fin n) (Fin n) D, τ (A * B) = τ (B * A) := Matrix.trace_mul_comm
  have hτe : τ e ≠ 0 := by
    change Matrix.trace (Matrix.single (0 : Fin n) (0 : Fin n) (1 : D)) ≠ 0
    simp [Matrix.trace, Matrix.diag, Matrix.single]
  refine ⟨ZykovPoset N, inferInstance, inferInstance, inferInstance, inferInstance,
    constUpper r₀, fun x ↦ constUpper_diag r₀ x, ?_⟩
  intro hle
  have hle' : IsProdInvolutionsLe (constUpper (P := ZykovPoset N) e) k := by
    have hmap := isProdInvolutionsLe_map φ hle
    rw [mapRingHom_constUpper, hr₀] at hmap
    exact hmap
  rcases hle' with ⟨j, hjk, hj⟩
  have hline := uniqLineGraph_colorable_of_constUpper_isProdInvolutions τ hτ he hτe hj
  have hhasse := hasse_colorable_two_pow_of_uniqLineGraph_colorable
    (ZykovPoset.hasUniqueTwoPathIntermediate N) hline
  have hcard_pos : 0 < Fintype.card (Matrix (Fin n) (Fin n) D) := Fintype.card_pos
  have hpow : 2 ^ (Fintype.card (Matrix (Fin n) (Fin n) D) ^ (3 * j)) ≤ N :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right hcard_pos (Nat.mul_le_mul_left 3 hjk))
  exact ZykovPoset.hasse_not_colorable N (hhasse.mono hpow)

end FiniteRingUnboundedness

/-! ### 3. Constant Involution-Width Collapse over Matrix Rings with Infinite Center -/

section MatrixCollapse

private def intervalCard {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] (x y : P) : ℕ :=
  (Finset.univ.filter (fun w : P ↦ x ≤ w ∧ w ≤ y)).card

private theorem intervalCard_lt_of_lt {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] {x w y : P} (hxw : x < w) (hwy : w ≤ y) :
    intervalCard w y < intervalCard x y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp [le_trans hxw.le hwy]
    · simp [not_le_of_gt hxw]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨le_trans hxw.le hu.1, hu.2⟩

private def rightInvAux {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] (T : IncidenceAlgebra R P) :
    ∀ (_n : ℕ) (x y : P), R
  | 0, _, _ => 0
  | n + 1, x, y =>
    if x = y then 1
    else if x ≤ y then
      -(∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y), T x w * rightInvAux T n w y)
    else 0

private theorem rightInvAux_eq_of_le {R P : Type*} [Ring R] [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] (T : IncidenceAlgebra R P) :
    ∀ (m n : ℕ), ∀ (x y : P), intervalCard x y ≤ m → m ≤ n →
      rightInvAux T m x y = rightInvAux T n x y := by
  intro m
  induction m with
  | zero =>
    intro n x y hcard _
    have hnotle : ¬ x ≤ y := by
      intro hle
      have hpos : 0 < intervalCard x y := Finset.card_pos.mpr ⟨x, by simp [hle]⟩
      omega
    have hne : x ≠ y := fun h ↦ hnotle (h ▸ le_rfl)
    cases n with
    | zero => rfl
    | succ n => simp [rightInvAux, hne, hnotle]
  | succ m ih =>
    intro n x y hcard hmn
    cases n with
    | zero => omega
    | succ n =>
      dsimp only [rightInvAux]
      split_ifs with hxy hle
      · rfl
      · congr 1
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        congr 1
        have hlt : intervalCard w y < intervalCard x y :=
          intervalCard_lt_of_lt (lt_of_le_of_ne hw.1 hw.2.1) hw.2.2
        exact ih n w y (by omega) (by omega)
      · rfl

/-- Every unit-diagonal element in `I(P, R)` (for an arbitrary unital ring `R`) has a two-sided
inverse in `I(P, R)` that is also unit-diagonal. -/
theorem exists_two_sided_inv_of_diag_one
    {R P : Type*} [Ring R] [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (T : IncidenceAlgebra R P) (hT : ∀ x : P, T x x = 1) :
    ∃ Tinv : IncidenceAlgebra R P,
      (∀ x : P, Tinv x x = 1) ∧ T * Tinv = 1 ∧ Tinv * T = 1 := by
  have hright : ∀ (S : IncidenceAlgebra R P), (∀ x : P, S x x = 1) →
      ∃ Sinv : IncidenceAlgebra R P, (∀ x : P, Sinv x x = 1) ∧ S * Sinv = 1 := by
    intro S hS
    let N := Fintype.card P + 1
    let Sinv : IncidenceAlgebra R P :=
      ⟨fun x y ↦ rightInvAux S N x y, fun {x y} hnotle ↦ by
        have hne : x ≠ y := fun h ↦ hnotle (h ▸ le_rfl)
        simp [N, rightInvAux, hne, hnotle]⟩
    have hSinv_diag : ∀ x : P, Sinv x x = 1 := fun x ↦ by
      simp [Sinv, N, rightInvAux]
    have hmul : S * Sinv = 1 := by
      ext x y
      rw [mul_apply, one_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl, Finset.sum_eq_single x]
        · rw [hS x, hSinv_diag x, mul_one]
        · intro w _ hwx
          by_cases hxw : x ≤ w
          · have hwx' : ¬ w ≤ x := fun h ↦ hwx (le_antisymm h hxw)
            rw [Sinv.apply_eq_zero_of_not_le hwx', mul_zero]
          · rw [S.apply_eq_zero_of_not_le hxw, zero_mul]
        · intro h; exact (h (Finset.mem_univ x)).elim
      · rw [if_neg hxy]
        by_cases hle : x ≤ y
        · have hsub : insert x (Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y)) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by simp)]
            have hcard_le : intervalCard x y ≤ Fintype.card P := Finset.card_le_univ _
            have hval : Sinv x y =
                -(∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y), S x w * Sinv w y) := by
              change rightInvAux S (Fintype.card P + 1) x y = _
              dsimp only [rightInvAux]
              rw [if_neg hxy, if_pos hle]
              congr 1
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              congr 1
              have hlt : intervalCard w y < intervalCard x y :=
                intervalCard_lt_of_lt (lt_of_le_of_ne hw.1 hw.2.1) hw.2.2
              exact rightInvAux_eq_of_le S (Fintype.card P) (Fintype.card P + 1) w y
                (by omega) (Nat.le_succ _)
            rw [hS x, one_mul, hval, neg_add_cancel]
          · intro w _ hw
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, not_and] at hw
            by_cases hxw : x ≤ w
            · have hne : x ≠ w := Ne.symm hw.1
              rw [Sinv.apply_eq_zero_of_not_le (hw.2 hxw hne), mul_zero]
            · rw [S.apply_eq_zero_of_not_le hxw, zero_mul]
        · refine Finset.sum_eq_zero fun w _ ↦ ?_
          by_cases hxw : x ≤ w
          · have hwy : ¬ w ≤ y := fun h ↦ hle (le_trans hxw h)
            rw [Sinv.apply_eq_zero_of_not_le hwy, mul_zero]
          · rw [S.apply_eq_zero_of_not_le hxw, zero_mul]
    exact ⟨Sinv, hSinv_diag, hmul⟩
  rcases hright T hT with ⟨Tinv, hTinv_diag, hTTinv⟩
  rcases hright Tinv hTinv_diag with ⟨Tinv2, _, hTinv2⟩
  have hEq : T = Tinv2 := by
    calc T = T * 1 := (mul_one T).symm
      _ = T * (Tinv * Tinv2) := by rw [hTinv2]
      _ = (T * Tinv) * Tinv2 := by rw [mul_assoc]
      _ = 1 * Tinv2 := by rw [hTTinv]
      _ = Tinv2 := one_mul _
  exact ⟨Tinv, hTinv_diag, hTTinv, hEq ▸ hTinv2⟩

private noncomputable def sylvesterAux {D P : Type*} [DivisionRing D] {n : ℕ}
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (lam : P → Fin n → D) (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P) :
    ∀ (_k : ℕ) (x y : P), Matrix (Fin n) (Fin n) D
  | 0, _, _ => 0
  | k + 1, x, y =>
    if x = y then 1
    else if x ≤ y then
      Matrix.of fun a b ↦
        (lam x a - lam y b)⁻¹ *
          (-(∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y),
            (Matrix.diagonal (lam x) * U x w * sylvesterAux lam U k w y) a b))
    else 0

private theorem sylvesterAux_eq_of_le {D P : Type*} [DivisionRing D] {n : ℕ}
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (lam : P → Fin n → D) (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P) :
    ∀ (m k : ℕ) (x y : P), intervalCard x y ≤ m → m ≤ k →
      sylvesterAux lam U m x y = sylvesterAux lam U k x y := by
  intro m
  induction m with
  | zero =>
    intro k x y hcard _
    have hnotle : ¬ x ≤ y := by
      intro hle
      have hpos : 0 < intervalCard x y := Finset.card_pos.mpr ⟨x, by simp [hle]⟩
      omega
    have hne : x ≠ y := fun h ↦ hnotle (h ▸ le_rfl)
    cases k with
    | zero => rfl
    | succ k => simp [sylvesterAux, hne, hnotle]
  | succ m ih =>
    intro k x y hcard hmk
    cases k with
    | zero => omega
    | succ k =>
      dsimp only [sylvesterAux]
      split_ifs with hxy hle
      · rfl
      · ext a b
        simp only [Matrix.of_apply]
        congr 2
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hlt : intervalCard w y < intervalCard x y :=
          intervalCard_lt_of_lt (lt_of_le_of_ne hw.1 hw.2.1) hw.2.2
        rw [ih k w y (by omega) (by omega)]
      · rfl

/-- **Disjoint-Spectrum Sylvester Diagonalization Lemma**:
If `D₀ = diagonal (fun x ↦ Matrix.diagonal (lam x))` has central entries `lam x a ∈ Z(D)` with
disjoint spectra across distinct comparable elements (`x < y → lam x a ≠ lam y b`), then for
every unit-diagonal `U ∈ I₁(P, M_n(D))`, there exists an invertible unit-diagonal `T` with
`(D₀ * U) * T = T * D₀`. -/
theorem exists_sylvester_conjugation
    {D P : Type*} [DivisionRing D] {n : ℕ}
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (lam : P → Fin n → D)
    (hcent : ∀ x a, lam x a ∈ Subring.center D)
    (hdisj : ∀ {x y : P}, x < y → ∀ a b : Fin n, lam x a ≠ lam y b)
    (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P) (hU : ∀ x : P, U x x = 1) :
    ∃ (T Tinv : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧
      (diagonal (fun x ↦ Matrix.diagonal (lam x)) * U) * T =
        T * diagonal (fun x ↦ Matrix.diagonal (lam x)) := by
  let N := Fintype.card P + 1
  let D₀ : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P :=
    diagonal (fun x ↦ Matrix.diagonal (lam x))
  let T : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P :=
    ⟨fun x y ↦ sylvesterAux lam U N x y, fun {x y} hnotle ↦ by
      have hne : x ≠ y := fun h ↦ hnotle (h ▸ le_rfl)
      simp [N, sylvesterAux, hne, hnotle]⟩
  have hT_diag : ∀ x : P, T x x = 1 := fun x ↦ by simp [T, N, sylvesterAux]
  rcases exists_two_sided_inv_of_diag_one T hT_diag with ⟨Tinv, _, hTTinv, hTinvT⟩
  refine ⟨T, Tinv, hTTinv, hTinvT, ?_⟩
  refine IncidenceAlgebra.ext fun x y ↦ ?_
  rw [mul_apply, mul_diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp [D₀, hU x, hT_diag x]
    · intro w _ hwx
      by_cases hxw : x ≤ w
      · have hwx' : ¬ w ≤ x := fun h ↦ hwx (le_antisymm h hxw)
        rw [T.apply_eq_zero_of_not_le hwx', mul_zero]
      · rw [(D₀ * U).apply_eq_zero_of_not_le hxw, zero_mul]
    · intro h; exact (h (Finset.mem_univ x)).elim
  · by_cases hle : x ≤ y
    · have hlt_xy : x < y := lt_of_le_of_ne hle hxy
      have hsub : insert x (Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp)]
        have hfirst : (D₀ * U) x x * T x y = Matrix.diagonal (lam x) * T x y := by
          simp [D₀, hU x]
        rw [hfirst]
        have hTxy : ∀ a b : Fin n,
            T x y a b = (lam x a - lam y b)⁻¹ *
              (-(∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y),
                ((D₀ * U) x w * T w y) a b)) := by
          intro a b
          change sylvesterAux lam U (Fintype.card P + 1) x y a b = _
          dsimp only [sylvesterAux]
          rw [if_neg hxy, if_pos hle, Matrix.of_apply]
          congr 2
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hlt : intervalCard w y < intervalCard x y :=
            intervalCard_lt_of_lt (lt_of_le_of_ne hw.1 hw.2.1) hw.2.2
          have hcard_le : intervalCard x y ≤ Fintype.card P := Finset.card_le_univ _
          rw [sylvesterAux_eq_of_le lam U (Fintype.card P) (Fintype.card P + 1) w y
            (by omega) (Nat.le_succ _)]
          simp [D₀, T, N, diagonal_mul_apply]
        ext a b
        rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply]
        have hcomm : T x y a b * lam y b = lam y b * T x y a b :=
          Subring.mem_center_iff.mp (hcent y b) (T x y a b)
        have hne_lam : lam x a - lam y b ≠ 0 := sub_ne_zero.mpr (hdisj hlt_xy a b)
        have hdiff : (lam x a - lam y b) * T x y a b =
            -(∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y),
              ((D₀ * U) x w * T w y) a b) := by
          rw [hTxy a b, mul_inv_cancel_left₀ hne_lam]
        rw [sub_mul] at hdiff
        rw [hcomm]
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm, ← add_assoc, add_comm (-_),
          ← sub_eq_add_neg, hdiff, neg_add_cancel])
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_and] at hw
        by_cases hxw : x ≤ w
        · have hne : x ≠ w := Ne.symm hw.1
          rw [T.apply_eq_zero_of_not_le (hw.2 hxw hne), mul_zero]
        · rw [(D₀ * U).apply_eq_zero_of_not_le hxw, zero_mul]
    · rw [T.apply_eq_zero_of_not_le hle, zero_mul]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hxw : x ≤ w
      · have hwy : ¬ w ≤ y := fun h ↦ hle (le_trans hxw h)
        rw [T.apply_eq_zero_of_not_le hwy, mul_zero]
      · rw [(D₀ * U).apply_eq_zero_of_not_le hxw, zero_mul]

private theorem center_inv_mem {D : Type*} [DivisionRing D] {a : D}
    (ha : a ∈ Subring.center D) : a⁻¹ ∈ Subring.center D := by
  by_cases h0 : a = 0
  · subst h0; simp
  · rw [Subring.mem_center_iff]
    intro g
    have hg : a * g = g * a := (Subring.mem_center_iff.mp ha g).symm
    calc g * a⁻¹ = a⁻¹ * (a * g) * a⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
      _ = a⁻¹ * (g * a) * a⁻¹ := by rw [hg]
      _ = a⁻¹ * g * (a * a⁻¹) := by simp only [mul_assoc]
      _ = a⁻¹ * g := by rw [mul_inv_cancel₀ h0, mul_one]

private theorem exists_disjoint_pairs_center {D : Type*} [DivisionRing D]
    (hinf : Infinite (Subring.center D)) (k : ℕ) :
    ∃ α : Fin k → D,
      (∀ i, α i ∈ Subring.center D) ∧
      (∀ i, α i ≠ 0) ∧
      (∀ i j, i ≠ j → α i ≠ α j ∧ α i ≠ (α j)⁻¹) := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨α, hcent, hne0, hdisj⟩
    let forb : Finset (Subring.center D) :=
      insert (0 : Subring.center D)
        ((Finset.univ.image fun i : Fin k ↦ (⟨α i, hcent i⟩ : Subring.center D)) ∪
         (Finset.univ.image fun i : Fin k ↦ (⟨(α i)⁻¹, center_inv_mem (hcent i)⟩ : Subring.center D)))
    have hex : ∃ c : Subring.center D, c ∉ forb := Infinite.exists_notMem_finset forb
    rcases hex with ⟨⟨c, hc⟩, hc_not⟩
    have hc0 : c ≠ 0 := by
      intro h0
      apply hc_not
      have : (⟨c, hc⟩ : Subring.center D) = 0 := Subtype.ext h0
      rw [this]
      exact Finset.mem_insert_self _ _
    have hc_ne : ∀ i : Fin k, c ≠ α i := by
      intro i heq
      apply hc_not
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext heq.symm⟩
    have hc_ne_inv : ∀ i : Fin k, c ≠ (α i)⁻¹ := by
      intro i heq
      apply hc_not
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext heq.symm⟩
    refine ⟨Fin.cons c α, Fin.cases hc hcent, Fin.cases hc0 hne0, ?_⟩
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
      exact ⟨hc_ne j', hc_ne_inv j'⟩
    · refine Fin.cases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
      · refine ⟨(hc_ne i').symm, fun heq ↦ hc_ne_inv i' ?_⟩
        simp only [Fin.cons_succ, Fin.cons_zero] at heq
        rw [heq, inv_inv]
      · exact hdisj i' j' (fun heq ↦ h (congrArg Fin.succ heq))

private theorem exists_disjoint_triples_and_pairs_center {D : Type*} [DivisionRing D] [DecidableEq D]
    (hinf : Infinite (Subring.center D)) (p m : ℕ) :
    ∃ (a b : Fin p → D) (α : Fin p → Fin m → D),
      (∀ i, a i ∈ Subring.center D ∧ b i ∈ Subring.center D) ∧
      (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ b i ≠ -1 ∧ a i ≠ (a i * b i)⁻¹) ∧
      (∀ i r, α i r ∈ Subring.center D ∧ α i r ≠ 0) ∧
      (∀ i j : Fin p, i ≠ j →
        let S : Fin p → Finset D := fun x ↦
          {a x, b x, (a x * b x)⁻¹} ∪
            (Finset.univ.image (fun r : Fin m ↦ α x r)) ∪
            (Finset.univ.image (fun r : Fin m ↦ (α x r)⁻¹))
        Disjoint (S i) (S j)) := by
  classical
  induction p with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ p ih =>
    rcases ih with ⟨a, b, α, hab_c, hab_ok, hα_ok, hdisj⟩
    let prev : Finset D :=
      Finset.univ.biUnion fun x : Fin p ↦
        ({a x, b x, (a x * b x)⁻¹} : Finset D) ∪
        (Finset.univ.image (fun r : Fin m ↦ α x r)) ∪
        (Finset.univ.image (fun r : Fin m ↦ (α x r)⁻¹))
    have pickFresh : ∀ (F : Finset D), ∃ c : D, c ∈ Subring.center D ∧ c ∉ F := by
      intro F
      let F' : Finset (Subring.center D) :=
        F.attach.biUnion fun d ↦
          if h : d.1 ∈ Subring.center D then {⟨d.1, h⟩} else ∅
      rcases Infinite.exists_notMem_finset F' with ⟨⟨c, hc⟩, hnot⟩
      refine ⟨c, hc, fun hcF ↦ hnot ?_⟩
      simp only [F', Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨c, hcF, by simp [hc]⟩
    -- Pick a₀ avoiding {0} ∪ prev
    rcases pickFresh (insert 0 prev) with ⟨a₀, ha₀_c, ha₀_not⟩
    have ha₀0 : a₀ ≠ 0 := fun h ↦ ha₀_not (h ▸ Finset.mem_insert_self _ _)
    have ha₀_prev : a₀ ∉ prev := fun h ↦ ha₀_not (Finset.mem_insert_of_mem h)
    -- Pick b₀ avoiding {0, -1, (a₀*a₀)⁻¹} ∪ prev ∪ {a₀⁻¹ * s⁻¹ | s ∈ prev}
    let forb_b : Finset D :=
      {0, -1, (a₀ * a₀)⁻¹} ∪ prev ∪ (prev.image fun s ↦ a₀⁻¹ * s⁻¹)
    rcases pickFresh forb_b with ⟨b₀, hb₀_c, hb₀_not⟩
    have hb₀0 : b₀ ≠ 0 := fun h ↦ hb₀_not (by simp [forb_b, h])
    have hb₀_neg1 : b₀ ≠ -1 := fun h ↦ hb₀_not (by simp [forb_b, h])
    have hb₀_prev : b₀ ∉ prev := fun h ↦ hb₀_not (by simp [forb_b, h])
    have ha₀_ne_c₀ : a₀ ≠ (a₀ * b₀)⁻¹ := by
      intro h
      apply hb₀_not
      have hb_eq : b₀ = (a₀ * a₀)⁻¹ := by
        have h1 : a₀ * (a₀ * b₀) = 1 := by
          calc a₀ * (a₀ * b₀) = (a₀ * b₀)⁻¹ * (a₀ * b₀) := by rw [← h]
            _ = 1 := inv_mul_cancel₀ (mul_ne_zero ha₀0 hb₀0)
        calc b₀ = (a₀ * a₀)⁻¹ * ((a₀ * a₀) * b₀) := by
              rw [inv_mul_cancel_left₀ (mul_ne_zero ha₀0 ha₀0)]
          _ = (a₀ * a₀)⁻¹ * (a₀ * (a₀ * b₀)) := by rw [mul_assoc]
          _ = (a₀ * a₀)⁻¹ * 1 := by rw [h1]
          _ = (a₀ * a₀)⁻¹ := mul_one _
      simp [forb_b, hb_eq]
    have hc₀_prev : (a₀ * b₀)⁻¹ ∉ prev := by
      intro hmem
      apply hb₀_not
      have hb_eq : b₀ = a₀⁻¹ * ((a₀ * b₀)⁻¹)⁻¹ := by
        rw [inv_inv, inv_mul_cancel_left₀ ha₀0]
      simp only [forb_b, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(a₀ * b₀)⁻¹, hmem, hb_eq.symm⟩
    -- Pick α₀ : Fin m → D avoiding {0} ∪ prev ∪ prev⁻¹
    have pickPairs : ∀ k : ℕ, ∃ β : Fin k → D,
        (∀ r, β r ∈ Subring.center D ∧ β r ≠ 0 ∧ β r ∉ prev ∧ (β r)⁻¹ ∉ prev) := by
      intro k
      let forb_α : Finset D := insert 0 (prev ∪ prev.image Inv.inv)
      rcases pickFresh forb_α with ⟨v, hv_c, hv_not⟩
      have hv0 : v ≠ 0 := fun h ↦ hv_not (by simp [forb_α, h])
      have hv_prev : v ∉ prev := fun h ↦ hv_not (by simp [forb_α, h])
      have hvinv_prev : v⁻¹ ∉ prev := fun h ↦ hv_not (by
        simp only [forb_α, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inr ⟨v⁻¹, h, inv_inv v⟩))
      exact ⟨fun _ ↦ v, fun _ ↦ ⟨hv_c, hv0, hv_prev, hvinv_prev⟩⟩
    rcases pickPairs m with ⟨α₀, hα₀⟩
    refine ⟨Fin.cons a₀ a, Fin.cons b₀ b, Fin.cons α₀ α,
      Fin.cases ⟨ha₀_c, hb₀_c⟩ hab_c,
      Fin.cases ⟨ha₀0, hb₀0, hb₀_neg1, ha₀_ne_c₀⟩ hab_ok,
      Fin.cases (fun r ↦ ⟨(hα₀ r).1, (hα₀ r).2.1⟩) hα_ok, ?_⟩
    intro i j hij
    have hdisj_new : ∀ x : Fin p,
        Disjoint
          (({a₀, b₀, (a₀ * b₀)⁻¹} : Finset D) ∪
            (Finset.univ.image (fun r : Fin m ↦ α₀ r)) ∪
            (Finset.univ.image (fun r : Fin m ↦ (α₀ r)⁻¹)))
          (({a x, b x, (a x * b x)⁻¹} : Finset D) ∪
            (Finset.univ.image (fun r : Fin m ↦ α x r)) ∪
            (Finset.univ.image (fun r : Fin m ↦ (α x r)⁻¹))) := by
      intro x
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have hd_prev : d ∈ prev := Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hd2⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hd1
      rcases hd1 with ((rfl | rfl | rfl) | ⟨r, rfl⟩) | ⟨r, rfl⟩
      · exact ha₀_prev hd_prev
      · exact hb₀_prev hd_prev
      · exact hc₀_prev hd_prev
      · exact (hα₀ r).2.2.1 hd_prev
      · exact (hα₀ r).2.2.2 hd_prev
    revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ hdisj_new j') j
    · refine Fin.cases (fun _ ↦ (hdisj_new i').symm) (fun j' h ↦ ?_) j
      exact hdisj i' j' (fun heq ↦ h (congrArg Fin.succ heq))

/-- Explicit 2-involution factorization of `diag(α_0, α_0⁻¹, …, α_{m-1}, α_{m-1}⁻¹)` in
`M_{2m}(D)` for arbitrary characteristic. -/
private theorem exists_two_involution_diag_even {D : Type*} [DivisionRing D]
    {m : ℕ} (α : Fin m → D) (hα0 : ∀ r, α r ≠ 0) :
    ∃ A B : Matrix (Fin (2 * m)) (Fin (2 * m)) D,
      A ^ 2 = 1 ∧ B ^ 2 = 1 ∧
      A * B = Matrix.diagonal (fun i : Fin (2 * m) ↦
        if i.1 % 2 = 0 then α ⟨i.1 / 2, by omega⟩ else (α ⟨i.1 / 2, by omega⟩)⁻¹) := by
  let swap : Fin (2 * m) → Fin (2 * m) := fun i ↦
    if h : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hswap_inv : ∀ i : Fin (2 * m), swap (swap i) = i := by
    intro i; ext; dsimp only [swap]
    by_cases h1 : i.1 % 2 = 0
    · have h2 : ¬ ((⟨i.1 + 1, by omega⟩ : Fin (2 * m)).1 % 2 = 0) := by dsimp; omega
      rw [dif_pos h1, dif_neg h2]; dsimp
    · have h2 : (⟨i.1 - 1, by omega⟩ : Fin (2 * m)).1 % 2 = 0 := by dsimp; omega
      rw [dif_neg h1, dif_pos h2]; dsimp; omega
  let w : Fin (2 * m) → D := fun i ↦
    if i.1 % 2 = 0 then α ⟨i.1 / 2, by omega⟩ else (α ⟨i.1 / 2, by omega⟩)⁻¹
  have hw_mul : ∀ i : Fin (2 * m), w i * w (swap i) = 1 := by
    intro i
    have hsw : (swap i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by
      dsimp only [swap]; split_ifs <;> rfl
    dsimp only [w]
    by_cases h1 : i.1 % 2 = 0
    · have h2 : (swap i).1 = i.1 + 1 := by rw [hsw, if_pos h1]
      have h3 : (swap i).1 % 2 ≠ 0 := by omega
      rw [if_pos h1, if_neg h3]
      have hfin : (⟨(swap i).1 / 2, by omega⟩ : Fin m) = ⟨i.1 / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
      exact mul_inv_cancel₀ (hα0 _)
    · have h2 : (swap i).1 = i.1 - 1 := by rw [hsw, if_neg h1]
      have h3 : (swap i).1 % 2 = 0 := by omega
      rw [if_neg h1, if_pos h3]
      have hfin : (⟨(swap i).1 / 2, by omega⟩ : Fin m) = ⟨i.1 / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
      exact inv_mul_cancel₀ (hα0 _)
  let A : Matrix (Fin (2 * m)) (Fin (2 * m)) D :=
    Matrix.of fun i j ↦ if j = swap i then w i else 0
  let B : Matrix (Fin (2 * m)) (Fin (2 * m)) D :=
    Matrix.of fun i j ↦ if j = swap i then 1 else 0
  refine ⟨A, B, ?_, ?_, ?_⟩
  · ext i j
    rw [sq, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (swap i)]
    · simp only [A, Matrix.of_apply, ↓reduceIte, hswap_inv i]
      by_cases hij : j = i
      · subst hij; simp [hw_mul j]
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [A, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · ext i j
    rw [sq, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (swap i)]
    · simp only [B, Matrix.of_apply, ↓reduceIte, hswap_inv i, one_mul]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [B, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (swap i)]
    · simp only [A, B, Matrix.of_apply, ↓reduceIte, hswap_inv i, mul_one]
      by_cases hij : i = j
      · subst hij; simp [w]
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [A, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- All-characteristic (division-by-2-free) 3-involution factorization of `diag(a, b, (ab)⁻¹)` in
`M_3(D)` for central `a, b ∈ Z(D)` with `a ≠ 0, b ≠ 0, b ≠ -1, a ≠ (ab)⁻¹`. -/
private theorem exists_three_involution_diag_three {D : Type*} [DivisionRing D]
    {a b : D} (ha_c : a ∈ Subring.center D) (hb_c : b ∈ Subring.center D)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ -1) (hac : a ≠ (a * b)⁻¹) :
    ∃ A B C : Matrix (Fin 3) (Fin 3) D,
      A ^ 2 = 1 ∧ B ^ 2 = 1 ∧ C ^ 2 = 1 ∧
      A * B * C = Matrix.diagonal ![a, b, (a * b)⁻¹] := by
  let c : D := (a * b)⁻¹
  have hc_c : c ∈ Subring.center D := center_inv_mem (Subring.mul_mem _ ha_c hb_c)
  have hc0 : c ≠ 0 := inv_ne_zero (mul_ne_zero ha0 hb0)
  have hac_sub : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hcomm : ∀ x y : D, x ∈ Subring.center D → x * y = y * x := fun x y hx ↦
    (Subring.mem_center_iff.mp hx y).symm
  have habc : a * b * c = 1 := mul_inv_cancel₀ (mul_ne_zero ha0 hb0)
  have hac_eq : a * c = b⁻¹ := by
    calc a * c = a * ((a * b)⁻¹) := rfl
      _ = a * (b⁻¹ * a⁻¹) := by rw [mul_inv_rev]
      _ = b⁻¹ * (a * a⁻¹) := by
          rw [← mul_assoc, hcomm a b⁻¹ ha_c, mul_assoc]
      _ = b⁻¹ := by rw [mul_inv_cancel₀ ha0, mul_one]
  let x₀ : D := (b⁻¹ - 1) * (a - c)⁻¹
  have hx₀_c : x₀ ∈ Subring.center D :=
    Subring.mul_mem _ (Subring.sub_mem _ (center_inv_mem hb_c) (Subring.one_mem _))
      (center_inv_mem (Subring.sub_mem _ ha_c hc_c))
  have hx₀_eq : x₀ * (a - c) = b⁻¹ - 1 := inv_mul_cancel_right₀ hac_sub _
  let δ : D := -(a + c⁻¹)
  have hδ0 : δ ≠ 0 := by
    intro h0
    have h1 : a + c⁻¹ = 0 := neg_eq_zero.mp h0
    have h2 : c * (a + c⁻¹) = 0 := by rw [h1, mul_zero]
    rw [mul_add, mul_inv_cancel₀ hc0, hcomm c a hc_c, hac_eq] at h2
    have h3 : b * (b⁻¹ + 1) = 0 := by rw [h2, mul_zero]
    rw [mul_add, mul_inv_cancel₀ hb0, mul_one, add_comm] at h3
    exact hb1 (eq_neg_of_add_eq_zero_left h3)
  have hδ_c : δ ∈ Subring.center D :=
    Subring.neg_mem _ (Subring.add_mem _ ha_c (center_inv_mem hc_c))
  let C : Matrix (Fin 3) (Fin 3) D := !![x₀, 0, 1 - x₀ * x₀; 0, 1, 0; 1, 0, -x₀]
  let S : Matrix (Fin 3) (Fin 3) D := !![x₀ - c⁻¹, 0, x₀ + a; 0, 1, 0; 1, 0, 1]
  let Sinv : Matrix (Fin 3) (Fin 3) D :=
    !![δ⁻¹, 0, -(δ⁻¹ * (x₀ + a)); 0, 1, 0; -δ⁻¹, 0, δ⁻¹ * (x₀ - c⁻¹)]
  let J₁ : Matrix (Fin 3) (Fin 3) D := !![-1, 0, 0; 0, 0, b; 0, b⁻¹, 0]
  let J₂ : Matrix (Fin 3) (Fin 3) D := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  have hC2 : C ^ 2 = 1 := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [C, mul_sub, sub_mul, mul_assoc] <;> abel
  have hJ₁2 : J₁ ^ 2 = 1 := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [J₁, mul_inv_cancel₀ hb0, inv_mul_cancel₀ hb0]
  have hJ₂2 : J₂ ^ 2 = 1 := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [J₂]
  have hδ_diff : (x₀ - c⁻¹) - (x₀ + a) = δ := by
    dsimp only [δ]; abel
  have hSSinv : S * Sinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [S, Sinv]
    · rw [← sub_eq_add_neg, ← sub_mul, hδ_diff, mul_inv_cancel₀ hδ0]
    · calc -((x₀ - c⁻¹) * (δ⁻¹ * (x₀ + a))) + (x₀ + a) * (δ⁻¹ * (x₀ - c⁻¹))
          = -((x₀ + a) * (δ⁻¹ * (x₀ - c⁻¹))) + (x₀ + a) * (δ⁻¹ * (x₀ - c⁻¹)) := by
            congr 1
            rw [← mul_assoc, hcomm (x₀ - c⁻¹) δ⁻¹ (Subring.sub_mem _ hx₀_c (center_inv_mem hc_c)),
              mul_assoc, hcomm (x₀ - c⁻¹) (x₀ + a) (Subring.sub_mem _ hx₀_c (center_inv_mem hc_c)),
              ← mul_assoc, hcomm δ⁻¹ (x₀ + a) (center_inv_mem hδ_c), mul_assoc]
        _ = 0 := neg_add_cancel _
    · rw [add_comm, ← sub_eq_add_neg, ← mul_sub, hδ_diff, inv_mul_cancel₀ hδ0]
  have hSinvS : Sinv * S = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [S, Sinv]
    · rw [← sub_eq_add_neg, ← mul_sub, hδ_diff, inv_mul_cancel₀ hδ0]
    · rw [add_comm, ← sub_eq_add_neg, ← mul_sub, hδ_diff, inv_mul_cancel₀ hδ0]
  let A : Matrix (Fin 3) (Fin 3) D := S * J₁ * Sinv
  let B : Matrix (Fin 3) (Fin 3) D := S * J₂ * Sinv
  have hA2 : A ^ 2 = 1 := by
    calc A ^ 2 = (S * J₁ * Sinv) * (S * J₁ * Sinv) := sq A
      _ = S * J₁ * (Sinv * S) * J₁ * Sinv := by simp only [mul_assoc]
      _ = S * (J₁ ^ 2) * Sinv := by rw [hSinvS, mul_one, sq]; simp only [mul_assoc]
      _ = S * Sinv := by rw [hJ₁2, mul_one]
      _ = 1 := hSSinv
  have hB2 : B ^ 2 = 1 := by
    calc B ^ 2 = (S * J₂ * Sinv) * (S * J₂ * Sinv) := sq B
      _ = S * J₂ * (Sinv * S) * J₂ * Sinv := by simp only [mul_assoc]
      _ = S * (J₂ ^ 2) * Sinv := by rw [hSinvS, mul_one, sq]; simp only [mul_assoc]
      _ = S * Sinv := by rw [hJ₂2, mul_one]
      _ = 1 := hSSinv
  have hJ12 : J₁ * J₂ = Matrix.diagonal ![-1, b, b⁻¹] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [J₁, J₂, Matrix.diagonal]
  have hkey : S * (J₁ * J₂) = Matrix.diagonal ![a, b, c] * C * S := by
    rw [hJ12]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [S, C, Matrix.diagonal_mul]
    · -- (0, 0): c⁻¹ - x₀ = a * x₀ * (x₀ - c⁻¹) + a * (1 - x₀ * x₀)
      have hstep1 : a * x₀ * (x₀ - c⁻¹) + a * (1 - x₀ * x₀) = a * (1 - x₀ * c⁻¹) := by
        rw [mul_assoc a x₀, ← mul_add]
        congr 1; rw [mul_sub]; abel
      rw [hstep1, mul_sub, mul_one]
      have hstep2 : a * (x₀ * c⁻¹) = a - c⁻¹ + x₀ := by
        have h1 : x₀ * c⁻¹ * (a - c) = a - c⁻¹ := by
          calc x₀ * c⁻¹ * (a - c)
              = (x₀ * (a - c)) * c⁻¹ := by
                rw [mul_assoc, hcomm c⁻¹ (a - c) (center_inv_mem hc_c), ← mul_assoc]
            _ = (b⁻¹ - 1) * c⁻¹ := by rw [hx₀_eq]
            _ = (a * c - 1) * c⁻¹ := by rw [hac_eq]
            _ = a * (c * c⁻¹) - c⁻¹ := by rw [sub_mul, one_mul, mul_assoc]
            _ = a - c⁻¹ := by rw [mul_inv_cancel₀ hc0, mul_one]
        have h2 : x₀ * c⁻¹ * (a - c) = a * (x₀ * c⁻¹) - x₀ := by
          rw [mul_sub, hcomm (x₀ * c⁻¹) a (Subring.mul_mem _ hx₀_c (center_inv_mem hc_c)),
            mul_assoc x₀ c⁻¹ c, inv_mul_cancel₀ hc0, mul_one]
        rw [h2] at h1
        exact eq_add_of_sub_eq h1
      rw [hstep2]; abel
    · -- (0, 2): (x₀ + a) * b⁻¹ = a * x₀ * (x₀ + a) + a * (1 - x₀ * x₀)
      have hstep1 : a * x₀ * (x₀ + a) + a * (1 - x₀ * x₀) = a * (1 + x₀ * a) := by
        rw [mul_assoc a x₀, ← mul_add]
        congr 1; rw [mul_add]; abel
      rw [hstep1, mul_add, mul_one, ← hac_eq]
      have h1 : (x₀ + a) * (a * c) = a * (x₀ * c) + a * (a * c) := by
        rw [add_mul]
        congr 1
        rw [← mul_assoc, hcomm x₀ a hx₀_c, mul_assoc]
      have h2 : a * (x₀ * a) - a * (x₀ * c) = a * (a * c) - a := by
        calc a * (x₀ * a) - a * (x₀ * c)
            = a * (x₀ * (a - c)) := by rw [← mul_sub, ← mul_sub]
          _ = a * (b⁻¹ - 1) := by rw [hx₀_eq]
          _ = a * (a * c - 1) := by rw [hac_eq]
          _ = a * (a * c) - a := by rw [mul_sub, mul_one]
      rw [h1]
      exact eq_of_sub_eq_zero (by
        have h3 : a * (x₀ * c) + a * (a * c) - (a + a * (x₀ * a)) =
            (a * (a * c) - a) - (a * (x₀ * a) - a * (x₀ * c)) := by abel
        rw [h3, h2, sub_self])
    · -- (2, 0): -1 = c * (x₀ - c⁻¹) + -(c * x₀)
      rw [mul_sub, mul_inv_cancel₀ hc0]; abel
    · -- (2, 2): b⁻¹ = c * (x₀ + a) + -(c * x₀)
      rw [mul_add, ← hac_eq, hcomm c a hc_c]; abel
  have hABC : A * B * C = Matrix.diagonal ![a, b, c] := by
    have hAB : A * B = S * (J₁ * J₂) * Sinv := by
      calc A * B = (S * J₁ * Sinv) * (S * J₂ * Sinv) := rfl
        _ = S * J₁ * (Sinv * S) * J₂ * Sinv := by simp only [mul_assoc]
        _ = S * (J₁ * J₂) * Sinv := by rw [hSinvS, mul_one]; simp only [mul_assoc]
    calc A * B * C = S * (J₁ * J₂) * Sinv * C := by rw [hAB]
      _ = (Matrix.diagonal ![a, b, c] * C * S) * Sinv * C := by rw [hkey]
      _ = Matrix.diagonal ![a, b, c] * C * (S * Sinv) * C := by simp only [mul_assoc]
      _ = Matrix.diagonal ![a, b, c] * (C ^ 2) := by rw [hSSinv, mul_one, sq, mul_assoc]
      _ = Matrix.diagonal ![a, b, c] := by rw [hC2, mul_one]
  exact ⟨A, B, C, hA2, hB2, hC2, hABC⟩

/-- **Theorem 3a (Constant Involution-Width Collapse `≤ 4` for Even Matrix Dimension)**:
For every division ring `D` with infinite center (`Infinite (Subring.center D)`), every even
`n ≥ 2`, every finite poset `P`, and every unit-diagonal `U ∈ I₁(P, M_n(D))`, `U` is a product
of `4` involutions. -/
theorem matrix_involution_width_le_four_even
    {D P : Type*} [DivisionRing D] (hinf : Infinite (Subring.center D))
    {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P) (hU : ∀ x : P, U x x = 1) :
    IsProdInvolutions U 4 := by
  classical
  rcases heven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := (two_mul m).symm
  let eFin : Fin (m + m) ≃ Fin (2 * m) := finCongr h2m
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  rcases exists_disjoint_pairs_center hinf (Fintype.card P * m) with ⟨αall, hcent_all, hne0_all, hdisj_all⟩
  let idx : P → Fin m → Fin (Fintype.card P * m) := fun x r ↦
    ⟨(eP x).1 * m + r.1, by
      have hx := (eP x).isLt
      have hr := r.isLt
      calc (eP x).1 * m + r.1 < (eP x).1 * m + m := Nat.add_lt_add_left hr _
        _ = ((eP x).1 + 1) * m := by rw [Nat.succ_mul]
        _ ≤ Fintype.card P * m := Nat.mul_le_mul_right m hx⟩
  have hidx_inj : ∀ {x y : P} {r s : Fin m}, idx x r = idx y s → x = y ∧ r = s := by
    intro x y r s heq
    have hval : (eP x).1 * m + r.1 = (eP y).1 * m + s.1 := congrArg Fin.val heq
    have hr := r.isLt
    have hs := s.isLt
    have hmpos : 0 < m := by omega
    have hq : (eP x).1 = (eP y).1 := by
      have h1 := congrArg (· / m) hval
      rw [Nat.mul_comm (eP x).1 m, Nat.mul_comm (eP y).1 m,
        Nat.mul_add_div hmpos, Nat.mul_add_div hmpos,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, add_zero, add_zero] at h1
      exact h1
    have hrem : r.1 = s.1 := by
      rw [hq] at hval; omega
    exact ⟨eP.injective (Fin.ext hq), Fin.ext hrem⟩
  let lam : P → Fin (m + m) → D := fun x i ↦
    let j := eFin i
    if j.1 % 2 = 0 then αall (idx x ⟨j.1 / 2, by omega⟩)
    else (αall (idx x ⟨j.1 / 2, by omega⟩))⁻¹
  have hlam_cent : ∀ x i, lam x i ∈ Subring.center D := fun x i ↦ by
    dsimp only [lam]
    split_ifs
    · exact hcent_all _
    · exact center_inv_mem (hcent_all _)
  have hlam_disj : ∀ {x y : P}, x < y → ∀ i j : Fin (m + m), lam x i ≠ lam y j := by
    intro x y hxy i j
    have hne_xy : x ≠ y := ne_of_lt hxy
    dsimp only [lam]
    have hne_idx : ∀ r s : Fin m, idx x r ≠ idx y s := fun r s h ↦ hne_xy (hidx_inj h).1
    split_ifs
    · exact (hdisj_all _ _ (hne_idx _ _)).1
    · exact (hdisj_all _ _ (hne_idx _ _)).2
    · intro h
      exact (hdisj_all _ _ (hne_idx _ _).symm).2 h.symm
    · intro h
      exact (hdisj_all _ _ (hne_idx _ _)).1 (inv_injective h)
  rcases exists_sylvester_conjugation lam hlam_cent hlam_disj U hU with
    ⟨T, Tinv, hTTinv, hTinvT, hconj⟩
  have hfact : ∀ x : P, ∃ A B : Matrix (Fin (m + m)) (Fin (m + m)) D,
      A ^ 2 = 1 ∧ B ^ 2 = 1 ∧ A * B = Matrix.diagonal (lam x) := by
    intro x
    rcases exists_two_involution_diag_even (fun r : Fin m ↦ αall (idx x r))
      (fun r ↦ hne0_all _) with ⟨A', B', hA', hB', hAB'⟩
    let A : Matrix (Fin (m + m)) (Fin (m + m)) D := A'.submatrix eFin eFin
    let B : Matrix (Fin (m + m)) (Fin (m + m)) D := B'.submatrix eFin eFin
    refine ⟨A, B, ?_, ?_, ?_⟩
    · rw [sq, Matrix.submatrix_mul_equiv, ← sq, hA', Matrix.submatrix_one_equiv]
    · rw [sq, Matrix.submatrix_mul_equiv, ← sq, hB', Matrix.submatrix_one_equiv]
    · rw [Matrix.submatrix_mul_equiv, hAB']
      ext i j
      by_cases hij : i = j
      · subst hij; simp [lam]
      · have hene : eFin i ≠ eFin j := fun h ↦ hij (eFin.injective h)
        simp [hij, hene]
  let A_diag : IncidenceAlgebra (Matrix (Fin (m + m)) (Fin (m + m)) D) P :=
    diagonal fun x ↦ (hfact x).choose
  let B_diag : IncidenceAlgebra (Matrix (Fin (m + m)) (Fin (m + m)) D) P :=
    diagonal fun x ↦ (hfact x).choose_spec.choose
  have hA2 : A_diag ^ 2 = 1 := by
    refine IncidenceAlgebra.ext fun x y ↦ ?_
    rw [sq, diagonal_mul_apply, diagonal_apply, one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, ← sq]; exact (hfact x).choose_spec.choose_spec.1
    · simp [hxy]
  have hB2 : B_diag ^ 2 = 1 := by
    refine IncidenceAlgebra.ext fun x y ↦ ?_
    rw [sq, diagonal_mul_apply, diagonal_apply, one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, ← sq]; exact (hfact x).choose_spec.choose_spec.2.1
    · simp [hxy]
  have hD₀ : diagonal (fun x ↦ Matrix.diagonal (lam x)) = A_diag * B_diag := by
    refine IncidenceAlgebra.ext fun x y ↦ ?_
    rw [diagonal_mul_apply, diagonal_apply, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; exact (hfact x).choose_spec.choose_spec.2.2.symm
    · simp [hxy]
  have hU_eq : U = B_diag * A_diag * (T * A_diag * Tinv) * (T * B_diag * Tinv) := by
    have hD₀_inv : (B_diag * A_diag) * (A_diag * B_diag) = 1 := by
      calc (B_diag * A_diag) * (A_diag * B_diag)
          = B_diag * (A_diag ^ 2) * B_diag := by rw [sq]; simp only [mul_assoc]
        _ = B_diag ^ 2 := by rw [hA2, mul_one, sq]
        _ = 1 := hB2
    have hconj' : (A_diag * B_diag) * U = T * (A_diag * B_diag) * Tinv := by
      rw [← hD₀]
      calc diagonal (fun x ↦ Matrix.diagonal (lam x)) * U
          = (diagonal (fun x ↦ Matrix.diagonal (lam x)) * U) * (T * Tinv) := by rw [hTTinv, mul_one]
        _ = ((diagonal (fun x ↦ Matrix.diagonal (lam x)) * U) * T) * Tinv := by rw [← mul_assoc]
        _ = (T * diagonal (fun x ↦ Matrix.diagonal (lam x))) * Tinv := by rw [hconj]
    calc U = 1 * U := (one_mul U).symm
      _ = ((B_diag * A_diag) * (A_diag * B_diag)) * U := by rw [hD₀_inv]
      _ = (B_diag * A_diag) * ((A_diag * B_diag) * U) := by rw [mul_assoc]
      _ = (B_diag * A_diag) * (T * (A_diag * B_diag) * Tinv) := by rw [hconj']
      _ = B_diag * A_diag * (T * A_diag * (Tinv * T) * B_diag * Tinv) := by
          rw [hTinvT, mul_one]; simp only [mul_assoc]
      _ = B_diag * A_diag * (T * A_diag * Tinv) * (T * B_diag * Tinv) := by simp only [mul_assoc]
  refine ⟨[B_diag, A_diag, T * A_diag * Tinv, T * B_diag * Tinv], rfl, ?_, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hB2
    · exact hA2
    · calc (T * A_diag * Tinv) ^ 2
          = T * A_diag * (Tinv * T) * A_diag * Tinv := by rw [sq]; simp only [mul_assoc]
        _ = T * (A_diag ^ 2) * Tinv := by rw [hTinvT, mul_one, sq]; simp only [mul_assoc]
        _ = T * Tinv := by rw [hA2, mul_one]
        _ = 1 := hTTinv
    · calc (T * B_diag * Tinv) ^ 2
          = T * B_diag * (Tinv * T) * B_diag * Tinv := by rw [sq]; simp only [mul_assoc]
        _ = T * (B_diag ^ 2) * Tinv := by rw [hTinvT, mul_one, sq]; simp only [mul_assoc]
        _ = T * Tinv := by rw [hB2, mul_one]
        _ = 1 := hTTinv
  · rw [hU_eq]; simp [mul_assoc]

/-- **Theorem 3b (Constant Involution-Width Collapse `≤ 6` for Odd Matrix Dimension `≥ 3`)**:
For every division ring `D` with infinite center (`Infinite (Subring.center D)`), every odd
`n ≥ 3`, every finite poset `P`, and every unit-diagonal `U ∈ I₁(P, M_n(D))`, `U` is a product
of `6` involutions (valid in all characteristics, including `char = 2`). -/
theorem matrix_involution_width_le_six_odd
    {D P : Type*} [DivisionRing D] (hinf : Infinite (Subring.center D))
    {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P) (hU : ∀ x : P, U x x = 1) :
    IsProdInvolutions U 6 := by
  classical
  rcases hodd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  let m := k - 1
  have h32m : 2 * k + 1 = 3 + 2 * m := by omega
  let eSplit : Fin (2 * k + 1) ≃ Fin 3 ⊕ Fin (2 * m) :=
    (finCongr h32m).trans finSumFinEquiv.symm
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  rcases exists_disjoint_triples_and_pairs_center hinf (Fintype.card P) m with
    ⟨a, b, α, hab_c, hab_ok, hα_ok, hdisj⟩
  let lamSum : P → Fin 3 ⊕ Fin (2 * m) → D := fun x s ↦
    match s with
    | Sum.inl i => (![a (eP x), b (eP x), (a (eP x) * b (eP x))⁻¹] : Fin 3 → D) i
    | Sum.inr j =>
      if j.1 % 2 = 0 then α (eP x) ⟨j.1 / 2, by omega⟩
      else (α (eP x) ⟨j.1 / 2, by omega⟩)⁻¹
  let lam : P → Fin (2 * k + 1) → D := fun x i ↦ lamSum x (eSplit i)
  have hlam_cent : ∀ x i, lam x i ∈ Subring.center D := fun x i ↦ by
    dsimp only [lam, lamSum]
    cases hs : eSplit i with
    | inl j =>
      dsimp only
      fin_cases j
      · exact (hab_c (eP x)).1
      · exact (hab_c (eP x)).2
      · exact center_inv_mem (Subring.mul_mem _ (hab_c (eP x)).1 (hab_c (eP x)).2)
    | inr j =>
      dsimp only
      split_ifs
      · exact (hα_ok (eP x) _).1
      · exact center_inv_mem (hα_ok (eP x) _).1
  have hlam_mem : ∀ x i, lam x i ∈
      (({a (eP x), b (eP x), (a (eP x) * b (eP x))⁻¹} : Finset D) ∪
        (Finset.univ.image (fun r : Fin m ↦ α (eP x) r)) ∪
        (Finset.univ.image (fun r : Fin m ↦ (α (eP x) r)⁻¹))) := by
    intro x i
    dsimp only [lam, lamSum]
    cases hs : eSplit i with
    | inl j =>
      dsimp only
      fin_cases j <;> simp
    | inr j =>
      dsimp only
      split_ifs
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hlam_disj : ∀ {x y : P}, x < y → ∀ i j : Fin (2 * k + 1), lam x i ≠ lam y j := by
    intro x y hxy i j heq
    have hne : eP x ≠ eP y := fun h ↦ ne_of_lt hxy (eP.injective h)
    have hd := hdisj (eP x) (eP y) hne
    exact Finset.disjoint_left.mp hd (hlam_mem x i) (heq ▸ hlam_mem y j)
  rcases exists_sylvester_conjugation lam hlam_cent hlam_disj U hU with
    ⟨T, Tinv, hTTinv, hTinvT, hconj⟩
  have hfact : ∀ x : P, ∃ A B C : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) D,
      A ^ 2 = 1 ∧ B ^ 2 = 1 ∧ C ^ 2 = 1 ∧ A * B * C = Matrix.diagonal (lam x) := by
    intro x
    rcases exists_three_involution_diag_three (hab_c (eP x)).1 (hab_c (eP x)).2
      (hab_ok (eP x)).1 (hab_ok (eP x)).2.1 (hab_ok (eP x)).2.2.1 (hab_ok (eP x)).2.2.2 with
      ⟨A₃, B₃, C₃, hA₃, hB₃, hC₃, hABC₃⟩
    rcases exists_two_involution_diag_even (fun r : Fin m ↦ α (eP x) r)
      (fun r ↦ (hα_ok (eP x) r).2) with ⟨A₂, B₂, hA₂, hB₂, hAB₂⟩
    let A' := Matrix.fromBlocks A₃ 0 0 A₂
    let B' := Matrix.fromBlocks B₃ 0 0 B₂
    let C' := Matrix.fromBlocks C₃ 0 0 (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) D)
    have hA'2 : A' ^ 2 = 1 := by
      rw [sq, Matrix.fromBlocks_multiply]
      simp [← sq, hA₃, hA₂, Matrix.fromBlocks_one]
    have hB'2 : B' ^ 2 = 1 := by
      rw [sq, Matrix.fromBlocks_multiply]
      simp [← sq, hB₃, hB₂, Matrix.fromBlocks_one]
    have hC'2 : C' ^ 2 = 1 := by
      rw [sq, Matrix.fromBlocks_multiply]
      simp [← sq, hC₃, Matrix.fromBlocks_one]
    have hABC' : A' * B' * C' = Matrix.diagonal (lamSum x) := by
      dsimp only [A', B', C']
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, hABC₃, hAB₂]
      ext s t
      cases s <;> cases t <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.diagonal_apply, lamSum,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    let A := A'.submatrix eSplit eSplit
    let B := B'.submatrix eSplit eSplit
    let C := C'.submatrix eSplit eSplit
    refine ⟨A, B, C, ?_, ?_, ?_, ?_⟩
    · rw [sq, Matrix.submatrix_mul_equiv, ← sq, hA'2, Matrix.submatrix_one_equiv]
    · rw [sq, Matrix.submatrix_mul_equiv, ← sq, hB'2, Matrix.submatrix_one_equiv]
    · rw [sq, Matrix.submatrix_mul_equiv, ← sq, hC'2, Matrix.submatrix_one_equiv]
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hABC']
      ext i j
      by_cases hij : i = j
      · subst hij; simp [lam]
      · have hene : eSplit i ≠ eSplit j := fun h ↦ hij (eSplit.injective h)
        simp [hij, hene]
  let A_diag : IncidenceAlgebra (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) D) P :=
    diagonal fun x ↦ (hfact x).choose
  let B_diag : IncidenceAlgebra (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) D) P :=
    diagonal fun x ↦ (hfact x).choose_spec.choose
  let C_diag : IncidenceAlgebra (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) D) P :=
    diagonal fun x ↦ (hfact x).choose_spec.choose_spec.choose
  have hA2 : A_diag ^ 2 = 1 := by
    refine IncidenceAlgebra.ext fun x y ↦ ?_
    rw [sq, diagonal_mul_apply, diagonal_apply, one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, ← sq]; exact (hfact x).choose_spec.choose_spec.choose_spec.1
    · simp [hxy]
  have hB2 : B_diag ^ 2 = 1 := by
    refine IncidenceAlgebra.ext fun x y ↦ ?_
    rw [sq, diagonal_mul_apply, diagonal_apply, one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, ← sq]; exact (hfact x).choose_spec.choose_spec.choose_spec.2.1
    · simp [hxy]
  have hC2 : C_diag ^ 2 = 1 := by
    refine IncidenceAlgebra.ext fun x y ↦ ?_
    rw [sq, diagonal_mul_apply, diagonal_apply, one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, ← sq]; exact (hfact x).choose_spec.choose_spec.choose_spec.2.2.1
    · simp [hxy]
  have hD₀ : diagonal (fun x ↦ Matrix.diagonal (lam x)) = A_diag * B_diag * C_diag := by
    refine IncidenceAlgebra.ext fun x y ↦ ?_
    rw [mul_assoc, diagonal_mul_apply, diagonal_mul_apply, diagonal_apply, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; rw [← mul_assoc]
      exact (hfact x).choose_spec.choose_spec.choose_spec.2.2.2.symm
    · simp [hxy]
  have hD₀_inv : (C_diag * B_diag * A_diag) * (A_diag * B_diag * C_diag) = 1 := by
    calc (C_diag * B_diag * A_diag) * (A_diag * B_diag * C_diag)
        = C_diag * B_diag * (A_diag ^ 2) * B_diag * C_diag := by rw [sq]; simp only [mul_assoc]
      _ = C_diag * (B_diag ^ 2) * C_diag := by rw [hA2, mul_one, sq]; simp only [mul_assoc]
      _ = C_diag ^ 2 := by rw [hB2, mul_one, sq]
      _ = 1 := hC2
  have hU_eq : U = C_diag * B_diag * A_diag *
      (T * A_diag * Tinv) * (T * B_diag * Tinv) * (T * C_diag * Tinv) := by
    have hconj' : (A_diag * B_diag * C_diag) * U = T * (A_diag * B_diag * C_diag) * Tinv := by
      rw [← hD₀]
      calc diagonal (fun x ↦ Matrix.diagonal (lam x)) * U
          = (diagonal (fun x ↦ Matrix.diagonal (lam x)) * U) * (T * Tinv) := by rw [hTTinv, mul_one]
        _ = ((diagonal (fun x ↦ Matrix.diagonal (lam x)) * U) * T) * Tinv := by rw [← mul_assoc]
        _ = (T * diagonal (fun x ↦ Matrix.diagonal (lam x))) * Tinv := by rw [hconj]
    calc U = 1 * U := (one_mul U).symm
      _ = ((C_diag * B_diag * A_diag) * (A_diag * B_diag * C_diag)) * U := by rw [hD₀_inv]
      _ = (C_diag * B_diag * A_diag) * ((A_diag * B_diag * C_diag) * U) := by rw [mul_assoc]
      _ = (C_diag * B_diag * A_diag) * (T * (A_diag * B_diag * C_diag) * Tinv) := by rw [hconj']
      _ = C_diag * B_diag * A_diag *
            (T * A_diag * (Tinv * T) * B_diag * (Tinv * T) * C_diag * Tinv) := by
          rw [hTinvT, mul_one, mul_one]; simp only [mul_assoc]
      _ = C_diag * B_diag * A_diag *
            (T * A_diag * Tinv) * (T * B_diag * Tinv) * (T * C_diag * Tinv) := by
          simp only [mul_assoc]
  refine ⟨[C_diag, B_diag, A_diag, T * A_diag * Tinv, T * B_diag * Tinv, T * C_diag * Tinv],
    rfl, ?_, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hC2
    · exact hB2
    · exact hA2
    · calc (T * A_diag * Tinv) ^ 2
          = T * A_diag * (Tinv * T) * A_diag * Tinv := by rw [sq]; simp only [mul_assoc]
        _ = T * (A_diag ^ 2) * Tinv := by rw [hTinvT, mul_one, sq]; simp only [mul_assoc]
        _ = T * Tinv := by rw [hA2, mul_one]
        _ = 1 := hTTinv
    · calc (T * B_diag * Tinv) ^ 2
          = T * B_diag * (Tinv * T) * B_diag * Tinv := by rw [sq]; simp only [mul_assoc]
        _ = T * (B_diag ^ 2) * Tinv := by rw [hTinvT, mul_one, sq]; simp only [mul_assoc]
        _ = T * Tinv := by rw [hB2, mul_one]
        _ = 1 := hTTinv
    · calc (T * C_diag * Tinv) ^ 2
          = T * C_diag * (Tinv * T) * C_diag * Tinv := by rw [sq]; simp only [mul_assoc]
        _ = T * (C_diag ^ 2) * Tinv := by rw [hTinvT, mul_one, sq]; simp only [mul_assoc]
        _ = T * Tinv := by rw [hC2, mul_one]
        _ = 1 := hTTinv
  · rw [hU_eq]; simp [mul_assoc]

/-- **Theorem 3 (Uniform Constant Involution-Width Collapse over Infinite-Center Matrix Rings)**:
For every division ring `D` with infinite center, every `n ≥ 2`, every finite poset `P`, and every
unit-diagonal `U ∈ I₁(P, M_n(D))`, `IsProdInvolutionsLe U (if Even n then 4 else 6)` (and hence
uniformly `IsProdInvolutionsLe U 6`). -/
theorem matrix_involution_width_le_six
    {D P : Type*} [DivisionRing D] (hinf : Infinite (Subring.center D))
    {n : ℕ} (hn2 : 2 ≤ n)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P) (hU : ∀ x : P, U x x = 1) :
    IsProdInvolutionsLe U (if Even n then 4 else 6) := by
  by_cases heven : Even n
  · rw [if_pos heven]
    exact ⟨4, le_rfl, matrix_involution_width_le_four_even hinf hn2 heven U hU⟩
  · rw [if_neg heven]
    have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hn3 : 3 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
    exact ⟨6, le_rfl, matrix_involution_width_le_six_odd hinf hn3 hodd U hU⟩

end MatrixCollapse

/-! ### 4. Arbitrary Division Ring Unboundedness & Exact Extremal Height Functions -/

section DivisionRingUnboundedness

private theorem sq_eq_one_iff_noZeroDivisors {D : Type*} [Ring D] [NoZeroDivisors D] {r : D} :
    r * r = 1 ↔ r = 1 ∨ r = -1 := by
  constructor
  · intro hr
    have h0 : (r - 1) * (r + 1) = 0 := by
      calc (r - 1) * (r + 1) = r * r + r - r - 1 := by
            rw [sub_mul, mul_add, mul_one, one_mul]; abel
        _ = r * r - 1 := by abel
        _ = 0 := sub_eq_zero.mpr hr
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> simp

private theorem hasse_colorable_of_zeta_isProdInvolutions_noZeroDivisors
    {D P : Type*} [Ring D] [NoZeroDivisors D] [Nontrivial D] (h2 : (2 : D) ≠ 0)
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (hedge : ∃ x y : P, x ⋖ y) {k : ℕ}
    (hk : IsProdInvolutions (zeta D P) k) :
    1 ≤ k ∧ (SimpleGraph.hasse P).Colorable (2 ^ (k - 1)) := by
  classical
  rcases hk with ⟨L, rfl, hL, hzeta⟩
  have hne : L ≠ [] := by
    rintro rfl
    rcases hedge with ⟨x, y, hxy⟩
    have h1 : (zeta D P) x y = (1 : IncidenceAlgebra D P) x y := by rw [hzeta]; rfl
    simp [hxy.le, hxy.ne] at h1
  have hlen : 1 ≤ L.length := List.length_pos_of_ne_nil hne
  refine ⟨hlen, ?_⟩
  let col : P → (Fin (L.length - 1) → Bool) := fun x i ↦
    decide ((L[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _))) x x = 1)
  have hvalid : ∀ {x y : P}, (SimpleGraph.hasse P).Adj x y → col x ≠ col y := by
    have hcov_ne : ∀ {x y : P}, x ⋖ y → col x ≠ col y := by
      intro x y hxy hcol
      have hdiag_sign : ∀ A ∈ L, ∀ z : P, A z z = 1 ∨ A z z = -1 := by
        intro A hA z
        have h := congrArg (fun f : IncidenceAlgebra D P ↦ f z z) (hL A hA)
        rw [sq, mul_apply_diag, one_apply, if_pos rfl] at h
        exact sq_eq_one_iff_noZeroDivisors.mp h
      have hsame_lt : ∀ i : Fin (L.length - 1),
          (L[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _))) x x =
          (L[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _))) y y := by
        intro i
        have hdec := congrFun hcol i
        dsimp only [col] at hdec
        rcases hdiag_sign (L[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)))
            (List.getElem_mem _) x with hx | hx <;>
          rcases hdiag_sign (L[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)))
            (List.getElem_mem _) y with hy | hy
        · rw [hx, hy]
        · have hne1 : (-1 : D) ≠ 1 := by
            intro h; exact h2 (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h.symm)
          simp [hx, hy, hne1] at hdec
        · have hne1 : (-1 : D) ≠ 1 := by
            intro h; exact h2 (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h.symm)
          simp [hx, hy, hne1] at hdec
        · rw [hx, hy]
      have hsame_all : ∀ i : Fin L.length, L[i] x x = L[i] y y := by
        intro i
        by_cases hi : i.1 < L.length - 1
        · exact hsame_lt ⟨i.1, hi⟩
        · have hlast : i.1 = L.length - 1 := by omega
          have hprod_x : (L.map (fun A ↦ A x x)).prod = 1 := by
            rw [← list_prod_diag_eq_map_prod L x, ← hzeta]; simp
          have hprod_y : (L.map (fun A ↦ A y y)).prod = 1 := by
            rw [← list_prod_diag_eq_map_prod L y, ← hzeta]; simp
          have hsplit : L = L.take (L.length - 1) ++ [L[L.length - 1]'(by omega)] := by
            conv_lhs => rw [← List.take_append_drop (L.length - 1) L]
            congr 1
            have hd : L.drop (L.length - 1) = [L[L.length - 1]'(by omega)] := by
              rw [List.drop_eq_getElem_cons (by omega)]
              simp [Nat.sub_add_cancel hlen]
            exact hd
          have htake_eq : (L.take (L.length - 1)).map (fun A ↦ A x x) =
              (L.take (L.length - 1)).map (fun A ↦ A y y) := by
            apply List.ext_getElem
            · simp
            · intro j hj _
              simp only [List.length_map, List.length_take, lt_min_iff] at hj
              simp only [List.getElem_map, List.getElem_take]
              exact hsame_lt ⟨j, hj.1⟩
          rw [hsplit] at hprod_x hprod_y
          simp only [List.map_append, List.map_singleton, List.prod_append,
            List.prod_singleton] at hprod_x hprod_y
          rw [htake_eq] at hprod_x
          have hp_sq : ((L.take (L.length - 1)).map (fun A ↦ A y y)).prod *
              ((L.take (L.length - 1)).map (fun A ↦ A y y)).prod = 1 := by
            have hcomm_sign : ∀ l : List D, (∀ d ∈ l, d = 1 ∨ d = -1) → l.prod = 1 ∨ l.prod = -1 := by
              intro l hl
              induction l with
              | nil => exact Or.inl rfl
              | cons a t iht =>
                rcases hl a List.mem_cons_self with rfl | rfl <;>
                  rcases iht (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)) with ht | ht <;>
                  simp [ht]
            rcases hcomm_sign ((L.take (L.length - 1)).map (fun A ↦ A y y)) (fun d hd ↦ by
              rcases List.mem_map.mp hd with ⟨A, hA, rfl⟩
              exact hdiag_sign A (List.mem_of_mem_take hA) y) with h1 | h1 <;>
              (rw [h1]; simp)
          have hlast_eq : (L[L.length - 1]'(by omega)) x x = (L[L.length - 1]'(by omega)) y y := by
            have h3 : ((L.take (L.length - 1)).map (fun A ↦ A y y)).prod *
                (L[L.length - 1]'(by omega)) x x =
                ((L.take (L.length - 1)).map (fun A ↦ A y y)).prod *
                (L[L.length - 1]'(by omega)) y y := hprod_x.trans hprod_y.symm
            have h4 := congrArg (fun v ↦ ((L.take (L.length - 1)).map (fun A ↦ A y y)).prod * v) h3
            simpa only [← mul_assoc, hp_sq, one_mul] using h4
          have hi_eq : L[i] = L[L.length - 1]'(by omega) := by
            rw [Fin.getElem_fin]; congr 1
          rw [hi_eq]
          exact hlast_eq
      have hoff_zero : ∀ i : Fin L.length, L[i] x y = 0 := by
        intro i
        have hsq := congrArg (fun f : IncidenceAlgebra D P ↦ f x y) (hL L[i] (List.getElem_mem _))
        rw [sq, mul_apply_covBy _ _ hxy, one_apply, if_neg hxy.ne, ← hsame_all i] at hsq
        rcases hdiag_sign L[i] (List.getElem_mem _) x with h1 | h1
        · rw [h1, one_mul, mul_one] at hsq
          have h2x : (2 : D) * L[i] x y = 0 := by
            rw [← one_add_one_eq_two, add_mul, one_mul]; exact hsq
          exact (mul_eq_zero.mp h2x).resolve_left h2
        · rw [h1, neg_one_mul, mul_neg_one] at hsq
          have h2x : (2 : D) * L[i] x y = 0 := by
            rw [← one_add_one_eq_two, add_mul, one_mul]
            exact neg_eq_zero.mp (by rw [neg_add]; exact hsq)
          exact (mul_eq_zero.mp h2x).resolve_left h2
      have hzeta_xy : L.prod x y = 0 := by
        rw [list_prod_apply_covBy_general L hxy]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hoff_zero i, mul_zero, zero_mul]
      rw [← hzeta] at hzeta_xy
      simp [hxy.le] at hzeta_xy
    intro x y hadj
    rcases hadj with hxy | hyx
    · exact hcov_ne hxy
    · exact (hcov_ne hyx).symm
  have hcol : (SimpleGraph.hasse P).Colorable (Fintype.card (Fin (L.length - 1) → Bool)) :=
    ⟨SimpleGraph.Coloring.mk (fun x ↦ Fintype.equivFin _ (col x)) fun hadj h ↦
      hvalid hadj ((Fintype.equivFin _).injective h)⟩
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcol

/-- **Theorem 4a (Exact Extremal Height Function over Arbitrary Division Rings, `char ≠ 2`)**:
For every division ring `D` (not necessarily commutative, e.g. `ℍ`) with `(2 : D) ≠ 0` and every
height `h ≥ 2`, the extremal involution width is `1 + ⌈log₂ h⌉`, achieved with zero error by
`ZykovPoset (h - 1)`. -/
theorem extremal_involution_width_of_height_divisionRing_char_ne_two
    {D : Type*} [DivisionRing D] (h2 : (2 : D) ≠ 0) {h : ℕ} (hh : 2 ≤ h) :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (r : P → Fin h), (∀ {x y : P}, x < y → r x < r y) →
        ∀ (U : IncidenceAlgebra D P), (∀ x, U x x ^ 2 = 1) →
        IsProdInvolutions U (Nat.clog 2 h + 1)) ∧
    (IsProdInvolutions (zeta D (ZykovPoset (h - 1))) (Nat.clog 2 h + 1) ∧
     ¬ IsProdInvolutionsLe (zeta D (ZykovPoset (h - 1))) (Nat.clog 2 h)) := by
  set m := Nat.clog 2 h
  have hle_pow : h ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) h
  have hm1 : 1 ≤ m := by
    by_contra h0
    have heq : m = 0 := by omega
    have hle : h ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
    omega
  have hlt_pow : 2 ^ (m - 1) < h := by
    by_contra hge
    push Not at hge
    have hle : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
    omega
  have hupper : ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (r : P → Fin h), (∀ {x y : P}, x < y → r x < r y) →
      ∀ (U : IncidenceAlgebra D P), (∀ x, U x x ^ 2 = 1) →
      IsProdInvolutions U (m + 1) := by
    intro P _ _ _ _ r hr U hU
    let r' : P → Fin (2 ^ m) := fun x ↦ ⟨(r x).val, lt_of_lt_of_le (r x).isLt hle_pow⟩
    exact isProdInvolutions_of_fin_pow_two_rank m r' (fun hxy ↦ hr hxy) U hU
  refine ⟨hupper, ?_, ?_⟩
  · let rZ : ZykovPoset (h - 1) → Fin h :=
      fun x ↦ ⟨(ZykovPoset.strictRank (h - 1) x).val, by
        have := (ZykovPoset.strictRank (h - 1) x).isLt; omega⟩
    exact hupper (ZykovPoset (h - 1)) rZ (fun hxy ↦ ZykovPoset.strictRank_strictMono (h - 1) hxy)
      (zeta D (ZykovPoset (h - 1))) (fun x ↦ by simp)
  · rintro ⟨j, hjm, hjprod⟩
    have hedge : ∃ x y : ZykovPoset (h - 1), x ⋖ y := ZykovPoset.exists_covBy (by omega)
    have ⟨_, hcol⟩ := hasse_colorable_of_zeta_isProdInvolutions_noZeroDivisors h2 hedge hjprod
    have hpow_le : 2 ^ (j - 1) ≤ h - 1 := by
      have h1 : 2 ^ (j - 1) ≤ 2 ^ (m - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right hjm 1)
      omega
    exact ZykovPoset.hasse_not_colorable (h - 1) (hcol.mono hpow_le)

/-- **Theorem 4b (Exact Extremal Height Function over Arbitrary Division Rings, `char = 2`)**:
For every division ring `D` with `(2 : D) = 0` and every height `h ≥ 2`, the extremal involution
width is `⌈log₂ h⌉`, achieved with zero error by `ZykovPoset (h - 1)`. -/
theorem extremal_involution_width_of_height_divisionRing_char_two
    {D : Type*} [DivisionRing D] (h2 : (2 : D) = 0) {h : ℕ} (hh : 2 ≤ h) :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (r : P → Fin h), (∀ {x y : P}, x < y → r x < r y) →
        ∀ (U : IncidenceAlgebra D P), (∀ x, U x x = 1) →
        IsProdInvolutions U (Nat.clog 2 h)) ∧
    (IsProdInvolutions (zeta D (ZykovPoset (h - 1))) (Nat.clog 2 h) ∧
     ¬ IsProdInvolutionsLe (zeta D (ZykovPoset (h - 1))) (Nat.clog 2 h - 1)) :=
  extremal_involution_width_of_height_char_two h2 hh

/-- **Theorem 4c (Unbounded Involution Width over Arbitrary Division Rings)**:
For every division ring `D` (finite or infinite, commutative or noncommutative, arbitrary
characteristic) and every `k : ℕ`, `zeta D (ZykovPoset (2^k))` is not a product of `≤ k`
involutions. -/
theorem involution_width_unbounded_divisionRing
    (D : Type*) [DivisionRing D] (k : ℕ) :
    ¬ IsProdInvolutionsLe (zeta D (ZykovPoset (2 ^ k))) k := by
  have hh : 2 ≤ 2 ^ k + 1 := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hclog : Nat.clog 2 (2 ^ k + 1) = k + 1 := by
    have hle : Nat.clog 2 (2 ^ k + 1) ≤ k + 1 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hlt : k < Nat.clog 2 (2 ^ k + 1) := by
      by_contra h
      push Not at h
      have hle' : 2 ^ k + 1 ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
      omega
    omega
  by_cases h2 : (2 : D) = 0
  · exact (involution_width_unbounded_char_two h2 k).2
  · intro hle
    have hnot := (extremal_involution_width_of_height_divisionRing_char_ne_two h2 hh).2.2
    rw [hclog] at hnot
    exact hnot (by
      rcases hle with ⟨j, hjk, hj⟩
      exact ⟨j, Nat.le_succ_of_le hjk, hj⟩)

end DivisionRingUnboundedness

/-! ### 5. Intrinsic `↔` Dichotomy for Finite-Dimensional Simple Algebras, Morita Non-Invariance,
and Field-Extension Collapse -/

section SimpleAlgebraDichotomy

/-- **Theorem 5 (Intrinsic Exact `↔` Dichotomy for Finite-Dimensional Simple Algebras)**:
Let `K` be a field and `A` be a finite-dimensional simple `K`-algebra. Then the involution width
of unit-diagonal elements `U ∈ I₁(P, A)` is uniformly bounded across all finite posets `P`
**if and only if** `A` is infinite and not a domain (`Infinite A ∧ ¬ IsDomain A`). -/
theorem simple_finiteDim_involution_width_bounded_iff
    (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]
    [IsSimpleRing A] [Module.Finite K A] :
    (∃ C : ℕ, ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (U : IncidenceAlgebra A P), (∀ x : P, U x x = 1) →
        IsProdInvolutionsLe U C) ↔
      Infinite A ∧ ¬ IsDomain A := by
  haveI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  rcases IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A with
    ⟨n, hn, D, hD, hAlgD, hFinD, ⟨eA⟩⟩
  letI : NeZero n := hn
  letI : DivisionRing D := hD
  letI : Algebra K D := hAlgD
  letI : Module.Finite K D := hFinD
  constructor
  · rintro ⟨C, hC⟩
    constructor
    · by_contra hnotinf
      haveI : Finite A := not_infinite_iff_finite.mp hnotinf
      rcases involution_width_unbounded_finite_ring A C with
        ⟨P, hFP, hPO, hDec, hRel, U, hU, hnot⟩
      exact hnot (hC P U hU)
    · intro hDom
      have hn1 : n = 1 := by
        by_contra hne1
        have hn2 : 2 ≤ n := by have := NeZero.ne n; omega
        let E : Matrix (Fin n) (Fin n) D :=
          Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : D)
        have hE_ne : E ≠ 0 := by
          intro h
          have h01 := congrArg (fun M ↦ M ⟨0, by omega⟩ ⟨1, by omega⟩) h
          simp [E, Matrix.single] at h01
        have hE_sq : E * E = 0 := by
          simp [E, Matrix.single_mul_single_of_ne (by decide : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)]
        have hA_ne : eA.symm E ≠ 0 := fun h ↦ hE_ne (eA.symm.injective (by simpa using h))
        have hA_sq : eA.symm E * eA.symm E = 0 := by rw [← map_mul, hE_sq, map_zero]
        rcases mul_eq_zero.mp hA_sq with h | h <;> exact hA_ne h
      subst hn1
      let eD : A ≃+* D := eA.toRingEquiv.trans
        { toFun := fun M ↦ M 0 0
          invFun := fun d ↦ Matrix.of fun _ _ ↦ d
          left_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
          right_inv := fun d ↦ rfl
          map_mul' := fun M N ↦ by simp [Matrix.mul_apply]
          map_add' := fun M N ↦ rfl }
      have hU := hC (ZykovPoset (2 ^ C)) (zeta A (ZykovPoset (2 ^ C))) (fun x ↦ by simp)
      have hD_le : IsProdInvolutionsLe (zeta D (ZykovPoset (2 ^ C))) C := by
        have h := isProdInvolutionsLe_map eD.toRingHom hU
        rwa [mapRingHom_zeta] at h
      exact involution_width_unbounded_divisionRing D C hD_le
  · rintro ⟨hInfA, hNotDom⟩
    have hInfK : Infinite K := by
      by_contra hFinK
      haveI : Finite K := not_infinite_iff_finite.mp hFinK
      haveI : Finite A := Module.finite_of_finite K
      exact not_finite A
    have hInfCenter : Infinite (Subring.center D) := by
      let f : K → Subring.center D := fun x ↦
        ⟨algebraMap K D x, Subring.mem_center_iff.mpr fun d ↦ (Algebra.commutes x d).symm⟩
      have hf : Function.Injective f := fun x y h ↦
        (algebraMap K D).injective (congrArg Subtype.val h)
      exact Infinite.of_injective f hf
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by have := NeZero.ne n; omega
      subst hn1
      apply hNotDom
      let eD : A ≃+* D := eA.toRingEquiv.trans
        { toFun := fun M ↦ M 0 0
          invFun := fun d ↦ Matrix.of fun _ _ ↦ d
          left_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
          right_inv := fun d ↦ rfl
          map_mul' := fun M N ↦ by simp [Matrix.mul_apply]
          map_add' := fun M N ↦ rfl }
      haveI : NoZeroDivisors A :=
        ⟨fun {a b} hab ↦ by
          have h1 : eD a * eD b = 0 := by rw [← map_mul, hab, map_zero]
          rcases mul_eq_zero.mp h1 with h | h
          · exact Or.inl (eD.injective (by simpa using h))
          · exact Or.inr (eD.injective (by simpa using h))⟩
      exact NoZeroDivisors.to_isDomain A
    refine ⟨6, fun P _ _ _ _ U hU ↦ ?_⟩
    let U' : IncidenceAlgebra (Matrix (Fin n) (Fin n) D) P := mapRingHom eA.toRingHom U
    have hU' : ∀ x : P, U' x x = 1 := fun x ↦ by
      change eA (U x x) = 1
      rw [hU x, map_one]
    have hle' : IsProdInvolutionsLe U' 6 := by
      have h := matrix_involution_width_le_six hInfCenter hn2 U' hU'
      by_cases heven : Even n
      · rw [if_pos heven] at h
        rcases h with ⟨j, hj, hprod⟩
        exact ⟨j, le_trans hj (by decide), hprod⟩
      · rwa [if_neg heven] at h
    have hback := isProdInvolutionsLe_map eA.symm.toRingHom hle'
    have hcomp : mapRingHom eA.symm.toRingHom U' = U := by
      ext x y
      change eA.symm (eA (U x y)) = U x y
      exact eA.symm_apply_apply _
    rwa [hcomp] at hback

/-- **Corollary 5A (Morita Non-Invariance of Involution Width)**:
For every infinite field `K` (of arbitrary characteristic) and every `n ≥ 2`, `I₁(P, K)` has
unbounded involution width over finite posets, whereas over the Morita-equivalent matrix ring
`M_n(K)` every unit-diagonal element `U ∈ I₁(P, M_n(K))` has involution width `≤ 4` (even `n`)
or `≤ 6` (odd `n`). -/
theorem morita_non_invariance_involution_width
    (K : Type*) [Field K] [Infinite K] (n : ℕ) (hn2 : 2 ≤ n) :
    (∀ k : ℕ, ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
        (_ : DecidableRel (· ≤ · : P → P → Prop))
        (U : IncidenceAlgebra K P), (∀ x : P, U x x = 1) ∧ ¬ IsProdInvolutionsLe U k) ∧
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) K) P), (∀ x : P, U x x = 1) →
        IsProdInvolutionsLe U (if Even n then 4 else 6)) := by
  constructor
  · intro k
    exact ⟨ZykovPoset (2 ^ k), inferInstance, inferInstance, inferInstance, inferInstance,
      zeta K (ZykovPoset (2 ^ k)), fun x ↦ by simp, involution_width_unbounded_divisionRing K k⟩
  · intro P _ _ _ _ U hU
    have hInfC : Infinite (Subring.center K) :=
      Infinite.of_injective (fun x : K ↦ (⟨x, Subring.mem_center_iff.mpr fun y ↦ mul_comm y x⟩ :
        Subring.center K)) (fun _ _ h ↦ congrArg Subtype.val h)
    exact matrix_involution_width_le_six hInfC hn2 U hU

/-- **Corollary 5B (Sharp Field-Extension Collapse of Involution Width)**:
For every finite field `K` (arbitrary characteristic, including `char K = 2`), every infinite
field extension `L / K`, every `n ≥ 2`, and every `k : ℕ`, there exists a finite poset `P` and
`U ∈ I₁(P, M_n(K))` that cannot be written as a product of `≤ k` involutions over `M_n(K)`,
yet its base change to `M_n(L)` is a product of `≤ 4` (even `n`) or `≤ 6` (odd `n`) involutions. -/
theorem field_extension_involution_width_collapse
    (K : Type*) [Field K] [Finite K]
    (L : Type*) [Field L] [Infinite L] [Algebra K L]
    (n : ℕ) (hn2 : 2 ≤ n) (k : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop))
      (U : IncidenceAlgebra (Matrix (Fin n) (Fin n) K) P),
      (∀ x : P, U x x = 1) ∧
      ¬ IsProdInvolutionsLe U k ∧
      IsProdInvolutionsLe
        (mapRingHom (RingHom.mapMatrix (algebraMap K L)) U)
        (if Even n then 4 else 6) := by
  haveI : NeZero n := ⟨by omega⟩
  rcases involution_width_unbounded_matrix_finite_field K n k with
    ⟨P, hFP, hPO, hDec, hRel, U, hU, hnot⟩
  refine ⟨P, hFP, hPO, hDec, hRel, U, hU, hnot, ?_⟩
  have hInfC : Infinite (Subring.center L) :=
    Infinite.of_injective (fun x : L ↦ (⟨x, Subring.mem_center_iff.mpr fun y ↦ mul_comm y x⟩ :
      Subring.center L)) (fun _ _ h ↦ congrArg Subtype.val h)
  refine matrix_involution_width_le_six hInfC hn2 _ fun x ↦ ?_
  change RingHom.mapMatrix (algebraMap K L) (U x x) = 1
  rw [hU x, map_one]

end SimpleAlgebraDichotomy

end IncidenceAlgebra

/-! ### Top-Level Non-Degenerate Examples -/

/-- **Example 1**: Over `M₂(ℚ)` (characteristic `0`, infinite), every unit-diagonal element on
`Fin 3` (in particular `ζ_{Fin 3}`) is a product of `≤ 4` involutions, while over `M₂(ZMod 2)`
(characteristic `2`, finite) involution width is unbounded (cannot be bounded by `5`). -/
example :
    IncidenceAlgebra.IsProdInvolutionsLe
      (IncidenceAlgebra.zeta (Matrix (Fin 2) (Fin 2) ℚ) (Fin 3)) 4 ∧
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop))
      (U : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) (ZMod 2)) P),
      (∀ x : P, U x x = 1) ∧ ¬ IncidenceAlgebra.IsProdInvolutionsLe U 5) := by
  constructor
  · have h := (IncidenceAlgebra.morita_non_invariance_involution_width ℚ 2 (by decide)).2
      (Fin 3) (IncidenceAlgebra.zeta (Matrix (Fin 2) (Fin 2) ℚ) (Fin 3)) (fun x ↦ by simp)
    simpa using h
  · exact IncidenceAlgebra.involution_width_unbounded_matrix_finite_field (ZMod 2) 2 5

/-- **Example 2**: Sharp characteristic-2 field-extension collapse from `M₂(ZMod 2)` to
`M₂(FractionRing (Polynomial (ZMod 2)))` (infinite field `𝔽₂(t)` of characteristic `2`): there is
a finite poset `P` and `U ∈ I₁(P, M₂(ZMod 2))` not expressible as `≤ 3` involutions over
`ZMod 2`, whose base change to `𝔽₂(t)` collapses to `≤ 4` involutions. -/
example :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (_ : DecidableEq P)
      (_ : DecidableRel (· ≤ · : P → P → Prop))
      (U : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) (ZMod 2)) P),
      (∀ x : P, U x x = 1) ∧
      ¬ IncidenceAlgebra.IsProdInvolutionsLe U 3 ∧
      IncidenceAlgebra.IsProdInvolutionsLe
        (IncidenceAlgebra.mapRingHom
          (RingHom.mapMatrix (algebraMap (ZMod 2) (FractionRing (Polynomial (ZMod 2))))) U)
        4 := by
  haveI : Infinite (FractionRing (Polynomial (ZMod 2))) :=
    Infinite.of_injective (algebraMap (Polynomial (ZMod 2)) (FractionRing (Polynomial (ZMod 2))))
      (IsFractionRing.injective _ _)
  simpa using IncidenceAlgebra.field_extension_involution_width_collapse
    (ZMod 2) (FractionRing (Polynomial (ZMod 2))) 2 (by decide) 3

/-- **Example 3**: Intrinsic `↔` dichotomy instantiated on `M₃(ℚ)`: `M₃(ℚ)` is a finite-dimensional
simple `ℚ`-algebra that is infinite and not a domain, hence `I₁(P, M₃(ℚ))` has uniformly bounded
involution width across all finite posets `P`. -/
example :
    ∃ C : ℕ, ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (U : IncidenceAlgebra (Matrix (Fin 3) (Fin 3) ℚ) P),
      (∀ x : P, U x x = 1) → IncidenceAlgebra.IsProdInvolutionsLe U C := by
  rw [IncidenceAlgebra.simple_finiteDim_involution_width_bounded_iff ℚ (Matrix (Fin 3) (Fin 3) ℚ)]
  refine ⟨?_, ?_⟩
  · exact Infinite.of_injective (fun q : ℚ ↦ Matrix.single (0 : Fin 3) (0 : Fin 3) q)
      fun q₁ q₂ h ↦ by simpa [Matrix.single] using congrArg (fun M ↦ M 0 0) h
  · intro hDom
    let E : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single (0 : Fin 3) (1 : Fin 3) 1
    have hE_ne : E ≠ 0 := fun h ↦ by
      simpa [E, Matrix.single] using congrArg (fun M ↦ M 0 1) h
    have hE_sq : E * E = 0 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [E, Matrix.single]
    rcases mul_eq_zero.mp hE_sq with h | h <;> exact hE_ne h
