import Helper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Card

set_option linter.unusedSectionVars false

/-!
# Coninvolution Width and Noncommutative Hilbert 90 in Poset Incidence Algebras

This file develops the theory of `σ`-coninvolutions (`A * map σ A = 1`) and coninvolution
factorization width in poset incidence algebras `IncidenceAlgebra K α` over fields `K` with
an involutive automorphism `σ` (including finite fields in any characteristic, and `ℂ` with
complex conjugation `starRingEnd ℂ`).

## Main results
1. **Units & Noncommutative Hilbert 90 (`hilbert90_incidenceAlgebra`)** and **Finite-Field
   Exact Enumeration (`card_coninvolutory_finiteField`)**.
2. **Universal 3-Coninvolution Theorem** over `ℂ` (`isProdConinvolutory_three_iff_complex`)
   and over fields with `|U₁(K)| ≥ height(P)`.
3. **Eigenspace Block-Diagonalization**, **Hasse Cycle Obstruction**, and the **Exact
   Trichotomy for Height ≤ 2 Posets**.
4. **Borel Group `B_n(ℂ)_{S¹}` Phase Transition** (`width = 1` for `n ≤ 1`, `2` for `n = 2,3`,
   `3` for `n ≥ 6`) and **5-Point X-Tree Counterexample** in height 3.
5. **Top-level non-degenerate examples** for `B_6(ℂ)`, the 4-crown `K_{2,2}`, and `Fin 3`.
-/

open Finset

namespace IncidenceConinvolution

section Core

variable {K : Type*} {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [DecidableLE α]

/-- Entrywise application of a ring automorphism `σ : K ≃+* K` to an incidence algebra element. -/
def mapRingEquiv [Ring K] (σ : K ≃+* K) :
    IncidenceAlgebra K α ≃+* IncidenceAlgebra K α where
  toFun f := ⟨fun a b => σ (f a b), fun _a _b h => by rw [f.apply_eq_zero_of_not_le h, map_zero]⟩
  invFun f := ⟨fun a b => σ.symm (f a b), fun _a _b h => by rw [f.apply_eq_zero_of_not_le h, map_zero]⟩
  left_inv f := by ext a b _; simp
  right_inv f := by ext a b _; simp
  map_mul' f g := by
    ext a b _
    simp only [IncidenceAlgebra.mul_apply, map_sum, map_mul]
    rfl
  map_add' f g := by ext a b _; simp [IncidenceAlgebra.add_apply]

omit [DecidableEq α] [DecidableLE α] in
@[simp]
lemma mapRingEquiv_apply [Ring K] (σ : K ≃+* K) (f : IncidenceAlgebra K α) (a b : α) :
    mapRingEquiv σ f a b = σ (f a b) := rfl

omit [DecidableEq α] [DecidableLE α] in
lemma mapRingEquiv_involutive [Ring K] (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (f : IncidenceAlgebra K α) :
    mapRingEquiv σ (mapRingEquiv σ f) = f := by
  ext a b _
  simp [hσ]

/-- An element `A : IncidenceAlgebra K α` is `σ`-coninvolutory if `A * mapRingEquiv σ A = 1`. -/
def IsConinvolutory [Ring K] (σ : K ≃+* K) (A : IncidenceAlgebra K α) : Prop :=
  A * mapRingEquiv σ A = 1

/-- `f` is a product of `k` `σ`-coninvolutory elements in `IncidenceAlgebra K α`. -/
def IsProdConinvolutory [Ring K] (σ : K ≃+* K) (f : IncidenceAlgebra K α) (k : ℕ) : Prop :=
  ∃ l : List (IncidenceAlgebra K α), l.length = k ∧ (∀ A ∈ l, IsConinvolutory σ A) ∧ l.prod = f

lemma isProdConinvolutory_one_iff [Ring K] (σ : K ≃+* K) (f : IncidenceAlgebra K α) :
    IsProdConinvolutory σ f 1 ↔ IsConinvolutory σ f := by
  constructor
  · rintro ⟨l, hlen, hmem, hprod⟩
    rcases l with _ | ⟨A, _ | _⟩ <;> simp_all
  · intro hf
    exact ⟨[f], rfl, fun A hA => by simp_all, by simp⟩

lemma isProdConinvolutory_two_iff [Ring K] (σ : K ≃+* K) (f : IncidenceAlgebra K α) :
    IsProdConinvolutory σ f 2 ↔
      ∃ A B : IncidenceAlgebra K α, IsConinvolutory σ A ∧ IsConinvolutory σ B ∧ f = A * B := by
  constructor
  · rintro ⟨l, hlen, hmem, hprod⟩
    rcases l with _ | ⟨A, _ | ⟨B, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.prod_cons, List.prod_nil, mul_one] at hmem hprod
      exact ⟨A, B, hmem.1, hmem.2, hprod.symm⟩
    · simp at hlen
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact ⟨[A, B], rfl, fun X hX => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl <;> assumption, by simp⟩

lemma isProdConinvolutory_mono [Ring K] (σ : K ≃+* K) {f : IncidenceAlgebra K α} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hf : IsProdConinvolutory σ f k₁) :
    IsProdConinvolutory σ f k₂ := by
  rcases hf with ⟨l, hlen, hmem, hprod⟩
  refine ⟨l ++ List.replicate (k₂ - k₁) 1, by simp [hlen, hk], ?_, ?_⟩
  · intro A hA
    simp only [List.mem_append, List.mem_replicate] at hA
    rcases hA with hA | ⟨_, rfl⟩
    · exact hmem A hA
    · simp [IsConinvolutory]
  · simp [hprod]

lemma isConinvolutory_diagonal [Ring K] (σ : K ≃+* K) (d : α → K)
    (hd : ∀ x, d x * σ (d x) = 1) :
    IsConinvolutory σ (⟨fun a b => if a = b then d a else 0,
      fun _ _ h => ite_eq_right_iff.2 fun hab => (h hab.le).elim⟩ : IncidenceAlgebra K α) := by
  rw [IsConinvolutory]
  ext a b hab
  simp only [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, mapRingEquiv_apply]
  by_cases heq : a = b
  · subst heq
    rw [Finset.Icc_self, Finset.sum_singleton]
    simp [hd a]
  · rw [ite_eq_right_iff.2 fun h => (heq h).elim]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hax : a = x
    · subst hax
      simp [heq]
    · simp [hax]

/-- Conjugation by any unit `Q` preserves 2-coninvolutivity when `σ` is involutive. -/
lemma isProdConinvolutory_two_conj [Ring K] (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (Q : (IncidenceAlgebra K α)ˣ) {f : IncidenceAlgebra K α}
    (hf : IsProdConinvolutory σ f 2) :
    IsProdConinvolutory σ (Q.1 * f * Q⁻¹.1) 2 := by
  rw [isProdConinvolutory_two_iff] at hf ⊢
  rcases hf with ⟨A, B, hA, hB, rfl⟩
  let sQ : (IncidenceAlgebra K α)ˣ := Units.map (mapRingEquiv σ).toMonoidHom Q
  have hsQ : mapRingEquiv σ Q.1 = sQ.1 := rfl
  have hssQ : mapRingEquiv σ sQ.1 = Q.1 := mapRingEquiv_involutive σ hσ Q.1
  have hsQinv : mapRingEquiv σ sQ⁻¹.1 = Q⁻¹.1 := by
    calc mapRingEquiv σ sQ⁻¹.1
        = mapRingEquiv σ sQ⁻¹.1 * (Q.1 * Q⁻¹.1) := by rw [Q.mul_inv, mul_one]
    _ = (mapRingEquiv σ sQ⁻¹.1 * mapRingEquiv σ sQ.1) * Q⁻¹.1 := by rw [hssQ, mul_assoc]
    _ = mapRingEquiv σ (sQ⁻¹.1 * sQ.1) * Q⁻¹.1 := by rw [map_mul]
    _ = Q⁻¹.1 := by rw [sQ.inv_mul, map_one, one_mul]
  have hQinv_sQ : mapRingEquiv σ Q⁻¹.1 = sQ⁻¹.1 := by
    calc mapRingEquiv σ Q⁻¹.1
        = mapRingEquiv σ Q⁻¹.1 * (sQ.1 * sQ⁻¹.1) := by rw [sQ.mul_inv, mul_one]
    _ = (mapRingEquiv σ Q⁻¹.1 * mapRingEquiv σ Q.1) * sQ⁻¹.1 := by rw [hsQ, mul_assoc]
    _ = mapRingEquiv σ (Q⁻¹.1 * Q.1) * sQ⁻¹.1 := by rw [map_mul]
    _ = sQ⁻¹.1 := by rw [Q.inv_mul, map_one, one_mul]
  refine ⟨Q.1 * A * sQ⁻¹.1, sQ.1 * B * Q⁻¹.1, ?_, ?_, ?_⟩
  · rw [IsConinvolutory]
    calc
      (Q.1 * A * sQ⁻¹.1) * mapRingEquiv σ (Q.1 * A * sQ⁻¹.1)
          = Q.1 * A * sQ⁻¹.1 * (mapRingEquiv σ Q.1 * mapRingEquiv σ A * mapRingEquiv σ sQ⁻¹.1) := by
              simp only [map_mul]
      _ = Q.1 * A * (sQ⁻¹.1 * sQ.1) * mapRingEquiv σ A * Q⁻¹.1 := by
              rw [hsQ, hsQinv]; simp only [mul_assoc]
      _ = Q.1 * (A * mapRingEquiv σ A) * Q⁻¹.1 := by
              rw [sQ.inv_mul, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hA, mul_one, Q.mul_inv]
  · rw [IsConinvolutory]
    calc
      (sQ.1 * B * Q⁻¹.1) * mapRingEquiv σ (sQ.1 * B * Q⁻¹.1)
          = sQ.1 * B * Q⁻¹.1 * (mapRingEquiv σ sQ.1 * mapRingEquiv σ B * mapRingEquiv σ Q⁻¹.1) := by
              simp only [map_mul]
      _ = sQ.1 * B * (Q⁻¹.1 * Q.1) * mapRingEquiv σ B * sQ⁻¹.1 := by
              rw [hssQ, hQinv_sQ]; simp only [mul_assoc]
      _ = sQ.1 * (B * mapRingEquiv σ B) * sQ⁻¹.1 := by
              rw [Q.inv_mul, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hB, mul_one, sQ.mul_inv]
  · calc
      Q.1 * (A * B) * Q⁻¹.1
          = Q.1 * A * (sQ⁻¹.1 * sQ.1) * B * Q⁻¹.1 := by rw [sQ.inv_mul, mul_one]; simp only [mul_assoc]
      _ = (Q.1 * A * sQ⁻¹.1) * (sQ.1 * B * Q⁻¹.1) := by simp only [mul_assoc]

lemma mul_apply_eq_diag_add_Ioo [Ring K] (f g : IncidenceAlgebra K α) {a b : α} (hab : a < b) :
    (f * g) a b = f a a * g a b + (∑ x ∈ Finset.Ioo a b, f a x * g x b) + f a b * g b b := by
  rw [IncidenceAlgebra.mul_apply]
  have hIcc : Finset.Icc a b = insert a (insert b (Finset.Ioo a b)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro ⟨hax, hxb⟩
      rcases eq_or_lt_of_le hax with rfl | hax'
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hxb with rfl | hxb'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hax', hxb'⟩)
    · rintro (rfl | rfl | ⟨hax', hxb'⟩)
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
      · exact ⟨hax'.le, hxb'.le⟩
  rw [hIcc, Finset.sum_insert, Finset.sum_insert]
  · rw [add_comm (f a b * g b b), add_assoc]
  · simp [Finset.mem_Ioo]
  · simp [hab.ne, Finset.mem_Ioo]

omit [DecidableEq α] [DecidableLE α] in
lemma Icc_card_lt_of_mem_Ioc {a b x : α} (hx : x ∈ Finset.Ioc a b) :
    #(Finset.Icc x b) < #(Finset.Icc a b) := by
  rw [Finset.mem_Ioc] at hx
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro z hz
    rw [Finset.mem_Icc] at hz ⊢
    exact ⟨hx.1.le.trans hz.1, hz.2⟩
  · refine ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hx.1.le.trans hx.2⟩, ?_⟩
    rw [Finset.mem_Icc]
    exact fun h => hx.1.not_ge h.1

/-- Recursive right-inverse entry function for `IncidenceAlgebra K α`. -/
def rightInvFun [Field K] (f : IncidenceAlgebra K α) (a b : α) : K :=
  if a = b then (f a a)⁻¹
  else if a ≤ b then
    -(f a a)⁻¹ * ∑ x ∈ (Finset.Ioc a b).attach, f a x.1 * rightInvFun f x.1 b
  else 0
termination_by #(Finset.Icc a b)
decreasing_by exact Icc_card_lt_of_mem_Ioc x.2

lemma rightInvFun_of_not_le [Field K] (f : IncidenceAlgebra K α) {a b : α} (hab : ¬a ≤ b) :
    rightInvFun f a b = 0 := by
  rw [rightInvFun]
  have hne : a ≠ b := fun h => hab (h ▸ le_rfl)
  simp [hne, hab]

def rightInv [Field K] (f : IncidenceAlgebra K α) : IncidenceAlgebra K α :=
  ⟨rightInvFun f, fun _ _ h => rightInvFun_of_not_le f h⟩

lemma mul_rightInv [Field K] (f : IncidenceAlgebra K α) (hf : ∀ x, f x x ≠ 0) :
    f * rightInv f = 1 := by
  ext a b hab
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  by_cases heq : a = b
  · subst heq
    rw [Finset.Icc_self, Finset.sum_singleton, ite_eq_left_iff.2 (fun h => (h rfl).elim)]
    change f a a * rightInvFun f a a = 1
    rw [rightInvFun, ite_eq_left_iff.2 (fun h => (h rfl).elim)]
    exact mul_inv_cancel₀ (hf a)
  · rw [ite_eq_right_iff.2 fun h => (heq h).elim]
    have hIcc : Finset.Icc a b = insert a (Finset.Ioc a b) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      constructor
      · rintro ⟨hax, hxb⟩
        rcases eq_or_lt_of_le hax with rfl | hax'
        · exact Or.inl rfl
        · exact Or.inr ⟨hax', hxb⟩
      · rintro (rfl | ⟨hax', hxb⟩)
        · exact ⟨le_rfl, hab⟩
        · exact ⟨hax'.le, hxb⟩
    rw [hIcc, Finset.sum_insert (fun h => (Finset.mem_Ioc.mp h).1.ne rfl)]
    change f a a * rightInvFun f a b + ∑ x ∈ Finset.Ioc a b, f a x * rightInvFun f x b = 0
    have hval : rightInvFun f a b =
        -(f a a)⁻¹ * ∑ x ∈ Finset.Ioc a b, f a x * rightInvFun f x b := by
      conv_lhs => rw [rightInvFun]
      rw [ite_eq_right_iff.2 fun h => (heq h).elim, ite_eq_left_iff.2 fun h => (h hab).elim]
      congr 1
      exact Finset.sum_attach (Finset.Ioc a b) (fun x => f a x * rightInvFun f x b)
    rw [hval]
    have hmul : f a a * (-(f a a)⁻¹ * ∑ x ∈ Finset.Ioc a b, f a x * rightInvFun f x b) =
        -(∑ x ∈ Finset.Ioc a b, f a x * rightInvFun f x b) := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ (hf a), neg_one_mul]
    rw [hmul, neg_add_cancel]

lemma isUnit_of_diag_ne_zero [Field K] (f : IncidenceAlgebra K α) (hf : ∀ x, f x x ≠ 0) :
    IsUnit f := by
  let g := rightInv f
  have hfg : f * g = 1 := mul_rightInv f hf
  have hg : ∀ x, g x x ≠ 0 := by
    intro x
    change rightInvFun f x x ≠ 0
    rw [rightInvFun, ite_eq_left_iff.2 (fun h => (h rfl).elim)]
    exact inv_ne_zero (hf x)
  let h := rightInv g
  have hgh : g * h = 1 := mul_rightInv g hg
  have hfh : f = h := by
    calc f = f * (g * h) := by rw [hgh, mul_one]
    _ = (f * g) * h := by rw [mul_assoc]
    _ = h := by rw [hfg, one_mul]
  exact ⟨⟨f, g, hfg, by rw [← hfh] at hgh; exact hgh⟩, rfl⟩

lemma isUnit_iff_diag_ne_zero [Field K] (f : IncidenceAlgebra K α) :
    IsUnit f ↔ ∀ x, f x x ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ x
    have h : (u.1 * u⁻¹.1) x x = 1 := by simp [u.mul_inv]
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton] at h
    exact left_ne_zero_of_mul_eq_one h
  · exact isUnit_of_diag_ne_zero f

end Core

section Hilbert90

variable {K : Type*} {α : Type*} [Field K] [PartialOrder α] [LocallyFiniteOrder α]
  [DecidableEq α] [DecidableLE α] [DecidableLT α]

lemma exists_ne_map_of_ne_id (σ : K ≃+* K) (hσ_ne : (σ : K →+* K) ≠ RingHom.id K) :
    ∃ c : K, σ c ≠ c := by
  by_contra h
  push Not at h
  apply hσ_ne
  ext x
  exact h x

/-- Field-level Hilbert 90 for any involutive automorphism `σ ≠ id`, valid in all characteristics
including `char = 2`. -/
lemma hilbert90_field (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ_ne : (σ : K →+* K) ≠ RingHom.id K) {a : K} (ha : a * σ a = 1) :
    ∃ s : K, s ≠ 0 ∧ a = s * (σ s)⁻¹ := by
  by_cases ha1 : a = 1
  · subst ha1
    exact ⟨1, one_ne_zero, by simp⟩
  · by_cases ham1 : a = -1
    · subst ham1
      obtain ⟨c, hc⟩ := exists_ne_map_of_ne_id σ hσ_ne
      refine ⟨c - σ c, sub_ne_zero.mpr hc.symm, ?_⟩
      have hσd : σ (c - σ c) = -(c - σ c) := by
        rw [map_sub, hσ c]
        ring
      rw [hσd, inv_neg, mul_neg, mul_inv_cancel₀ (sub_ne_zero.mpr hc.symm)]
    · refine ⟨1 + a, ?_, ?_⟩
      · intro h0
        apply ham1
        exact eq_neg_of_add_eq_zero_right h0
      · have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one ha
        have hσa : σ a = a⁻¹ := eq_inv_of_mul_eq_one_right ha
        have hσs : σ (1 + a) = a⁻¹ * (1 + a) := by
          rw [map_add, map_one, hσa]
          field_simp [ha0]
          rw [add_comm a 1]
        have hs0 : 1 + a ≠ 0 := fun h0 => ham1 (eq_neg_of_add_eq_zero_right h0)
        rw [hσs, mul_inv, inv_inv]
        field_simp [ha0, hs0]

/-- Solving `w - σ w = r` whenever `r + σ r = 0`, valid in all characteristics including `char = 2`. -/
lemma solve_sub_map_eq (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ_ne : (σ : K →+* K) ≠ RingHom.id K) {r : K} (hr : r + σ r = 0) :
    ∃ w : K, w - σ w = r := by
  obtain ⟨c, hc⟩ := exists_ne_map_of_ne_id σ hσ_ne
  let d := c - σ c
  have hd : d ≠ 0 := sub_ne_zero.mpr hc.symm
  have hσd : σ d = -d := by simp [d, hσ c]
  have hσr : σ r = -r := eq_neg_of_add_eq_zero_right hr
  refine ⟨r * c * d⁻¹, ?_⟩
  have hσw : σ (r * c * d⁻¹) = r * σ c * d⁻¹ := by
    rw [map_mul, map_mul, map_inv₀, hσr, hσd, inv_neg]
    ring
  rw [hσw]
  calc
    r * c * d⁻¹ - r * σ c * d⁻¹ = r * (c - σ c) * d⁻¹ := by ring
    _ = r * (d * d⁻¹) := by simp [d, mul_assoc]
    _ = r := by rw [mul_inv_cancel₀ hd, mul_one]

/-- Noncommutative Hilbert 90 for `IncidenceAlgebra K α` over any finite poset `α` and any field
`K` with involutive automorphism `σ ≠ id` (including `char = 2`). -/
theorem hilbert90_incidenceAlgebra [Fintype α] (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ_ne : (σ : K →+* K) ≠ RingHom.id K) (A : IncidenceAlgebra K α) :
    IsConinvolutory σ A ↔ ∃ S : (IncidenceAlgebra K α)ˣ, A = S.1 * mapRingEquiv σ S⁻¹.1 := by
  constructor
  · intro hA
    have hdiag : ∀ x, A x x * σ (A x x) = 1 := by
      intro x
      have hx := congrArg (fun f : IncidenceAlgebra K α => f x x) hA
      simpa [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, mapRingEquiv_apply] using hx
    have hind : ∀ n : ℕ, ∃ S : IncidenceAlgebra K α,
        (∀ x, S x x ≠ 0 ∧ A x x = S x x * (σ (S x x))⁻¹) ∧
        ∀ a b : α, a ≤ b → #(Finset.Icc a b) ≤ n → (A * mapRingEquiv σ S) a b = S a b := by
      intro n
      induction n with
      | zero =>
        refine ⟨⟨fun a b => if a = b then Classical.choose (hilbert90_field σ hσ hσ_ne (hdiag a)) else 0,
          fun _ _ h => ite_eq_right_iff.2 fun hab => (h hab.le).elim⟩, ?_, ?_⟩
        · intro x
          have hspec := Classical.choose_spec (hilbert90_field σ hσ hσ_ne (hdiag x))
          have hSxx : (⟨fun a b => if a = b then Classical.choose (hilbert90_field σ hσ hσ_ne (hdiag a)) else 0,
            fun _ _ h => ite_eq_right_iff.2 fun hab => (h hab.le).elim⟩ : IncidenceAlgebra K α) x x =
              Classical.choose (hilbert90_field σ hσ hσ_ne (hdiag x)) := if_pos rfl
          rw [hSxx]
          exact hspec
        · intro a b hab hcard
          have hne : #(Finset.Icc a b) ≠ 0 :=
            Finset.card_ne_zero_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
          omega
      | succ n ih =>
        rcases ih with ⟨S, hSdiag, hSle⟩
        let E : IncidenceAlgebra K α := A * mapRingEquiv σ S - S
        have hE_zero : ∀ u v : α, u ≤ v → #(Finset.Icc u v) ≤ n → E u v = 0 := by
          intro u v huv hcard
          simp only [E, IncidenceAlgebra.sub_apply]
          rw [hSle u v huv hcard, sub_self]
        have hAE : A * mapRingEquiv σ E = -E := by
          calc
            A * mapRingEquiv σ (A * mapRingEquiv σ S - S)
                = A * (mapRingEquiv σ A * mapRingEquiv σ (mapRingEquiv σ S) - mapRingEquiv σ S) := by
                    simp [map_sub, map_mul]
            _ = (A * mapRingEquiv σ A) * S - A * mapRingEquiv σ S := by
                    rw [mapRingEquiv_involutive σ hσ, mul_sub, mul_assoc]
            _ = S - A * mapRingEquiv σ S := by rw [hA, one_mul]
            _ = -E := by rw [neg_sub]
        have hcompat : ∀ a b : α, a < b → #(Finset.Icc a b) = n + 1 →
            E a b + A a a * σ (E a b) = 0 := by
          intro a b hab hcard
          have h1 := congrArg (fun f : IncidenceAlgebra K α => f a b) hAE
          rw [IncidenceAlgebra.neg_apply, mul_apply_eq_diag_add_Ioo _ _ hab] at h1
          have hIoo : ∑ x ∈ Finset.Ioo a b, A a x * mapRingEquiv σ E x b = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.mem_Ioo] at hx
            have hlt : #(Finset.Icc x b) < #(Finset.Icc a b) :=
              Icc_card_lt_of_mem_Ioc (Finset.mem_Ioc.mpr ⟨hx.1, hx.2.le⟩)
            have hxle : #(Finset.Icc x b) ≤ n := by omega
            rw [mapRingEquiv_apply, hE_zero x b hx.2.le hxle, map_zero, mul_zero]
          have hbb : E b b = 0 := by
            apply hE_zero b b le_rfl
            rw [Finset.Icc_self, Finset.card_singleton]
            have h2 : 2 ≤ #(Finset.Icc a b) := by
              have hsub : ({a, b} : Finset α) ⊆ Finset.Icc a b := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> simp [hab.le]
              calc 2 = #({a, b} : Finset α) := (Finset.card_pair hab.ne).symm
              _ ≤ #(Finset.Icc a b) := Finset.card_le_card hsub
            omega
          rw [hIoo, add_zero, mapRingEquiv_apply, mapRingEquiv_apply, hbb, map_zero, mul_zero,
            add_zero] at h1
          rw [add_comm, ← eq_neg_iff_add_eq_zero]
          exact h1
        have hsol : ∀ a b : α, ∃ w : K,
            (a < b ∧ #(Finset.Icc a b) = n + 1 →
              w - σ w = E a b / S a a) := by
          intro a b
          by_cases hcond : a < b ∧ #(Finset.Icc a b) = n + 1
          · have hc := hcompat a b hcond.1 hcond.2
            have haa : A a a = S a a * (σ (S a a))⁻¹ := (hSdiag a).2
            have hS0 : S a a ≠ 0 := (hSdiag a).1
            have hσS0 : σ (S a a) ≠ 0 := fun h => hS0 (σ.injective (h.trans (map_zero σ).symm))
            have hr : E a b / S a a + σ (E a b / S a a) = 0 := by
              rw [map_div₀, div_add_div _ _ hS0 hσS0, div_eq_zero_iff]
              left
              have hmul : E a b * σ (S a a) + S a a * σ (E a b) =
                  σ (S a a) * (E a b + A a a * σ (E a b)) := by
                rw [haa]
                field_simp [hσS0]
              rw [hmul, hc, mul_zero]
            obtain ⟨w, hw⟩ := solve_sub_map_eq σ hσ hσ_ne hr
            exact ⟨w, fun _ => hw⟩
          · exact ⟨0, fun h => (hcond h).elim⟩
        let S' : IncidenceAlgebra K α :=
          ⟨fun a b => if a < b ∧ #(Finset.Icc a b) = n + 1 then
              S a b + S a a * Classical.choose (hsol a b) else S a b,
            fun a b hab => by
              rw [ite_eq_right_iff.2 (fun h => (hab h.1.le).elim)]
              exact S.apply_eq_zero_of_not_le hab⟩
        have hS'diag : ∀ x, S' x x = S x x := fun x => by
          change (if x < x ∧ #(Finset.Icc x x) = n + 1 then _ else S x x) = S x x
          rw [ite_eq_right_iff]
          intro h
          exact (lt_irrefl x h.1).elim
        refine ⟨S', fun x => by rw [hS'diag x]; exact hSdiag x, ?_⟩
        intro a b hab hcard
        rcases eq_or_lt_of_le hab with rfl | hlt
        · rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton, mapRingEquiv_apply,
            hS'diag a, (hSdiag a).2]
          have hσS0 : σ (S a a) ≠ 0 := fun h =>
            (hSdiag a).1 (σ.injective (h.trans (map_zero σ).symm))
          exact inv_mul_cancel_right₀ hσS0 (S a a)
        · by_cases hle : #(Finset.Icc a b) ≤ n
          · have hS'eq : S' a b = S a b := by
              change (if a < b ∧ #(Finset.Icc a b) = n + 1 then _ else S a b) = S a b
              rw [ite_eq_right_iff]
              intro h; omega
            rw [hS'eq, ← hSle a b hab hle]
            rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_Icc] at hx
            have hxle : #(Finset.Icc x b) ≤ n := by
              have hsub : Finset.Icc x b ⊆ Finset.Icc a b := fun z hz =>
                Finset.mem_Icc.mpr ⟨hx.1.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩
              exact (Finset.card_le_card hsub).trans hle
            have hS'xb : S' x b = S x b := by
              change (if x < b ∧ #(Finset.Icc x b) = n + 1 then _ else S x b) = S x b
              rw [ite_eq_right_iff]
              intro h; omega
            rw [mapRingEquiv_apply, mapRingEquiv_apply, hS'xb]
          · have hcard_eq : #(Finset.Icc a b) = n + 1 := by omega
            have hw := Classical.choose_spec (hsol a b) ⟨hlt, hcard_eq⟩
            set w := Classical.choose (hsol a b)
            have hS'ab : S' a b = S a b + S a a * w := by
              change (if a < b ∧ #(Finset.Icc a b) = n + 1 then _ else S a b) = _
              rw [ite_eq_left_iff.2 (fun h => (h ⟨hlt, hcard_eq⟩).elim)]
            rw [hS'ab, mul_apply_eq_diag_add_Ioo _ _ hlt]
            have hIoo : ∑ x ∈ Finset.Ioo a b, A a x * mapRingEquiv σ S' x b =
                ∑ x ∈ Finset.Ioo a b, A a x * mapRingEquiv σ S x b := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [Finset.mem_Ioo] at hx
              have hlt' : #(Finset.Icc x b) < #(Finset.Icc a b) :=
                Icc_card_lt_of_mem_Ioc (Finset.mem_Ioc.mpr ⟨hx.1, hx.2.le⟩)
              have hS'xb : S' x b = S x b := by
                change (if x < b ∧ #(Finset.Icc x b) = n + 1 then _ else S x b) = S x b
                rw [ite_eq_right_iff]
                intro h; omega
              rw [mapRingEquiv_apply, mapRingEquiv_apply, hS'xb]
            rw [hIoo, mapRingEquiv_apply, hS'ab, mapRingEquiv_apply, hS'diag b]
            have hprev : (A * mapRingEquiv σ S) a b =
                A a a * σ (S a b) + (∑ x ∈ Finset.Ioo a b, A a x * σ (S x b)) + A a b * σ (S b b) :=
              mul_apply_eq_diag_add_Ioo _ _ hlt
            have hEab : (A * mapRingEquiv σ S) a b = S a b + E a b := by
              simp [E, IncidenceAlgebra.sub_apply]
            have hσS0 : σ (S a a) ≠ 0 := fun h =>
              (hSdiag a).1 (σ.injective (h.trans (map_zero σ).symm))
            have hAaa : A a a * σ (S a a * w) = S a a * σ w := by
              rw [map_mul, (hSdiag a).2, mul_assoc, inv_mul_cancel_left₀ hσS0]
            have hw' : E a b + S a a * σ w = S a a * w := by
              have h1 := congrArg (fun z => S a a * z) hw
              rw [mul_sub, mul_div_cancel₀ _ (hSdiag a).1] at h1
              linear_combination -h1
            calc
              A a a * σ (S a b + S a a * w) + (∑ x ∈ Finset.Ioo a b, A a x * σ (S x b)) + A a b * σ (S b b)
                  = (A a a * σ (S a b) + (∑ x ∈ Finset.Ioo a b, A a x * σ (S x b)) + A a b * σ (S b b)) +
                      A a a * σ (S a a * w) := by rw [map_add, mul_add]; ring
              _ = (S a b + E a b) + S a a * σ w := by rw [← hprev, hEab, hAaa]
              _ = S a b + (E a b + S a a * σ w) := by ring
              _ = S a b + S a a * w := by rw [hw']
    obtain ⟨S, hSdiag, hSle⟩ := hind (Fintype.card α)
    have hAS : A * mapRingEquiv σ S = S := by
      ext a b hab
      exact hSle a b hab (Finset.card_le_univ _)
    obtain ⟨Su, hSu⟩ := isUnit_of_diag_ne_zero S (fun x => (hSdiag x).1)
    refine ⟨Su, ?_⟩
    have hSu_eq : Su.1 = S := hSu
    have hSinv : mapRingEquiv σ Su.1 * mapRingEquiv σ Su⁻¹.1 = 1 := by
      rw [← map_mul, Su.mul_inv, map_one]
    calc
      A = A * (mapRingEquiv σ Su.1 * mapRingEquiv σ Su⁻¹.1) := by rw [hSinv, mul_one]
      _ = (A * mapRingEquiv σ S) * mapRingEquiv σ Su⁻¹.1 := by rw [← hSu_eq, mul_assoc]
      _ = Su.1 * mapRingEquiv σ Su⁻¹.1 := by rw [hAS, hSu_eq]
  · rintro ⟨S, rfl⟩
    rw [IsConinvolutory]
    have hSinv : mapRingEquiv σ S⁻¹.1 * mapRingEquiv σ S.1 = 1 := by
      rw [← map_mul, S.inv_mul, map_one]
    calc
      (S.1 * mapRingEquiv σ S⁻¹.1) * mapRingEquiv σ (S.1 * mapRingEquiv σ S⁻¹.1)
          = S.1 * mapRingEquiv σ S⁻¹.1 * (mapRingEquiv σ S.1 * mapRingEquiv σ (mapRingEquiv σ S⁻¹.1)) := by
              simp only [map_mul]
      _ = S.1 * (mapRingEquiv σ S⁻¹.1 * mapRingEquiv σ S.1) * S⁻¹.1 := by
              rw [mapRingEquiv_involutive σ hσ]; simp only [mul_assoc]
      _ = S.1 * S⁻¹.1 := by rw [hSinv, mul_one]
      _ = 1 := S.mul_inv

lemma card_eq_sq_card_fixed [Fintype K] (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ_ne : (σ : K →+* K) ≠ RingHom.id K) :
    Nat.card K = (Nat.card {x : K // σ x = x}) ^ 2 := by
  obtain ⟨c, hc⟩ := exists_ne_map_of_ne_id σ hσ_ne
  let d := c - σ c
  have hd : d ≠ 0 := sub_ne_zero.mpr hc.symm
  have hσd : σ d = -d := by simp [d, hσ c]
  let e : K ≃ {x : K // σ x = x} × {x : K // σ x = x} :=
    { toFun := fun x =>
        (⟨x - ((x - σ x) * d⁻¹) * c, by
          have hv : σ ((x - σ x) * d⁻¹) = (x - σ x) * d⁻¹ := by
            rw [map_mul, map_sub, hσ x, map_inv₀, hσd, inv_neg]
            ring
          rw [map_sub, map_mul, hv]
          have hmul : (x - σ x) * d⁻¹ * (c - σ c) = x - σ x := by
            change (x - σ x) * d⁻¹ * d = x - σ x
            rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
          linear_combination hmul⟩,
         ⟨(x - σ x) * d⁻¹, by
          rw [map_mul, map_sub, hσ x, map_inv₀, hσd, inv_neg]
          ring⟩)
      invFun := fun ⟨u, v⟩ => u.1 + v.1 * c
      left_inv := fun x => by simp
      right_inv := fun ⟨u, v⟩ => by
        have hv : (u.1 + v.1 * c - σ (u.1 + v.1 * c)) * d⁻¹ = v.1 := by
          rw [map_add, map_mul, u.2, v.2]
          have hsub : u.1 + v.1 * c - (u.1 + v.1 * σ c) = v.1 * d := by simp [d]; ring
          rw [hsub, mul_assoc, mul_inv_cancel₀ hd, mul_one]
        ext
        · change u.1 + v.1 * c - (u.1 + v.1 * c - σ (u.1 + v.1 * c)) * d⁻¹ * c = u.1
          rw [hv]; ring
        · exact hv }
  rw [Nat.card_congr e, Nat.card_prod, sq]

lemma finite_incidenceAlgebra [Finite α] [Finite K] : Finite (IncidenceAlgebra K α) :=
  Finite.of_injective (fun (f : IncidenceAlgebra K α) => (f : α → α → K))
    (fun _ _ h => IncidenceAlgebra.coe_inj.mp h)

lemma card_units_incidenceAlgebra [Fintype α] [Fintype K] :
    Nat.card (IncidenceAlgebra K α)ˣ =
      (Nat.card K - 1) ^ Fintype.card α *
        (Nat.card K) ^ Fintype.card {p : α × α // p.1 < p.2} := by
  classical
  have : Finite (IncidenceAlgebra K α) := finite_incidenceAlgebra
  let e1 : (IncidenceAlgebra K α)ˣ ≃ {f : IncidenceAlgebra K α // ∀ x, f x x ≠ 0} :=
    { toFun := fun u => ⟨u.1, fun x => (isUnit_iff_diag_ne_zero u.1).mp u.isUnit x⟩
      invFun := fun f => (isUnit_of_diag_ne_zero f.1 f.2).unit
      left_inv := fun u => by ext x y; rfl
      right_inv := fun f => by ext x y; rfl }
  let e2 : {f : IncidenceAlgebra K α // ∀ x, f x x ≠ 0} ≃
      ((x : α) → {r : K // r ≠ 0}) × ((p : {p : α × α // p.1 < p.2}) → K) :=
    { toFun := fun f => (fun x => ⟨f.1 x x, f.2 x⟩, fun p => f.1 p.1.1 p.1.2)
      invFun := fun ⟨d, o⟩ =>
        ⟨⟨fun a b => if h : a = b then (d a).1 else if hlt : a < b then o ⟨(a, b), hlt⟩ else 0,
          fun a b hab => by
            have hne : a ≠ b := fun h => hab (h ▸ le_rfl)
            have hnlt : ¬a < b := fun h => hab h.le
            simp [hne, hnlt]⟩,
         fun x => by simp [(d x).2]⟩
      left_inv := fun f => by
        ext a b hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · simp [hlt.ne, hlt]
      right_inv := fun ⟨d, o⟩ => by
        ext x
        · simp
        · simp [x.2.ne, x.2] }
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_fun, Nat.card_fun]
  have hne0 : Nat.card {r : K // r ≠ 0} = Nat.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have h0 : Fintype.card {x : K // x = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨y, hy⟩ => Subtype.ext hy⟩
    rw [h0]
  rw [hne0]
  simp only [Nat.card_eq_fintype_card]

/-- Exact enumeration of `σ`-coninvolutory elements in `IncidenceAlgebra K α` over a finite field
`K` with involutive automorphism `σ ≠ id` (generalizing arXiv:2008.00575 to arbitrary finite
posets and all characteristics). -/
theorem card_coninvolutory_finiteField [Fintype α] [Fintype K] (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (hσ_ne : (σ : K →+* K) ≠ RingHom.id K) :
    Nat.card {A : IncidenceAlgebra K α // IsConinvolutory σ A} =
      (Nat.card {x : K // σ x = x} + 1) ^ Fintype.card α *
        (Nat.card {x : K // σ x = x}) ^ Fintype.card {p : α × α // p.1 < p.2} := by
  classical
  have : Finite (IncidenceAlgebra K α) := finite_incidenceAlgebra
  let q := Nat.card {x : K // σ x = x}
  have hK : Nat.card K = q ^ 2 := card_eq_sq_card_fixed σ hσ hσ_ne
  have hq2 : 2 ≤ q := by
    have h01 : (⟨0, map_zero σ⟩ : {x : K // σ x = x}) ≠ ⟨1, map_one σ⟩ := by
      intro h
      exact zero_ne_one (congrArg Subtype.val h)
    haveI : Fintype {x : K // σ x = x} := Fintype.ofFinite _
    dsimp only [q]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, h01⟩ |>.nat_succ_le
  let Φ : (IncidenceAlgebra K α)ˣ → {A : IncidenceAlgebra K α // IsConinvolutory σ A} :=
    fun S => ⟨S.1 * mapRingEquiv σ S⁻¹.1,
      (hilbert90_incidenceAlgebra σ hσ hσ_ne _).mpr ⟨S, rfl⟩⟩
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨A, hA⟩
    obtain ⟨S, rfl⟩ := (hilbert90_incidenceAlgebra σ hσ hσ_ne A).mp hA
    exact ⟨S, rfl⟩
  let FixUnits := {T : (IncidenceAlgebra K α)ˣ // mapRingEquiv σ T.1 = T.1}
  have hfiber : ∀ A : {A : IncidenceAlgebra K α // IsConinvolutory σ A},
      Nat.card {S : (IncidenceAlgebra K α)ˣ // Φ S = A} = Nat.card FixUnits := by
    intro A
    obtain ⟨S₀, rfl⟩ := hΦ_surj A
    refine Nat.card_congr
      { toFun := fun ⟨S, hS⟩ => ⟨S₀⁻¹ * S, by
          have hEq : S.1 * mapRingEquiv σ S⁻¹.1 = S₀.1 * mapRingEquiv σ S₀⁻¹.1 :=
            congrArg Subtype.val hS
          have h1 : S₀⁻¹.1 * S.1 * mapRingEquiv σ (S⁻¹.1 * S₀.1) = 1 := by
            calc S₀⁻¹.1 * S.1 * mapRingEquiv σ (S⁻¹.1 * S₀.1)
                = S₀⁻¹.1 * (S.1 * mapRingEquiv σ S⁻¹.1) * mapRingEquiv σ S₀.1 := by
                    simp [map_mul, mul_assoc]
            _ = S₀⁻¹.1 * (S₀.1 * mapRingEquiv σ S₀⁻¹.1) * mapRingEquiv σ S₀.1 := by rw [hEq]
            _ = (S₀⁻¹.1 * S₀.1) * (mapRingEquiv σ S₀⁻¹.1 * mapRingEquiv σ S₀.1) := by
                    simp only [mul_assoc]
            _ = 1 := by rw [S₀.inv_mul, one_mul, ← map_mul, S₀.inv_mul, map_one]
          have hinv : (S₀⁻¹ * S)⁻¹.1 = S⁻¹.1 * S₀.1 := by
            simp [mul_inv_rev]
          have h2 : (S₀⁻¹ * S).1 * mapRingEquiv σ (S₀⁻¹ * S)⁻¹.1 = 1 := by
            simpa [hinv] using h1
          have h3 := congrArg (· * mapRingEquiv σ (S₀⁻¹ * S).1) h2
          simpa [mul_assoc, ← map_mul, Units.inv_mul] using h3.symm⟩
        invFun := fun ⟨T, hT⟩ => ⟨S₀ * T, by
          ext a b hab
          have hTinv : mapRingEquiv σ T⁻¹.1 = T⁻¹.1 := by
            have h1 : mapRingEquiv σ T.1 * mapRingEquiv σ T⁻¹.1 = 1 := by
              rw [← map_mul, T.mul_inv, map_one]
            rw [hT] at h1
            calc mapRingEquiv σ T⁻¹.1
                = (T⁻¹.1 * T.1) * mapRingEquiv σ T⁻¹.1 := by rw [T.inv_mul, one_mul]
            _ = T⁻¹.1 * (T.1 * mapRingEquiv σ T⁻¹.1) := by rw [mul_assoc]
            _ = T⁻¹.1 := by rw [h1, mul_one]
          have hEq : (S₀ * T).1 * mapRingEquiv σ (S₀ * T)⁻¹.1 = S₀.1 * mapRingEquiv σ S₀⁻¹.1 := by
            simp only [Units.val_mul, mul_inv_rev, map_mul, hTinv]
            calc S₀.1 * T.1 * (T⁻¹.1 * mapRingEquiv σ S₀⁻¹.1)
                = S₀.1 * (T.1 * T⁻¹.1) * mapRingEquiv σ S₀⁻¹.1 := by simp only [mul_assoc]
            _ = S₀.1 * mapRingEquiv σ S₀⁻¹.1 := by rw [T.mul_inv, mul_one]
          exact congrArg (fun f : IncidenceAlgebra K α => f a b) hEq⟩
        left_inv := fun ⟨S, _⟩ => by ext x y; simp
        right_inv := fun ⟨T, _⟩ => by ext x y; simp }
  have hFixCard : Nat.card FixUnits =
      (q - 1) ^ Fintype.card α * q ^ Fintype.card {p : α × α // p.1 < p.2} := by
    let zeroFix : {x : K // σ x = x} := ⟨0, map_zero σ⟩
    let e : FixUnits ≃
        ((x : α) → {r : {x : K // σ x = x} // r ≠ zeroFix}) ×
          ((p : {p : α × α // p.1 < p.2}) → {x : K // σ x = x}) :=
      { toFun := fun ⟨T, hT⟩ =>
          (fun x => ⟨⟨T.1 x x, congrArg (fun f : IncidenceAlgebra K α => f x x) hT⟩,
            fun h => (isUnit_iff_diag_ne_zero T.1).mp T.isUnit x (congrArg Subtype.val h)⟩,
           fun p => ⟨T.1 p.1.1 p.1.2, congrArg (fun f : IncidenceAlgebra K α => f p.1.1 p.1.2) hT⟩)
        invFun := fun ⟨d, o⟩ =>
          let f : IncidenceAlgebra K α :=
            ⟨fun a b => if h : a = b then (d a).1.1 else if hlt : a < b then (o ⟨(a, b), hlt⟩).1 else 0,
              fun a b hab => by
                have hne : a ≠ b := fun h => hab (h ▸ le_rfl)
                have hnlt : ¬a < b := fun h => hab h.le
                simp [hne, hnlt]⟩
          have hf_unit : IsUnit f := isUnit_of_diag_ne_zero f (fun x => by
            change (if h : x = x then (d x).1.1 else _) ≠ 0
            rw [dif_pos rfl]
            exact fun h => (d x).2 (Subtype.ext h))
          ⟨hf_unit.unit, by
            ext a b hab
            rcases eq_or_lt_of_le hab with rfl | hlt
            · simp [f, (d a).1.2]
            · simp [f, hlt.ne, hlt, (o ⟨(a, b), hlt⟩).2]⟩
        left_inv := fun ⟨T, _⟩ => by
          ext a b
          change (if h : a = b then T.1 a a else if hlt : a < b then T.1 a b else 0) = T.1 a b
          split_ifs with h hlt
          · subst h; rfl
          · rfl
          · exact (T.1.apply_eq_zero_of_not_le (fun hab => by
              rcases eq_or_lt_of_le hab with rfl | hlt' <;> contradiction)).symm
        right_inv := fun ⟨d, o⟩ => by
          ext x
          · simp
          · simp [x.2.ne, x.2] }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fun]
    have hne0 : Nat.card {r : {x : K // σ x = x} // r ≠ zeroFix} = q - 1 := by
      letI : Fintype {x : K // σ x = x} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have h0 : Fintype.card {r : {x : K // σ x = x} // r = zeroFix} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨zeroFix, rfl⟩, fun ⟨r, hr⟩ => Subtype.ext hr⟩
      rw [h0, ← Nat.card_eq_fintype_card]
    have hp : Nat.card {p : α × α // p.1 < p.2} = Fintype.card {p : α × α // p.1 < p.2} :=
      Nat.card_eq_fintype_card
    have ha : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
    rw [hne0, hp, ha]
  letI : Finite (IncidenceAlgebra K α)ˣ := Finite.of_injective Units.val Units.val_injective
  letI : Fintype {A : IncidenceAlgebra K α // IsConinvolutory σ A} := Fintype.ofFinite _
  letI : Fintype (IncidenceAlgebra K α)ˣ := Fintype.ofFinite _
  letI : ∀ A, Fintype {S : (IncidenceAlgebra K α)ˣ // Φ S = A} := fun _ => Fintype.ofFinite _
  have htotal : Nat.card (IncidenceAlgebra K α)ˣ =
      Nat.card {A : IncidenceAlgebra K α // IsConinvolutory σ A} * Nat.card FixUnits := by
    simp_rw [Nat.card_eq_fintype_card]
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv Φ).symm, Fintype.card_sigma]
    have hfib' : ∀ A, Fintype.card {S : (IncidenceAlgebra K α)ˣ // Φ S = A} = Fintype.card FixUnits := by
      intro A
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hfiber A]
    simp_rw [hfib', Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [card_units_incidenceAlgebra, hK, hFixCard] at htotal
  have hq1 : 0 < q - 1 := by omega
  have hq0 : 0 < q := by omega
  have hpos : 0 < (q - 1) ^ Fintype.card α * q ^ Fintype.card {p : α × α // p.1 < p.2} := by
    positivity
  have hmul_eq : (q ^ 2 - 1) ^ Fintype.card α * (q ^ 2) ^ Fintype.card {p : α × α // p.1 < p.2} =
      ((q + 1) ^ Fintype.card α * q ^ Fintype.card {p : α × α // p.1 < p.2}) *
        ((q - 1) ^ Fintype.card α * q ^ Fintype.card {p : α × α // p.1 < p.2}) := by
    have hq1_le : 1 ≤ q := by omega
    have hq2_sub : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      zify [hq1_le, show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [hq2_sub, mul_pow, sq q, mul_pow]
    ring
  exact Nat.eq_of_mul_eq_mul_right hpos (htotal.symm.trans hmul_eq)

end Hilbert90

section UniversalThree

variable {K : Type*} {α : Type*} [Field K] [PartialOrder α] [LocallyFiniteOrder α]
  [DecidableEq α] [DecidableLE α] [DecidableLT α]

/-- Diagonal element in `IncidenceAlgebra K α`. -/
def diagElem (d : α → K) : IncidenceAlgebra K α :=
  ⟨fun a b => if a = b then d a else 0,
   fun _ _ h => ite_eq_right_iff.2 fun hab => (h hab.le).elim⟩

@[simp]
lemma diagElem_apply (d : α → K) (a b : α) :
    diagElem d a b = if a = b then d a else 0 := rfl

/-- If `f` has `σ`-unitary diagonal and `f x x ≠ f y y` for all `x < y`, then `f` is
internally unit-upper-triangularly diagonalizable in `IncidenceAlgebra K α`, and hence is a
product of 2 `σ`-coninvolutions. -/
theorem isProdConinvolutory_two_of_strict_diag [Fintype α] (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (f : IncidenceAlgebra K α) (hdiag : ∀ x, f x x * σ (f x x) = 1)
    (hstrict : ∀ x y : α, x < y → f x x ≠ f y y) :
    IsProdConinvolutory σ f 2 := by
  let D : IncidenceAlgebra K α := diagElem (fun x => f x x)
  have hind : ∀ n : ℕ, ∃ Q : IncidenceAlgebra K α, (∀ x, Q x x = 1) ∧
      ∀ a b : α, a ≤ b → #(Finset.Icc a b) ≤ n → (f * Q) a b = (Q * D) a b := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, fun x => by simp, fun a b hab hcard => ?_⟩
      have hne : #(Finset.Icc a b) ≠ 0 :=
        Finset.card_ne_zero_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
      omega
    | succ n ih =>
      rcases ih with ⟨Q, hQdiag, hQle⟩
      let Q' : IncidenceAlgebra K α :=
        ⟨fun a b => if a < b ∧ #(Finset.Icc a b) = n + 1 then
            Q a b + (f b b - f a a)⁻¹ * ((f * Q - Q * D) a b) else Q a b,
          fun a b hab => by
            rw [ite_eq_right_iff.2 (fun h => (hab h.1.le).elim)]
            exact Q.apply_eq_zero_of_not_le hab⟩
      have hQ'diag : ∀ x, Q' x x = 1 := fun x => by
        change (if x < x ∧ #(Finset.Icc x x) = n + 1 then _ else Q x x) = 1
        rw [ite_eq_right_iff.2 (fun h => (lt_irrefl x h.1).elim)]
        exact hQdiag x
      refine ⟨Q', hQ'diag, ?_⟩
      intro a b hab hcard
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, Finset.Icc_self,
          Finset.sum_singleton, Finset.sum_singleton, hQ'diag a]
        simp [D]
      · by_cases hle : #(Finset.Icc a b) ≤ n
        · have hQ'xb : ∀ x ∈ Finset.Icc a b, Q' x b = Q x b := fun x hx => by
            rw [Finset.mem_Icc] at hx
            have hxle : #(Finset.Icc x b) ≤ n := by
              have hsub : Finset.Icc x b ⊆ Finset.Icc a b := fun z hz =>
                Finset.mem_Icc.mpr ⟨hx.1.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩
              exact (Finset.card_le_card hsub).trans hle
            change (if x < b ∧ #(Finset.Icc x b) = n + 1 then _ else Q x b) = Q x b
            rw [ite_eq_right_iff]; intro h; omega
          have hQ'ax : ∀ x ∈ Finset.Icc a b, Q' a x = Q a x := fun x hx => by
            rw [Finset.mem_Icc] at hx
            have hxle : #(Finset.Icc a x) ≤ n := by
              have hsub : Finset.Icc a x ⊆ Finset.Icc a b := fun z hz =>
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2.trans hx.2⟩
              exact (Finset.card_le_card hsub).trans hle
            change (if a < x ∧ #(Finset.Icc a x) = n + 1 then _ else Q a x) = Q a x
            rw [ite_eq_right_iff]; intro h; omega
          rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply]
          calc ∑ x ∈ Finset.Icc a b, f a x * Q' x b
              = ∑ x ∈ Finset.Icc a b, f a x * Q x b :=
                  Finset.sum_congr rfl fun x hx => by rw [hQ'xb x hx]
          _ = (f * Q) a b := rfl
          _ = (Q * D) a b := hQle a b hab hle
          _ = ∑ x ∈ Finset.Icc a b, Q a x * D x b := rfl
          _ = ∑ x ∈ Finset.Icc a b, Q' a x * D x b :=
                  Finset.sum_congr rfl fun x hx => by rw [hQ'ax x hx]
        · have hcard_eq : #(Finset.Icc a b) = n + 1 := by omega
          set Δ := (f * Q - Q * D) a b
          have hQ'ab : Q' a b = Q a b + (f b b - f a a)⁻¹ * Δ := by
            change (if a < b ∧ #(Finset.Icc a b) = n + 1 then _ else Q a b) = _
            rw [ite_eq_left_iff.2 (fun h => (h ⟨hlt, hcard_eq⟩).elim)]
          have hIoo_f : ∑ x ∈ Finset.Ioo a b, f a x * Q' x b =
              ∑ x ∈ Finset.Ioo a b, f a x * Q x b := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_Ioo] at hx
            have hlt' : #(Finset.Icc x b) < #(Finset.Icc a b) :=
              Icc_card_lt_of_mem_Ioc (Finset.mem_Ioc.mpr ⟨hx.1, hx.2.le⟩)
            have hQ'xb : Q' x b = Q x b := by
              change (if x < b ∧ #(Finset.Icc x b) = n + 1 then _ else Q x b) = Q x b
              rw [ite_eq_right_iff]; intro h; omega
            rw [hQ'xb]
          have hIoo_D : ∑ x ∈ Finset.Ioo a b, Q' a x * D x b =
              ∑ x ∈ Finset.Ioo a b, Q a x * D x b := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_Ioo] at hx
            simp [D, hx.2.ne]
          rw [mul_apply_eq_diag_add_Ioo _ _ hlt, mul_apply_eq_diag_add_Ioo _ _ hlt]
          rw [hIoo_f, hIoo_D, hQ'diag a, hQ'diag b, hQ'ab]
          have hQaa : Q a a = 1 := hQdiag a
          have hQbb : Q b b = 1 := hQdiag b
          have hΔ : (f * Q) a b - (Q * D) a b = Δ := rfl
          rw [mul_apply_eq_diag_add_Ioo _ _ hlt, mul_apply_eq_diag_add_Ioo _ _ hlt, hQaa, hQbb] at hΔ
          have hne : f b b - f a a ≠ 0 := sub_ne_zero.mpr (hstrict a b hlt).symm
          have hDaa : D a a = f a a := if_pos rfl
          have hDbb : D b b = f b b := if_pos rfl
          have hDab : D a b = 0 := if_neg hlt.ne
          simp only [hDaa, hDbb, hDab, mul_zero, zero_mul, add_zero, one_mul, mul_one] at hΔ ⊢
          have hcancel : (f a a - f b b) * ((f b b - f a a)⁻¹ * Δ) = -Δ := by
            have hneg : f a a - f b b = -(f b b - f a a) := by ring
            rw [hneg, neg_mul, mul_inv_cancel_left₀ hne]
          linear_combination hΔ + hcancel
  obtain ⟨Q, hQdiag, hQle⟩ := hind (Fintype.card α)
  have hfQ : f * Q = Q * D := by
    ext a b hab
    exact hQle a b hab (Finset.card_le_univ _)
  obtain ⟨Qu, hQu⟩ := isUnit_of_diag_ne_zero Q (fun x => by rw [hQdiag x]; exact one_ne_zero)
  have hf_eq : f = Qu.1 * D * Qu⁻¹.1 := by
    calc f = f * (Qu.1 * Qu⁻¹.1) := by rw [Qu.mul_inv, mul_one]
    _ = (f * Q) * Qu⁻¹.1 := by rw [hQu, mul_assoc]
    _ = (Q * D) * Qu⁻¹.1 := by rw [hfQ]
    _ = Qu.1 * D * Qu⁻¹.1 := by rw [hQu]
  rw [hf_eq]
  apply isProdConinvolutory_two_conj σ hσ Qu
  exact isProdConinvolutory_mono σ (by decide) ((isProdConinvolutory_one_iff σ D).mpr
    (isConinvolutory_diagonal σ (fun x => f x x) hdiag))

/-- Finite-field / general-field 3-coninvolution theorem: if `α` admits a strict rank
`r : α → Fin h` and `U₁(K)` contains at least `h` elements (witnessed by an injective
`c : Fin h → K` with `c i * σ (c i) = 1`), then every `f` with `σ`-unitary diagonal is a
product of 3 `σ`-coninvolutions. -/
theorem isProdConinvolutory_three_of_rank_unitary [Fintype α] (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) {h : ℕ} (r : α → Fin h) (hr : ∀ x y : α, x < y → r x < r y)
    (c : Fin h → K) (hc_inj : Function.Injective c) (hc_u : ∀ i, c i * σ (c i) = 1)
    (f : IncidenceAlgebra K α) (hdiag : ∀ x, f x x * σ (f x x) = 1) :
    IsProdConinvolutory σ f 3 := by
  let d : α → K := fun x => f x x * (c (r x))⁻¹
  let D : IncidenceAlgebra K α := diagElem d
  let Dinv : IncidenceAlgebra K α := diagElem (fun x => (d x)⁻¹)
  have hd_u : ∀ x, d x * σ (d x) = 1 := fun x => by
    have hcx0 : c (r x) ≠ 0 := left_ne_zero_of_mul_eq_one (hc_u (r x))
    have hσc : σ (c (r x)) = (c (r x))⁻¹ := eq_inv_of_mul_eq_one_right (hc_u (r x))
    have hσf : σ (f x x) = (f x x)⁻¹ := eq_inv_of_mul_eq_one_right (hdiag x)
    have hf0 : f x x ≠ 0 := left_ne_zero_of_mul_eq_one (hdiag x)
    simp only [d, map_mul, map_inv₀, hσc, hσf, inv_inv]
    field_simp [hcx0, hf0]
  have hd0 : ∀ x, d x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one (hd_u x)
  have hDDinv : D * Dinv = 1 := by
    ext a b hab
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
    by_cases heq : a = b
    · subst heq
      rw [Finset.Icc_self, Finset.sum_singleton]
      simp [D, Dinv, mul_inv_cancel₀ (hd0 a)]
    · rw [ite_eq_right_iff.2 (fun h => (heq h).elim)]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hax : a = x
      · subst hax; simp [D, Dinv, heq]
      · simp [D, hax]
  let g := Dinv * f
  have hg_diag : ∀ x, g x x = c (r x) := fun x => by
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton]
    simp only [Dinv, diagElem_apply, ite_true, d]
    have hcx0 : c (r x) ≠ 0 := left_ne_zero_of_mul_eq_one (hc_u (r x))
    have hf0 : f x x ≠ 0 := left_ne_zero_of_mul_eq_one (hdiag x)
    field_simp [hcx0, hf0]
  have hg2 : IsProdConinvolutory σ g 2 :=
    isProdConinvolutory_two_of_strict_diag σ hσ g
      (fun x => by rw [hg_diag x]; exact hc_u (r x))
      (fun x y hxy => by
        rw [hg_diag x, hg_diag y]
        exact hc_inj.ne (hr x y hxy).ne)
  rw [isProdConinvolutory_two_iff] at hg2
  rcases hg2 with ⟨A, B, hA, hB, hgAB⟩
  refine ⟨[D, A, B], rfl, ?_, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact isConinvolutory_diagonal σ d hd_u
    · exact hA
    · exact hB
  · calc [D, A, B].prod = D * (A * B) := by simp [mul_assoc]
    _ = D * (Dinv * f) := by rw [← hgAB]
    _ = (D * Dinv) * f := by rw [← mul_assoc]
    _ = f := by rw [hDDinv, one_mul]

/-- Complex conjugation as a ring automorphism `ℂ ≃+* ℂ`. -/
def conjRingEquiv : ℂ ≃+* ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  map_mul' := map_mul (starRingEnd ℂ)
  map_add' := map_add (starRingEnd ℂ)

@[simp]
lemma conjRingEquiv_apply (z : ℂ) : conjRingEquiv z = starRingEnd ℂ z := rfl

/-- Universal 3-coninvolution theorem over `ℂ` (strictly improving Ballantine's 4-coninvolution
theorem to arbitrary finite poset incidence algebras `I(P, ℂ)`): `f` is a product of 3
coninvolutions in `I(P, ℂ)` iff `∀ x, ‖f x x‖ = 1`. -/
theorem isProdConinvolutory_three_iff_complex [Fintype α] (f : IncidenceAlgebra ℂ α) :
    IsProdConinvolutory conjRingEquiv f 3 ↔ ∀ x : α, ‖f x x‖ = 1 := by
  constructor
  · rintro ⟨l, hlen, hmem, rfl⟩ x
    have hprod_diag : ∀ m : List (IncidenceAlgebra ℂ α),
        (∀ A ∈ m, IsConinvolutory conjRingEquiv A) → ‖m.prod x x‖ = 1 := by
      intro m hm
      induction m with
      | nil => simp
      | cons A t ih =>
        rw [List.prod_cons, IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
          norm_mul]
        have hA : IsConinvolutory conjRingEquiv A := hm A (by simp)
        have hAx : A x x * starRingEnd ℂ (A x x) = 1 := by
          have hx := congrArg (fun g : IncidenceAlgebra ℂ α => g x x) hA
          simpa [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, mapRingEquiv_apply] using hx
        have hnormA : ‖A x x‖ = 1 := by
          have hsq : (‖A x x‖ : ℂ) ^ 2 = 1 := by
            have hmc : A x x * star (A x x) = ((‖A x x‖ : ℂ) ^ 2) := by
              simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (A x x)
            rw [← hmc]
            exact hAx
          have hsqR : ‖A x x‖ ^ 2 = 1 := by exact_mod_cast hsq
          nlinarith [norm_nonneg (A x x)]
        rw [hnormA, one_mul]
        exact ih (fun B hB => hm B (by simp [hB]))
    exact hprod_diag l hmem
  · intro hnorm
    have hdiag : ∀ x, f x x * conjRingEquiv (f x x) = 1 := fun x => by
      have hmc : f x x * star (f x x) = ((‖f x x‖ : ℂ) ^ 2) := by
        simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (f x x)
      change f x x * star (f x x) = 1
      rw [hmc, hnorm x]
      norm_num
    let e := Fintype.equivFin α
    let c : Fin (Fintype.card α) → ℂ :=
      fun k => (1 + (k : ℂ) * Complex.I) / (1 - (k : ℂ) * Complex.I)
    have hc_inj : Function.Injective c := by
      intro i j hij
      have h1i : (1 : ℂ) - (i : ℂ) * Complex.I ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
      have h1j : (1 : ℂ) - (j : ℂ) * Complex.I ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
      have hcross : (1 + (i : ℂ) * Complex.I) * (1 - (j : ℂ) * Complex.I) =
          (1 + (j : ℂ) * Complex.I) * (1 - (i : ℂ) * Complex.I) := by
        dsimp only [c] at hij
        exact (div_eq_div_iff h1i h1j).mp hij
      have hdiff : ((i : ℂ) - (j : ℂ)) * (2 * Complex.I) = 0 := by linear_combination hcross
      have hijC : (i : ℂ) = (j : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by norm_num))
      exact Fin.ext (by exact_mod_cast hijC)
    have hc_u : ∀ k, c k * conjRingEquiv (c k) = 1 := fun k => by
      have h1k : (1 : ℂ) - (k : ℂ) * Complex.I ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
      have h1ks : (1 : ℂ) + (k : ℂ) * Complex.I ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
      have hstar : conjRingEquiv (c k) = (1 - (k : ℂ) * Complex.I) / (1 + (k : ℂ) * Complex.I) := by
        simp [c, map_div₀, map_add, map_sub, map_mul, sub_eq_add_neg]
      rw [hstar]
      dsimp only [c]
      field_simp [h1k, h1ks]
    let d : α → ℂ := fun x => f x x * (c (e x))⁻¹
    let D : IncidenceAlgebra ℂ α := diagElem d
    let Dinv : IncidenceAlgebra ℂ α := diagElem (fun x => (d x)⁻¹)
    have hd_u : ∀ x, d x * conjRingEquiv (d x) = 1 := fun x => by
      have hcx0 : c (e x) ≠ 0 := left_ne_zero_of_mul_eq_one (hc_u (e x))
      have hσc : conjRingEquiv (c (e x)) = (c (e x))⁻¹ := eq_inv_of_mul_eq_one_right (hc_u (e x))
      have hσf : conjRingEquiv (f x x) = (f x x)⁻¹ := eq_inv_of_mul_eq_one_right (hdiag x)
      have hf0 : f x x ≠ 0 := left_ne_zero_of_mul_eq_one (hdiag x)
      simp only [d, map_mul, map_inv₀, hσc, hσf, inv_inv]
      field_simp [hcx0, hf0]
    have hd0 : ∀ x, d x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one (hd_u x)
    have hDDinv : D * Dinv = 1 := by
      ext a b hab
      rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
      by_cases heq : a = b
      · subst heq
        rw [Finset.Icc_self, Finset.sum_singleton]
        simp [D, Dinv, mul_inv_cancel₀ (hd0 a)]
      · rw [ite_eq_right_iff.2 (fun h => (heq h).elim)]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hax : a = x
        · subst hax; simp [D, Dinv, heq]
        · simp [D, hax]
    let g := Dinv * f
    have hg_diag : ∀ x, g x x = c (e x) := fun x => by
      rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton]
      simp only [Dinv, diagElem_apply, ite_true, d]
      have hcx0 : c (e x) ≠ 0 := left_ne_zero_of_mul_eq_one (hc_u (e x))
      have hf0 : f x x ≠ 0 := left_ne_zero_of_mul_eq_one (hdiag x)
      field_simp [hcx0, hf0]
    have hg2 : IsProdConinvolutory conjRingEquiv g 2 :=
      isProdConinvolutory_two_of_strict_diag conjRingEquiv Complex.conj_conj g
        (fun x => by rw [hg_diag x]; exact hc_u (e x))
        (fun x y hxy => by
          rw [hg_diag x, hg_diag y]
          exact hc_inj.ne (e.injective.ne hxy.ne))
    rw [isProdConinvolutory_two_iff] at hg2
    rcases hg2 with ⟨A, B, hA, hB, hgAB⟩
    refine ⟨[D, A, B], rfl, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact isConinvolutory_diagonal conjRingEquiv d hd_u
      · exact hA
      · exact hB
    · calc [D, A, B].prod = D * (A * B) := by simp [mul_assoc]
      _ = D * (Dinv * f) := by rw [← hgAB]
      _ = (D * Dinv) * f := by rw [← mul_assoc]
      _ = f := by rw [hDDinv, one_mul]

end UniversalThree

section EigenspaceAndHasse

variable {K : Type*} {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
  [DecidableEq α] [DecidableLE α] [DecidableLT α]

/-- Eigenspace block-diagonalization: every `f : IncidenceAlgebra K α` over a field `K` is
internally unit-upper-triangularly conjugate to `f'` satisfying `f' x y ≠ 0 → f x x = f y y`. -/
theorem exists_conj_eigenspace_block_diag [Field K] [DecidableEq K] [Fintype α]
    (f : IncidenceAlgebra K α) :
    ∃ (Q : (IncidenceAlgebra K α)ˣ) (f' : IncidenceAlgebra K α),
      f = Q.1 * f' * Q⁻¹.1 ∧ (∀ x, f' x x = f x x) ∧ (∀ x y, f' x y ≠ 0 → f x x = f y y) := by
  have hind : ∀ n : ℕ, ∃ (Q f' : IncidenceAlgebra K α),
      (∀ x, Q x x = 1) ∧ (∀ x, f' x x = f x x) ∧
      (∀ x y, f' x y ≠ 0 → f x x = f y y) ∧
      ∀ a b : α, a ≤ b → #(Finset.Icc a b) ≤ n → (f * Q) a b = (Q * f') a b := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, diagElem (fun x => f x x), fun x => by simp, fun x => by simp, ?_, ?_⟩
      · intro x y hxy
        by_cases heq : x = y
        · subst heq; rfl
        · simp [heq] at hxy
      · intro a b hab hcard
        have hne : #(Finset.Icc a b) ≠ 0 :=
          Finset.card_ne_zero_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
        omega
    | succ n ih =>
      rcases ih with ⟨Q, f', hQdiag, hf'diag, hf'block, hle⟩
      let Q' : IncidenceAlgebra K α :=
        ⟨fun a b => if a < b ∧ #(Finset.Icc a b) = n + 1 ∧ f a a ≠ f b b then
            Q a b + (f b b - f a a)⁻¹ * ((f * Q - Q * f') a b) else Q a b,
          fun a b hab => by
            rw [ite_eq_right_iff.2 (fun h => (hab h.1.le).elim)]
            exact Q.apply_eq_zero_of_not_le hab⟩
      let f'' : IncidenceAlgebra K α :=
        ⟨fun a b => if a < b ∧ #(Finset.Icc a b) = n + 1 ∧ f a a = f b b then
            f' a b + (f * Q - Q * f') a b else f' a b,
          fun a b hab => by
            rw [ite_eq_right_iff.2 (fun h => (hab h.1.le).elim)]
            exact f'.apply_eq_zero_of_not_le hab⟩
      have hQ'diag : ∀ x, Q' x x = 1 := fun x => by
        change (if x < x ∧ _ then _ else Q x x) = 1
        rw [ite_eq_right_iff.2 (fun h => (lt_irrefl x h.1).elim)]
        exact hQdiag x
      have hf''diag : ∀ x, f'' x x = f x x := fun x => by
        change (if x < x ∧ _ then _ else f' x x) = f x x
        rw [ite_eq_right_iff.2 (fun h => (lt_irrefl x h.1).elim)]
        exact hf'diag x
      have hf''block : ∀ x y, f'' x y ≠ 0 → f x x = f y y := fun x y hxy => by
        change (if x < y ∧ #(Finset.Icc x y) = n + 1 ∧ f x x = f y y then _ else f' x y) ≠ 0 at hxy
        split_ifs at hxy with h
        · exact h.2.2
        · exact hf'block x y hxy
      refine ⟨Q', f'', hQ'diag, hf''diag, hf''block, ?_⟩
      intro a b hab hcard
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, Finset.Icc_self,
          Finset.sum_singleton, Finset.sum_singleton, hQ'diag a, hf''diag a, mul_one, one_mul]
      · by_cases hle_n : #(Finset.Icc a b) ≤ n
        · have hQ'xb : ∀ x ∈ Finset.Icc a b, Q' x b = Q x b := fun x hx => by
            rw [Finset.mem_Icc] at hx
            have hxle : #(Finset.Icc x b) ≤ n := by
              have hsub : Finset.Icc x b ⊆ Finset.Icc a b := fun z hz =>
                Finset.mem_Icc.mpr ⟨hx.1.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩
              exact (Finset.card_le_card hsub).trans hle_n
            change (if x < b ∧ #(Finset.Icc x b) = n + 1 ∧ _ then _ else Q x b) = Q x b
            rw [ite_eq_right_iff]; intro h; omega
          have hQ'ax : ∀ x ∈ Finset.Icc a b, Q' a x = Q a x := fun x hx => by
            rw [Finset.mem_Icc] at hx
            have hxle : #(Finset.Icc a x) ≤ n := by
              have hsub : Finset.Icc a x ⊆ Finset.Icc a b := fun z hz =>
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2.trans hx.2⟩
              exact (Finset.card_le_card hsub).trans hle_n
            change (if a < x ∧ #(Finset.Icc a x) = n + 1 ∧ _ then _ else Q a x) = Q a x
            rw [ite_eq_right_iff]; intro h; omega
          have hf''xb : ∀ x ∈ Finset.Icc a b, f'' x b = f' x b := fun x hx => by
            rw [Finset.mem_Icc] at hx
            have hxle : #(Finset.Icc x b) ≤ n := by
              have hsub : Finset.Icc x b ⊆ Finset.Icc a b := fun z hz =>
                Finset.mem_Icc.mpr ⟨hx.1.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩
              exact (Finset.card_le_card hsub).trans hle_n
            change (if x < b ∧ #(Finset.Icc x b) = n + 1 ∧ _ then _ else f' x b) = f' x b
            rw [ite_eq_right_iff]; intro h; omega
          rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply]
          calc ∑ x ∈ Finset.Icc a b, f a x * Q' x b
              = ∑ x ∈ Finset.Icc a b, f a x * Q x b :=
                  Finset.sum_congr rfl fun x hx => by rw [hQ'xb x hx]
          _ = (f * Q) a b := rfl
          _ = (Q * f') a b := hle a b hab hle_n
          _ = ∑ x ∈ Finset.Icc a b, Q a x * f' x b := rfl
          _ = ∑ x ∈ Finset.Icc a b, Q' a x * f'' x b :=
                  Finset.sum_congr rfl fun x hx => by rw [hQ'ax x hx, hf''xb x hx]
        · have hcard_eq : #(Finset.Icc a b) = n + 1 := by omega
          set Δ := (f * Q - Q * f') a b
          have hIoo_f : ∑ x ∈ Finset.Ioo a b, f a x * Q' x b =
              ∑ x ∈ Finset.Ioo a b, f a x * Q x b := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_Ioo] at hx
            have hlt' : #(Finset.Icc x b) < #(Finset.Icc a b) :=
              Icc_card_lt_of_mem_Ioc (Finset.mem_Ioc.mpr ⟨hx.1, hx.2.le⟩)
            have hQ'xb : Q' x b = Q x b := by
              change (if x < b ∧ #(Finset.Icc x b) = n + 1 ∧ _ then _ else Q x b) = Q x b
              rw [ite_eq_right_iff]; intro h; omega
            rw [hQ'xb]
          have hIoo_Q : ∑ x ∈ Finset.Ioo a b, Q' a x * f'' x b =
              ∑ x ∈ Finset.Ioo a b, Q a x * f' x b := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_Ioo] at hx
            have hlt1 : #(Finset.Icc a x) < #(Finset.Icc a b) := by
              refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
              · intro z hz
                rw [Finset.mem_Icc] at hz ⊢
                exact ⟨hz.1, hz.2.trans hx.2.le⟩
              · exact ⟨b, Finset.mem_Icc.mpr ⟨hlt.le, le_rfl⟩,
                  fun h => hx.2.not_ge (Finset.mem_Icc.mp h).2⟩
            have hlt2 : #(Finset.Icc x b) < #(Finset.Icc a b) :=
              Icc_card_lt_of_mem_Ioc (Finset.mem_Ioc.mpr ⟨hx.1, hx.2.le⟩)
            have hQ'ax : Q' a x = Q a x := by
              change (if a < x ∧ #(Finset.Icc a x) = n + 1 ∧ _ then _ else Q a x) = Q a x
              rw [ite_eq_right_iff]; intro h; omega
            have hf''xb : f'' x b = f' x b := by
              change (if x < b ∧ #(Finset.Icc x b) = n + 1 ∧ _ then _ else f' x b) = f' x b
              rw [ite_eq_right_iff]; intro h; omega
            rw [hQ'ax, hf''xb]
          rw [mul_apply_eq_diag_add_Ioo _ _ hlt, mul_apply_eq_diag_add_Ioo _ _ hlt]
          rw [hIoo_f, hIoo_Q, hQ'diag a, hQ'diag b, hf''diag b]
          have hΔ : (f * Q) a b - (Q * f') a b = Δ := rfl
          rw [mul_apply_eq_diag_add_Ioo _ _ hlt, mul_apply_eq_diag_add_Ioo _ _ hlt,
            hQdiag a, hQdiag b, hf'diag b] at hΔ
          by_cases hfeq : f a a = f b b
          · have hQ'ab : Q' a b = Q a b := by
              change (if a < b ∧ #(Finset.Icc a b) = n + 1 ∧ f a a ≠ f b b then _ else Q a b) = Q a b
              rw [ite_eq_right_iff]; intro h; exact (h.2.2 hfeq).elim
            have hf''ab : f'' a b = f' a b + Δ := by
              change (if a < b ∧ #(Finset.Icc a b) = n + 1 ∧ f a a = f b b then _ else f' a b) = _
              rw [ite_eq_left_iff.2 (fun h => (h ⟨hlt, hcard_eq, hfeq⟩).elim)]
            rw [hQ'ab, hf''ab]
            linear_combination hΔ
          · have hQ'ab : Q' a b = Q a b + (f b b - f a a)⁻¹ * Δ := by
              change (if a < b ∧ #(Finset.Icc a b) = n + 1 ∧ f a a ≠ f b b then _ else Q a b) = _
              rw [ite_eq_left_iff.2 (fun h => (h ⟨hlt, hcard_eq, hfeq⟩).elim)]
            have hf''ab : f'' a b = f' a b := by
              change (if a < b ∧ #(Finset.Icc a b) = n + 1 ∧ f a a = f b b then _ else f' a b) = f' a b
              rw [ite_eq_right_iff]; intro h; exact (hfeq h.2.2).elim
            rw [hQ'ab, hf''ab]
            have hne : f b b - f a a ≠ 0 := sub_ne_zero.mpr (Ne.symm hfeq)
            have hcancel : (f a a - f b b) * ((f b b - f a a)⁻¹ * Δ) = -Δ := by
              have hneg : f a a - f b b = -(f b b - f a a) := by ring
              rw [hneg, neg_mul, mul_inv_cancel_left₀ hne]
            linear_combination hΔ + hcancel
  obtain ⟨Q, f', hQdiag, hf'diag, hf'block, hle⟩ := hind (Fintype.card α)
  have hfQ : f * Q = Q * f' := by
    ext a b hab
    exact hle a b hab (Finset.card_le_univ _)
  obtain ⟨Qu, hQu⟩ := isUnit_of_diag_ne_zero Q (fun x => by rw [hQdiag x]; exact one_ne_zero)
  refine ⟨Qu, f', ?_, hf'diag, hf'block⟩
  calc f = f * (Qu.1 * Qu⁻¹.1) := by rw [Qu.mul_inv, mul_one]
  _ = (f * Q) * Qu⁻¹.1 := by rw [hQu, mul_assoc]
  _ = (Q * f') * Qu⁻¹.1 := by rw [hfQ]
  _ = Qu.1 * f' * Qu⁻¹.1 := by rw [hQu]

/-- Hasse covering relation `x ⋖ y` in a partial order. -/
def IsCovering (x y : α) : Prop :=
  x < y ∧ ∀ z : α, ¬ (x < z ∧ z < y)

/-- Undirected Hasse covering adjacency. -/
def HasseAdj (x y : α) : Prop :=
  IsCovering x y ∨ IsCovering y x

/-- A finite poset has a Hasse cycle if its undirected covering graph contains a simple cycle
of length `k ≥ 3`. -/
def HasHasseCycle (α : Type*) [PartialOrder α] : Prop :=
  ∃ (k : ℕ) (hk : 3 ≤ k) (v : Fin k → α), Function.Injective v ∧
    ∀ i : Fin k, HasseAdj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)

/-- If `U * A.1 * conj U = A.1` with unipotent `U`, then `U = A * B` with `B` coninvolutory
if `U` is a product of 2 coninvolutions. More generally, any `2`-coninvolution product `U`
satisfies `∃ A : (IncidenceAlgebra ℂ α)ˣ, U * A.1 * mapRingEquiv conjRingEquiv U = A.1`. -/
lemma exists_unit_conj_eq_of_isProdConinvolutory_two (U : IncidenceAlgebra ℂ α)
    (hU : IsProdConinvolutory conjRingEquiv U 2) :
    ∃ A : (IncidenceAlgebra ℂ α)ˣ, U * A.1 * mapRingEquiv conjRingEquiv U = A.1 := by
  rw [isProdConinvolutory_two_iff] at hU
  rcases hU with ⟨A, B, hA, hB, rfl⟩
  have hAdiag : ∀ x, A x x ≠ 0 := fun x => by
    have hx := congrArg (fun g : IncidenceAlgebra ℂ α => g x x) hA
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, Finset.Icc_self,
      Finset.sum_singleton] at hx
    exact left_ne_zero_of_mul_eq_one (by simpa using hx)
  obtain ⟨Au, hAu⟩ := isUnit_of_diag_ne_zero A hAdiag
  refine ⟨Au, ?_⟩
  rw [hAu]
  calc
    (A * B) * A * mapRingEquiv conjRingEquiv (A * B)
        = (A * B) * (A * mapRingEquiv conjRingEquiv A) * mapRingEquiv conjRingEquiv B := by
            rw [map_mul]; simp only [mul_assoc]
    _ = A * (B * mapRingEquiv conjRingEquiv B) := by rw [hA, mul_one, mul_assoc]
    _ = A := by rw [hB, mul_one]

/-- Fundamental covering-edge obstruction equation: if `U` is unipotent (`∀ x, U x x = 1`) and
`U * A.1 * conj U = A.1`, then on every covering pair `x ⋖ y`,
`A.1 x x * starRingEnd ℂ (U x y) + U x y * A.1 y y = 0`. -/
lemma covering_obstruction_eq {U : IncidenceAlgebra ℂ α} (hU1 : ∀ x, U x x = 1)
    {A : (IncidenceAlgebra ℂ α)ˣ} (hEq : U * A.1 * mapRingEquiv conjRingEquiv U = A.1)
    {x y : α} (hcov : IsCovering x y) :
    A.1 x x * starRingEnd ℂ (U x y) + U x y * A.1 y y = 0 := by
  have hxy : x < y := hcov.1
  have hIoo : Finset.Ioo x y = ∅ := by
    ext z
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    exact hcov.2 z
  have h1 := congrArg (fun g : IncidenceAlgebra ℂ α => g x y) hEq
  rw [mul_apply_eq_diag_add_Ioo _ _ hxy, hIoo, Finset.sum_empty, add_zero] at h1
  have hUA_xx : (U * A.1) x x = A.1 x x := by
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton, hU1 x, one_mul]
  have hUA_xy : (U * A.1) x y = A.1 x y + U x y * A.1 y y := by
    rw [mul_apply_eq_diag_add_Ioo _ _ hxy, hIoo, Finset.sum_empty, add_zero, hU1 x, one_mul]
  have hcU_yy : mapRingEquiv conjRingEquiv U y y = 1 := by
    rw [mapRingEquiv_apply, hU1 y, map_one]
  rw [hUA_xx, hUA_xy, hcU_yy, mul_one, mapRingEquiv_apply, conjRingEquiv_apply] at h1
  linear_combination h1

/-- Hasse cycle obstruction: if the undirected Hasse graph `H(α)` contains a simple cycle,
then there exists a unipotent `U ∈ U(α, ℂ)` that is not even weakly c-invertible
(`¬ ∃ A, U * A * conj U = A`), and hence `¬ IsProdConinvolutory conjRingEquiv U 2`. -/
theorem hasse_cycle_obstruction (hcyc : HasHasseCycle α) :
    ∃ U : IncidenceAlgebra ℂ α, (∀ x, U x x = 1) ∧
      (¬ ∃ A : (IncidenceAlgebra ℂ α)ˣ, U * A.1 * mapRingEquiv conjRingEquiv U = A.1) ∧
      ¬ IsProdConinvolutory conjRingEquiv U 2 := by
  rcases hcyc with ⟨k, hk3, v, hv_inj, hv_adj⟩
  have hk0 : 0 < k := by omega
  let next : Fin k → Fin k := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ hk0⟩
  by_cases heven : Even k
  · let i0 : Fin k := ⟨0, hk0⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let U : IncidenceAlgebra ℂ α :=
      ⟨fun a b => if a = b then 1
        else if a < b then
          (if (a = v i0 ∧ b = v i1) ∨ (a = v i1 ∧ b = v i0) then Complex.I else 1)
        else 0,
        fun a b hab => by
          have hne : a ≠ b := fun h => hab (h ▸ le_rfl)
          have hnlt : ¬a < b := fun h => hab h.le
          simp [hne, hnlt]⟩
    have hU1 : ∀ x, U x x = 1 := fun x => if_pos rfl
    have hnot : ¬ ∃ A : (IncidenceAlgebra ℂ α)ˣ, U * A.1 * mapRingEquiv conjRingEquiv U = A.1 := by
      rintro ⟨A, hEq⟩
      have hstep : ∀ i : Fin k,
          A.1 (v (next i)) (v (next i)) = (if i = i0 then 1 else (-1 : ℂ)) * A.1 (v i) (v i) := by
        intro i
        have hedge : ∀ {x y : α}, IsCovering x y →
            ((x = v i0 ∧ y = v i1) ∨ (x = v i1 ∧ y = v i0) → A.1 y y = A.1 x x ∧ A.1 x x = A.1 y y) ∧
            (¬((x = v i0 ∧ y = v i1) ∨ (x = v i1 ∧ y = v i0)) → A.1 y y = -A.1 x x ∧ A.1 x x = -A.1 y y) := by
          intro x y hcov
          have hobs := covering_obstruction_eq hU1 hEq hcov
          have hUxy : U x y = if (x = v i0 ∧ y = v i1) ∨ (x = v i1 ∧ y = v i0) then Complex.I else 1 := by
            change (if x = y then 1 else if x < y then _ else 0) = _
            rw [ite_eq_right_iff.2 (fun h => (hcov.1.ne h).elim), ite_eq_left_iff.2 (fun h => (h hcov.1).elim)]
          constructor
          · intro h01
            rw [hUxy, ite_eq_left_iff.2 (fun h => (h h01).elim)] at hobs
            have hstarI : starRingEnd ℂ Complex.I = -Complex.I := by simp
            rw [hstarI] at hobs
            have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
            have hdiff : Complex.I * (A.1 y y - A.1 x x) = 0 := by linear_combination hobs
            have heqA := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hI)
            exact ⟨heqA, heqA.symm⟩
          · intro hn01
            rw [hUxy, ite_eq_right_iff.2 (fun h => (hn01 h).elim), map_one, mul_one, one_mul] at hobs
            exact ⟨eq_neg_of_add_eq_zero_right hobs, eq_neg_of_add_eq_zero_left hobs⟩
        have hmatch : ((v i = v i0 ∧ v (next i) = v i1) ∨ (v i = v i1 ∧ v (next i) = v i0)) ↔ i = i0 := by
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hv_inj h1
            · have hi1 : i = i1 := hv_inj h1
              have hi2 : next i = i0 := hv_inj h2
              rw [hi1] at hi2
              have hv2 := congrArg Fin.val hi2
              simp only [next, i1, i0, Nat.mod_eq_of_lt (by omega : 2 < k)] at hv2
              omega
          · rintro rfl
            left
            refine ⟨rfl, congrArg v ?_⟩
            ext
            simp [next, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < k)]
        rcases hv_adj i with hcov | hcov
        · by_cases hi : i = i0
          · have h01 := hmatch.mpr hi
            rw [if_pos hi, one_mul]
            exact ((hedge hcov).1 h01).1
          · have hn01 : ¬((v i = v i0 ∧ v (next i) = v i1) ∨ (v i = v i1 ∧ v (next i) = v i0)) :=
              fun h => hi (hmatch.mp h)
            rw [if_neg hi]
            simpa [neg_one_mul] using ((hedge hcov).2 hn01).1
        · by_cases hi : i = i0
          · have h01 : (v (next i) = v i0 ∧ v i = v i1) ∨ (v (next i) = v i1 ∧ v i = v i0) := by
              have h01' := hmatch.mpr hi
              rcases h01' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩
            rw [if_pos hi, one_mul]
            exact ((hedge hcov).1 h01).2
          · have hn01 : ¬((v (next i) = v i0 ∧ v i = v i1) ∨ (v (next i) = v i1 ∧ v i = v i0)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hi (hmatch.mp (Or.inr ⟨h2, h1⟩))
              · exact hi (hmatch.mp (Or.inl ⟨h2, h1⟩))
            rw [if_neg hi]
            simpa [neg_one_mul] using ((hedge hcov).2 hn01).2
      have hwalk : ∀ m : ℕ, 1 ≤ m → m ≤ k →
          A.1 (v ⟨m % k, Nat.mod_lt m hk0⟩) (v ⟨m % k, Nat.mod_lt m hk0⟩) =
            (-1 : ℂ) ^ (m - 1) * A.1 (v i0) (v i0) := by
        intro m hm1 hmk
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0
            have h1 := hstep i0
            have h1mod : next i0 = ⟨1 % k, Nat.mod_lt 1 hk0⟩ := by
              ext; simp [next, i0]
            rw [h1mod] at h1
            simpa [i0] using h1
          · have hm1' : 1 ≤ m := by omega
            have hmk' : m ≤ k := by omega
            have ihm := ih hm1' hmk'
            let im : Fin k := ⟨m % k, Nat.mod_lt m hk0⟩
            have him_ne : im ≠ i0 := by
              intro h
              have hv := congrArg Fin.val h
              simp only [im, i0, Nat.mod_eq_of_lt (by omega : m < k)] at hv
              omega
            have hsm := hstep im
            rw [if_neg him_ne] at hsm
            have hsucc : next im = ⟨(m + 1) % k, Nat.mod_lt (m + 1) hk0⟩ := by
              ext
              simp only [next, im]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hsucc] at hsm
            rw [hsm, ihm]
            have hexp : m + 1 - 1 = (m - 1) + 1 := by omega
            rw [hexp, pow_succ']
            ring
      have hk_walk := hwalk k (by omega) le_rfl
      have hkmod : (⟨k % k, Nat.mod_lt k hk0⟩ : Fin k) = i0 := by
        ext; simp [i0]
      rw [hkmod] at hk_walk
      obtain ⟨m, hm⟩ := heven
      have hpow : (-1 : ℂ) ^ (k - 1) = -1 := by
        have hkodd : Odd (k - 1) := ⟨m - 1, by omega⟩
        exact hkodd.neg_one_pow
      rw [hpow] at hk_walk
      have hA0 : A.1 (v i0) (v i0) ≠ 0 := (isUnit_iff_diag_ne_zero A.1).mp A.isUnit (v i0)
      have h2 : 2 * A.1 (v i0) (v i0) = 0 := by linear_combination hk_walk
      exact hA0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    exact ⟨U, hU1, hnot, fun h2 => hnot (exists_unit_conj_eq_of_isProdConinvolutory_two U h2)⟩
  · let U : IncidenceAlgebra ℂ α :=
      ⟨fun a b => if a = b then 1 else if a < b then 1 else 0,
        fun a b hab => by
          have hne : a ≠ b := fun h => hab (h ▸ le_rfl)
          have hnlt : ¬a < b := fun h => hab h.le
          simp [hne, hnlt]⟩
    have hU1 : ∀ x, U x x = 1 := fun x => if_pos rfl
    have hnot : ¬ ∃ A : (IncidenceAlgebra ℂ α)ˣ, U * A.1 * mapRingEquiv conjRingEquiv U = A.1 := by
      rintro ⟨A, hEq⟩
      have hstep : ∀ i : Fin k, A.1 (v (next i)) (v (next i)) = -A.1 (v i) (v i) := by
        intro i
        have hU_cov : ∀ {x y : α}, IsCovering x y → U x y = 1 := fun {x y} hcov => by
          change (if x = y then 1 else if x < y then 1 else 0) = 1
          rw [ite_eq_right_iff.2 (fun h => (hcov.1.ne h).elim), ite_eq_left_iff.2 (fun h => (h hcov.1).elim)]
        rcases hv_adj i with hcov | hcov
        · have hobs := covering_obstruction_eq hU1 hEq hcov
          rw [hU_cov hcov, map_one, mul_one, one_mul] at hobs
          exact eq_neg_of_add_eq_zero_right hobs
        · have hobs := covering_obstruction_eq hU1 hEq hcov
          rw [hU_cov hcov, map_one, mul_one, one_mul] at hobs
          exact eq_neg_of_add_eq_zero_left hobs
      have hwalk : ∀ m : ℕ,
          A.1 (v ⟨m % k, Nat.mod_lt m hk0⟩) (v ⟨m % k, Nat.mod_lt m hk0⟩) =
            (-1 : ℂ) ^ m * A.1 (v ⟨0, hk0⟩) (v ⟨0, hk0⟩) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          let im : Fin k := ⟨m % k, Nat.mod_lt m hk0⟩
          have hsm := hstep im
          have hsucc : next im = ⟨(m + 1) % k, Nat.mod_lt (m + 1) hk0⟩ := by
            ext
            simp only [next, im]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hsucc] at hsm
          rw [hsm, ih, pow_succ']
          ring
      have hk_walk := hwalk k
      have hkmod : (⟨k % k, Nat.mod_lt k hk0⟩ : Fin k) = ⟨0, hk0⟩ := by ext; simp
      rw [hkmod] at hk_walk
      have hkodd : Odd k := Nat.not_even_iff_odd.mp heven
      rw [hkodd.neg_one_pow] at hk_walk
      have hA0 : A.1 (v ⟨0, hk0⟩) (v ⟨0, hk0⟩) ≠ 0 :=
        (isUnit_iff_diag_ne_zero A.1).mp A.isUnit (v ⟨0, hk0⟩)
      have h2 : 2 * A.1 (v ⟨0, hk0⟩) (v ⟨0, hk0⟩) = 0 := by linear_combination hk_walk
      exact hA0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    exact ⟨U, hU1, hnot, fun h2 => hnot (exists_unit_conj_eq_of_isProdConinvolutory_two U h2)⟩

/-- In any finite acyclic symmetric irreflexive graph, every nonempty subset has a vertex of
degree at most 1 in that subset (a leaf). -/
lemma exists_leaf_of_acyclic [Fintype α] (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬adj x x)
    (hacyc : ¬ ∃ (k : ℕ) (hk : 3 ≤ k) (v : Fin k → α), Function.Injective v ∧
      ∀ i : Fin k, adj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (S : Finset α) (hS : S.Nonempty) :
    ∃ v ∈ S, #(S.filter (adj v)) ≤ 1 := by
  classical
  by_contra h
  push Not at h
  have hdeg : ∀ v ∈ S, 2 ≤ #(S.filter (adj v)) := fun v hv => h v hv
  obtain ⟨v0, hv0⟩ := hS
  have hv0_nbr : (S.filter (adj v0)).Nonempty := by
    rw [← Finset.card_pos]
    have := hdeg v0 hv0
    omega
  obtain ⟨v1, hv1_mem⟩ := hv0_nbr
  rw [Finset.mem_filter] at hv1_mem
  have hstep : ∀ x y : α, x ∈ S → y ∈ S → adj x y →
      ∃ z ∈ S, adj y z ∧ z ≠ x := by
    intro x y hx hy hxy
    have h2 := hdeg y hy
    have hgt : 1 < #(S.filter (adj y)) := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_filter] at ha hb
    by_cases hax : a = x
    · exact ⟨b, hb.1, hb.2, fun hbx => hab (hax.trans hbx.symm)⟩
    · exact ⟨a, ha.1, ha.2, hax⟩
  let pairStep : {p : α × α // p.1 ∈ S ∧ p.2 ∈ S ∧ adj p.1 p.2} →
      {p : α × α // p.1 ∈ S ∧ p.2 ∈ S ∧ adj p.1 p.2} :=
    fun ⟨⟨x, y⟩, hx, hy, hxy⟩ =>
      let z := Classical.choose (hstep x y hx hy hxy)
      let hz := Classical.choose_spec (hstep x y hx hy hxy)
      ⟨(y, z), hy, hz.1, hz.2.1⟩
  let walk : ℕ → {p : α × α // p.1 ∈ S ∧ p.2 ∈ S ∧ adj p.1 p.2} :=
    fun n => pairStep^[n] ⟨(v0, v1), hv0, hv1_mem.1, hv1_mem.2⟩
  let w : ℕ → α := fun n => (walk n).1.1
  have hw_adj : ∀ n, adj (w n) (w (n + 1)) := fun n => by
    have h1 : (walk (n + 1)).1.1 = (walk n).1.2 := by
      simp only [walk, Function.iterate_succ_apply']
      rfl
    change adj (walk n).1.1 (walk (n + 1)).1.1
    rw [h1]
    exact (walk n).2.2.2
  have hw_nb : ∀ n, w (n + 2) ≠ w n := fun n => by
    have h2 : (walk (n + 2)).1.1 = (walk (n + 1)).1.2 := by
      simp only [walk, Function.iterate_succ_apply']
      rfl
    have h1 : (walk (n + 1)).1.2 = Classical.choose (hstep (walk n).1.1 (walk n).1.2
        (walk n).2.1 (walk n).2.2.1 (walk n).2.2.2) := by
      simp only [walk, Function.iterate_succ_apply']
      rfl
    change (walk (n + 2)).1.1 ≠ (walk n).1.1
    rw [h2, h1]
    exact (Classical.choose_spec (hstep (walk n).1.1 (walk n).1.2
      (walk n).2.1 (walk n).2.2.1 (walk n).2.2.2)).2.2
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, w i = w (i + d) := by
    have hnotinj : ¬Function.Injective w := by
      intro hinj
      have hcard : Fintype.card (Fin (Fintype.card α + 1)) ≤ Fintype.card α :=
        Fintype.card_le_of_injective (fun n : Fin (Fintype.card α + 1) => w n.1)
          (fun a b hab => Fin.ext (hinj hab))
      simp at hcard
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨a, b, hab, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b - a, by omega, a, by rwa [Nat.add_sub_cancel' hlt.le]⟩
    · exact ⟨a - b, by omega, b, by rw [Nat.add_sub_cancel' hgt.le]; exact hab.symm⟩
  let d := Nat.find hrep
  have hd_spec : 0 < d ∧ ∃ i : ℕ, w i = w (i + d) := Nat.find_spec hrep
  have hd_min : ∀ d' < d, ¬(0 < d' ∧ ∃ i : ℕ, w i = w (i + d')) := fun d' hd' => Nat.find_min hrep hd'
  obtain ⟨i, hi⟩ := hd_spec.2
  have hd3 : 3 ≤ d := by
    by_contra hdlt
    have hd12 : d = 1 ∨ d = 2 := by omega
    rcases hd12 with hd1 | hd2
    · rw [hd1] at hi
      exact hirr (w i) (hi ▸ hw_adj i)
    · rw [hd2] at hi
      exact hw_nb i hi.symm
  apply hacyc
  refine ⟨d, hd3, fun t : Fin d => w (i + t.1), ?_, ?_⟩
  · have hinj_le : ∀ t₁ t₂ : Fin d, t₁.1 ≤ t₂.1 → w (i + t₁.1) = w (i + t₂.1) → t₁ = t₂ := by
      intro t₁ t₂ hle ht
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact Fin.ext heq
      · exfalso
        have hlt_d : t₂.1 - t₁.1 < d := by omega
        refine hd_min (t₂.1 - t₁.1) hlt_d ⟨by omega, i + t₁.1, ?_⟩
        rw [Nat.add_assoc, Nat.add_sub_cancel' hlt'.le]
        exact ht
    intro t₁ t₂ ht
    rcases le_total t₁.1 t₂.1 with hle | hle
    · exact hinj_le t₁ t₂ hle ht
    · exact (hinj_le t₂ t₁ hle ht.symm).symm
  · intro t
    by_cases hlast : t.1 + 1 < d
    · have hidx : (⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨t.1 + 1, hlast⟩ := by
        ext; exact Nat.mod_eq_of_lt hlast
      rw [hidx]
      dsimp only
      rw [← Nat.add_assoc]
      exact hw_adj (i + t.1)
    · have ht_eq : t.1 + 1 = d := by omega
      have hidx : (⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ := by
        ext; simp [ht_eq]
      rw [hidx]
      dsimp only
      rw [add_zero, hi]
      have h1 : i + t.1 + 1 = i + d := by omega
      rw [← h1]
      exact hw_adj (i + t.1)

/-- Existence of a unit-circle potential on any finite acyclic graph. -/
lemma exists_potential_of_acyclic [Fintype α] (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬adj x x)
    (hacyc : ¬ ∃ (k : ℕ) (hk : 3 ≤ k) (v : Fin k → α), Function.Injective v ∧
      ∀ i : Fin k, adj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (w : α → α → ℂ) (hw_norm : ∀ x y, adj x y → ‖w x y‖ = 1)
    (hw_inv : ∀ x y, adj x y → w y x = (w x y)⁻¹) :
    ∃ a : α → ℂ, (∀ x, ‖a x‖ = 1) ∧ ∀ x y, adj x y → a y = w x y * a x := by
  classical
  have hind : ∀ n : ℕ, ∀ S : Finset α, #S ≤ n →
      ∃ a : α → ℂ, (∀ x, ‖a x‖ = 1) ∧ ∀ x ∈ S, ∀ y ∈ S, adj x y → a y = w x y * a x := by
    intro n
    induction n with
    | zero =>
      intro S hS
      refine ⟨fun _ => 1, fun _ => norm_one, fun x hx => by simp at hS; simp [hS] at hx⟩
    | succ n ih =>
      intro S hS
      by_cases hSne : S.Nonempty
      · obtain ⟨v, hvS, hvdeg⟩ := exists_leaf_of_acyclic adj hsym hirr hacyc S hSne
        have hS' : #(S.erase v) ≤ n := by
          rw [Finset.card_erase_of_mem hvS]
          omega
        obtain ⟨a₀, ha₀_norm, ha₀_eq⟩ := ih (S.erase v) hS'
        by_cases hnbr : ∃ u ∈ S.erase v, adj v u
        · obtain ⟨u, hu_mem, hvu⟩ := hnbr
          have huv : adj u v := hsym v u hvu
          let a : α → ℂ := fun x => if x = v then w u v * a₀ u else a₀ x
          have ha_norm : ∀ x, ‖a x‖ = 1 := fun x => by
            dsimp only [a]
            split_ifs
            · rw [norm_mul, hw_norm u v huv, ha₀_norm u, mul_one]
            · exact ha₀_norm x
          refine ⟨a, ha_norm, fun x hx y hy hxy => ?_⟩
          have huniq : ∀ z ∈ S, adj v z → z = u := fun z hz hvz => by
            have hzu : z ∈ S.filter (adj v) := Finset.mem_filter.mpr ⟨hz, hvz⟩
            have huu : u ∈ S.filter (adj v) := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu_mem, hvu⟩
            by_contra hne
            have h2 : 2 ≤ #(S.filter (adj v)) := Finset.one_lt_card.mpr ⟨z, hzu, u, huu, hne⟩
            omega
          by_cases hxv : x = v
          · have hyu : y = u := huniq y hy (hxv ▸ hxy)
            have huv_ne : u ≠ v := fun h => hirr u (h ▸ huv)
            rw [hxv, hyu]
            simp only [a, if_pos rfl, if_neg huv_ne]
            have hw0 : w v u ≠ 0 := by
              intro h0
              have := hw_norm v u hvu
              rw [h0, norm_zero] at this
              norm_num at this
            rw [hw_inv v u hvu, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
          · by_cases hyv : y = v
            · have hxu : x = u := huniq x hx (hyv ▸ hsym x y hxy)
              have huv_ne : u ≠ v := fun h => hirr u (h ▸ huv)
              rw [hxu, hyv]
              simp only [a, if_pos rfl, if_neg huv_ne]
            · simp only [a, if_neg hxv, if_neg hyv]
              exact ha₀_eq x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
        · push Not at hnbr
          let a : α → ℂ := fun x => if x = v then 1 else a₀ x
          refine ⟨a, fun x => by dsimp only [a]; split_ifs <;> [exact norm_one; exact ha₀_norm x],
            fun x hx y hy hxy => ?_⟩
          by_cases hxv : x = v
          · subst hxv
            have hy_ne : y ≠ x := fun h => hirr x (h ▸ hxy)
            exact (hnbr y (Finset.mem_erase.mpr ⟨hy_ne, hy⟩) hxy).elim
          · by_cases hyv : y = v
            · subst hyv
              exact (hnbr x (Finset.mem_erase.mpr ⟨hxv, hx⟩) (hsym x y hxy)).elim
            · simp only [a, if_neg hxv, if_neg hyv]
              exact ha₀_eq x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        exact ⟨fun _ => 1, fun _ => norm_one, fun x hx => (Finset.notMem_empty x hx).elim⟩
  obtain ⟨a, ha_norm, ha_eq⟩ := hind (Fintype.card α) Finset.univ (Finset.card_le_univ _)
  exact ⟨a, ha_norm, fun x y hxy => ha_eq x (Finset.mem_univ x) y (Finset.mem_univ y) hxy⟩

/-- Exact trichotomy for finite posets of height ≤ 2 (`∀ x y z, ¬ (x < y ∧ y < z)`):
1. Width = 1 ↔ `α` is an antichain.
2. Width = 2 ↔ `α` is not an antichain and `H(α)` is acyclic.
3. Width = 3 ↔ `H(α)` has a cycle. -/
theorem height_le_two_trichotomy [Fintype α] (hht : ∀ x y z : α, ¬ (x < y ∧ y < z)) :
    ((∀ f : IncidenceAlgebra ℂ α, (∀ x, ‖f x x‖ = 1) → IsProdConinvolutory conjRingEquiv f 1) ↔
        ∀ x y : α, x ≤ y → x = y) ∧
    (¬ HasHasseCycle α →
      ∀ f : IncidenceAlgebra ℂ α, (∀ x, ‖f x x‖ = 1) → IsProdConinvolutory conjRingEquiv f 2) ∧
    (HasHasseCycle α →
      ∃ U : IncidenceAlgebra ℂ α, (∀ x, ‖U x x‖ = 1) ∧ ¬ IsProdConinvolutory conjRingEquiv U 2) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h1 x y hxy
      by_contra hne
      have hlt : x < y := lt_of_le_of_ne hxy hne
      let U : IncidenceAlgebra ℂ α :=
        ⟨fun a b => if a = b then 1 else if a = x ∧ b = y then 1 else 0,
          fun a b hab => by
            have hne' : a ≠ b := fun h => hab (h ▸ le_rfl)
            have hnot : ¬(a = x ∧ b = y) := by rintro ⟨rfl, rfl⟩; exact hab hxy
            simp [hne', hnot]⟩
      have hU1 := h1 U (fun z => by change ‖if z = z then 1 else _‖ = 1; simp)
      rw [isProdConinvolutory_one_iff, IsConinvolutory] at hU1
      have hUxy := congrArg (fun g : IncidenceAlgebra ℂ α => g x y) hU1
      rw [IncidenceAlgebra.one_apply, ite_eq_right_iff.2 (fun h => (hlt.ne h).elim)] at hUxy
      have hIoo : Finset.Ioo x y = ∅ := by
        ext z
        simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        exact hht x z y
      rw [mul_apply_eq_diag_add_Ioo _ _ hlt, hIoo, Finset.sum_empty, add_zero] at hUxy
      have hUxx : U x x = 1 := if_pos rfl
      have hUyy : mapRingEquiv conjRingEquiv U y y = 1 := by
        rw [mapRingEquiv_apply]; change starRingEnd ℂ (if y = y then 1 else _) = 1; simp
      have hUxy_val : U x y = 1 := by
        change (if x = y then 1 else if x = x ∧ y = y then 1 else 0) = 1
        simp [hlt.ne]
      have hcUxy_val : mapRingEquiv conjRingEquiv U x y = 1 := by
        rw [mapRingEquiv_apply, hUxy_val, map_one]
      rw [hUxx, hUyy, hUxy_val, hcUxy_val] at hUxy
      norm_num at hUxy
    · intro hantichain f hnorm
      rw [isProdConinvolutory_one_iff]
      have hf_diag : f = diagElem (fun x => f x x) := by
        ext a b hab
        have heq := hantichain a b hab
        subst heq
        simp
      rw [hf_diag]
      refine isConinvolutory_diagonal conjRingEquiv (fun x => f x x) fun x => ?_
      have hmc : f x x * star (f x x) = ((‖f x x‖ : ℂ) ^ 2) := by
        simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (f x x)
      change f x x * star (f x x) = 1
      rw [hmc, hnorm x]
      norm_num
  · intro hno_cyc f hnorm
    classical
    obtain ⟨Q, f', hf_eq, hf'diag, hf'block⟩ := exists_conj_eigenspace_block_diag f
    rw [hf_eq]
    apply isProdConinvolutory_two_conj conjRingEquiv Complex.conj_conj Q
    have hf'norm : ∀ x, ‖f' x x‖ = 1 := fun x => by rw [hf'diag x]; exact hnorm x
    have hf'diag_u : ∀ x, f' x x * starRingEnd ℂ (f' x x) = 1 := fun x => by
      have hmc : f' x x * star (f' x x) = ((‖f' x x‖ : ℂ) ^ 2) := by
        simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (f' x x)
      change f' x x * star (f' x x) = 1
      rw [hmc, hf'norm x]
      norm_num
    let D : IncidenceAlgebra ℂ α := diagElem (fun x => f' x x)
    let Dinv : IncidenceAlgebra ℂ α := diagElem (fun x => (f' x x)⁻¹)
    have hf'0 : ∀ x, f' x x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one (hf'diag_u x)
    have hDDinv : D * Dinv = 1 := by
      ext a b hab
      rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
      by_cases heq : a = b
      · subst heq; rw [Finset.Icc_self, Finset.sum_singleton]; simp [D, Dinv, mul_inv_cancel₀ (hf'0 a)]
      · rw [ite_eq_right_iff.2 (fun h => (heq h).elim)]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hax : a = x
        · subst hax; simp [D, Dinv, heq]
        · simp [D, hax]
    let U := Dinv * f'
    have hU1 : ∀ x, U x x = 1 := fun x => by
      rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton]
      simp [U, Dinv, inv_mul_cancel₀ (hf'0 x)]
    have hU_block : ∀ x y, U x y ≠ 0 → f' x x = f' y y := fun x y hxy => by
      have hUxy : U x y = (f' x x)⁻¹ * f' x y := by
        rw [IncidenceAlgebra.mul_apply]
        by_cases hle : x ≤ y
        · rw [Finset.sum_eq_single x]
          · simp [Dinv]
          · intro z _ hzx; simp [Dinv, hzx.symm]
          · intro hx; exact (hx (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)).elim
        · rw [U.apply_eq_zero_of_not_le hle] at hxy
          exact (hxy rfl).elim
      rw [hUxy] at hxy
      have hf'xy0 : f' x y ≠ 0 := fun h => hxy (by rw [h, mul_zero])
      rw [hf'diag x, hf'diag y]
      exact hf'block x y hf'xy0
    -- Build potential on `adj x y ↔ (x < y ∧ U x y ≠ 0) ∨ (y < x ∧ U y x ≠ 0)`
    let adj : α → α → Prop := fun x y => (x < y ∧ U x y ≠ 0) ∨ (y < x ∧ U y x ≠ 0)
    have hsym : ∀ x y, adj x y → adj y x := fun x y h => h.symm
    have hirr : ∀ x, ¬adj x x := fun x h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl x h
    have hacyc_adj : ¬ ∃ (k : ℕ) (hk : 3 ≤ k) (v : Fin k → α), Function.Injective v ∧
        ∀ i : Fin k, adj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      rintro ⟨k, hk3, v, hv_inj, hadj⟩
      apply hno_cyc
      refine ⟨k, hk3, v, hv_inj, fun i => ?_⟩
      rcases hadj i with ⟨hlt, _⟩ | ⟨hlt, _⟩
      · exact Or.inl ⟨hlt, fun z => hht _ z _⟩
      · exact Or.inr ⟨hlt, fun z => hht _ z _⟩
    let w : α → α → ℂ := fun x y =>
      if hxy : x < y ∧ U x y ≠ 0 then -(starRingEnd ℂ (U x y) / U x y)
      else if hyx : y < x ∧ U y x ≠ 0 then -(U y x / starRingEnd ℂ (U y x))
      else 1
    have hw_norm : ∀ x y, adj x y → ‖w x y‖ = 1 := fun x y h => by
      rcases h with ⟨hlt, hne⟩ | ⟨hlt, hne⟩
      · dsimp only [w]
        rw [dite_eq_left_iff.2 (fun h => (h ⟨hlt, hne⟩).elim)]
        simp only [norm_neg, norm_div, Complex.norm_conj]
        exact div_self (norm_ne_zero_iff.mpr hne)
      · have hnot : ¬(x < y ∧ U x y ≠ 0) := fun h => lt_asymm hlt h.1
        dsimp only [w]
        rw [dite_eq_right_iff.2 (fun h => (hnot h).elim),
          dite_eq_left_iff.2 (fun h => (h ⟨hlt, hne⟩).elim)]
        simp only [norm_neg, norm_div, Complex.norm_conj]
        exact div_self (norm_ne_zero_iff.mpr hne)
    have hw_inv : ∀ x y, adj x y → w y x = (w x y)⁻¹ := fun x y h => by
      rcases h with ⟨hlt, hne⟩ | ⟨hlt, hne⟩
      · have hnot : ¬(y < x ∧ U y x ≠ 0) := fun h => lt_asymm hlt h.1
        dsimp only [w]
        rw [dite_eq_right_iff.2 (fun h => (hnot h).elim),
          dite_eq_left_iff.2 (fun h => (h ⟨hlt, hne⟩).elim),
          dite_eq_left_iff.2 (fun h => (h ⟨hlt, hne⟩).elim)]
        simp [inv_neg, inv_div]
      · have hnot : ¬(x < y ∧ U x y ≠ 0) := fun h => lt_asymm hlt h.1
        dsimp only [w]
        rw [dite_eq_left_iff.2 (fun h => (h ⟨hlt, hne⟩).elim),
          dite_eq_right_iff.2 (fun h => (hnot h).elim),
          dite_eq_left_iff.2 (fun h => (h ⟨hlt, hne⟩).elim)]
        simp [inv_neg, inv_div]
    obtain ⟨a, ha_norm, ha_eq⟩ := exists_potential_of_acyclic adj hsym hirr hacyc_adj w hw_norm hw_inv
    let A : IncidenceAlgebra ℂ α := diagElem a
    have hA_u : IsConinvolutory conjRingEquiv A := isConinvolutory_diagonal conjRingEquiv a (fun x => by
      have hmc : a x * star (a x) = ((‖a x‖ : ℂ) ^ 2) := by
        simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (a x)
      change a x * star (a x) = 1
      rw [hmc, ha_norm x]
      norm_num)
    have hA_inv : A * mapRingEquiv conjRingEquiv A = 1 := hA_u
    let B : IncidenceAlgebra ℂ α := mapRingEquiv conjRingEquiv A * f'
    have hAB : f' = A * B := by
      calc f' = (A * mapRingEquiv conjRingEquiv A) * f' := by rw [hA_inv, one_mul]
      _ = A * B := by simp [B, mul_assoc]
    have hB_u : IsConinvolutory conjRingEquiv B := by
      rw [IsConinvolutory]
      have hf'eq : f' = D * U := by
        calc f' = (D * Dinv) * f' := by rw [hDDinv, one_mul]
        _ = D * U := by simp [U, mul_assoc]
      have hcomm : f' * A * mapRingEquiv conjRingEquiv f' = A := by
        ext x y hxy
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
            IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton, mapRingEquiv_apply,
            conjRingEquiv_apply]
          simp only [A, diagElem_apply, ite_true]
          have hf'mul : f' x x * starRingEnd ℂ (f' x x) = 1 := hf'diag_u x
          calc f' x x * a x * starRingEnd ℂ (f' x x)
              = (f' x x * starRingEnd ℂ (f' x x)) * a x := by ring
          _ = a x := by rw [hf'mul, one_mul]
        · have hIoo : Finset.Ioo x y = ∅ := by
            ext z
            simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
            exact hht x z y
          rw [mul_apply_eq_diag_add_Ioo _ _ hlt, hIoo, Finset.sum_empty, add_zero]
          have hf'A_xx : (f' * A) x x = f' x x * a x := by
            rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton]
            simp [A]
          have hf'A_xy : (f' * A) x y = f' x y * a y := by
            rw [mul_apply_eq_diag_add_Ioo _ _ hlt, hIoo, Finset.sum_empty, add_zero]
            simp [A, hlt.ne]
          rw [hf'A_xx, hf'A_xy, mapRingEquiv_apply, mapRingEquiv_apply, conjRingEquiv_apply,
            conjRingEquiv_apply]
          have hAxy : A x y = 0 := by simp [A, hlt.ne]
          rw [hAxy]
          by_cases hf'xy0 : f' x y = 0
          · simp [hf'xy0]
          · have hfeq : f' x x = f' y y := by
              rw [hf'diag x, hf'diag y]
              exact hf'block x y hf'xy0
            have hUxy : U x y = (f' x x)⁻¹ * f' x y := by
              rw [IncidenceAlgebra.mul_apply]
              rw [Finset.sum_eq_single x]
              · simp [Dinv]
              · intro z _ hzx; simp [Dinv, hzx.symm]
              · intro hx; exact (hx (Finset.mem_Icc.mpr ⟨le_rfl, hlt.le⟩)).elim
            have hUxy0 : U x y ≠ 0 := by
              rw [hUxy]
              exact mul_ne_zero (inv_ne_zero (hf'0 x)) hf'xy0
            have hay := ha_eq x y (Or.inl ⟨hlt, hUxy0⟩)
            dsimp only [w] at hay
            rw [dite_eq_left_iff.2 (fun h => (h ⟨hlt, hUxy0⟩).elim)] at hay
            have hf'xy_eq : f' x y = f' x x * U x y := by
              rw [hUxy, mul_inv_cancel_left₀ (hf'0 x)]
            rw [hf'xy_eq, map_mul, eq_inv_of_mul_eq_one_right (hf'diag_u x), ← hfeq, hay]
            have h1 : f' x x * (f' x x)⁻¹ = 1 := mul_inv_cancel₀ (hf'0 x)
            calc f' x x * a x * ((f' x x)⁻¹ * starRingEnd ℂ (U x y)) +
                    f' x x * U x y * (-(starRingEnd ℂ (U x y) / U x y) * a x) * starRingEnd ℂ (f' x x)
                = (f' x x * (f' x x)⁻¹) * a x * starRingEnd ℂ (U x y) -
                    (f' x x * starRingEnd ℂ (f' x x)) * (U x y * (starRingEnd ℂ (U x y) / U x y)) * a x := by ring
            _ = a x * starRingEnd ℂ (U x y) - 1 * starRingEnd ℂ (U x y) * a x := by
                    rw [h1, one_mul, hf'diag_u x, mul_div_cancel₀ _ hUxy0]
            _ = 0 := by ring
      calc
        B * mapRingEquiv conjRingEquiv B
            = (mapRingEquiv conjRingEquiv A * f') * (mapRingEquiv conjRingEquiv (mapRingEquiv conjRingEquiv A) * mapRingEquiv conjRingEquiv f') := by
                simp [B, map_mul]
        _ = mapRingEquiv conjRingEquiv A * (f' * A * mapRingEquiv conjRingEquiv f') := by
                rw [mapRingEquiv_involutive conjRingEquiv Complex.conj_conj]; simp only [mul_assoc]
        _ = mapRingEquiv conjRingEquiv A * A := by rw [hcomm]
        _ = 1 := by
                have := congrArg (mapRingEquiv conjRingEquiv) hA_inv
                rw [map_mul, map_one, mapRingEquiv_involutive conjRingEquiv Complex.conj_conj] at this
                exact this
    exact (isProdConinvolutory_two_iff conjRingEquiv f').mpr ⟨A, B, hA_u, hB_u, hAB⟩
  · intro hcyc
    obtain ⟨U, hU1, _, hnot2⟩ := hasse_cycle_obstruction hcyc
    exact ⟨U, fun x => by rw [hU1 x]; exact norm_one, hnot2⟩

end EigenspaceAndHasse

section BorelAndXTree

/-- For `n ≤ 1`, `B_n(ℂ)_{S¹}` has coninvolution width 1. -/
theorem borel_width_one_of_le_one (n : ℕ) (hn : n ≤ 1) (f : IncidenceAlgebra ℂ (Fin n))
    (hnorm : ∀ i, ‖f i i‖ = 1) :
    IsProdConinvolutory conjRingEquiv f 1 := by
  have hht : ∀ x y z : Fin n, ¬ (x < y ∧ y < z) := fun x y z ⟨h1, h2⟩ => by omega
  refine (height_le_two_trichotomy hht).1.mpr (fun x y _ => by omega) f hnorm

/-- For `n = 2`, `B_2(ℂ)_{S¹}` has coninvolution width ≤ 2. -/
theorem borel_width_two_fin_two (f : IncidenceAlgebra ℂ (Fin 2)) (hnorm : ∀ i, ‖f i i‖ = 1) :
    IsProdConinvolutory conjRingEquiv f 2 := by
  have hht : ∀ x y z : Fin 2, ¬ (x < y ∧ y < z) := fun x y z ⟨h1, h2⟩ => by omega
  have hno : ¬ HasHasseCycle (Fin 2) := by
    rintro ⟨k, hk3, v, hv_inj, _⟩
    have hcard : Fintype.card (Fin k) ≤ Fintype.card (Fin 2) :=
      Fintype.card_le_of_injective v hv_inj
    simp at hcard
    omega
  exact (height_le_two_trichotomy hht).2.1 hno f hnorm

/-- Helper for `Fin 3` entry sums. -/
private lemma fin3_Icc_01 : Finset.Icc (0 : Fin 3) 1 = {0, 1} := by decide
private lemma fin3_Icc_12 : Finset.Icc (1 : Fin 3) 2 = {1, 2} := by decide
private lemma fin3_Icc_02 : Finset.Icc (0 : Fin 3) 2 = {0, 1, 2} := by decide

/-- Helper: explicit 6-equation criterion for `f' * A * conj f' = A` in `IncidenceAlgebra ℂ (Fin 3)`. -/
private lemma fin3_comm_of_eqs (f' A : IncidenceAlgebra ℂ (Fin 3))
    (h00 : f' 0 0 * A 0 0 * starRingEnd ℂ (f' 0 0) = A 0 0)
    (h01 : f' 0 0 * A 0 0 * starRingEnd ℂ (f' 0 1) +
      (f' 0 0 * A 0 1 + f' 0 1 * A 1 1) * starRingEnd ℂ (f' 1 1) = A 0 1)
    (h02 : f' 0 0 * A 0 0 * starRingEnd ℂ (f' 0 2) +
      (f' 0 0 * A 0 1 + f' 0 1 * A 1 1) * starRingEnd ℂ (f' 1 2) +
      (f' 0 0 * A 0 2 + f' 0 1 * A 1 2 + f' 0 2 * A 2 2) * starRingEnd ℂ (f' 2 2) = A 0 2)
    (h11 : f' 1 1 * A 1 1 * starRingEnd ℂ (f' 1 1) = A 1 1)
    (h12 : f' 1 1 * A 1 1 * starRingEnd ℂ (f' 1 2) +
      (f' 1 1 * A 1 2 + f' 1 2 * A 2 2) * starRingEnd ℂ (f' 2 2) = A 1 2)
    (h22 : f' 2 2 * A 2 2 * starRingEnd ℂ (f' 2 2) = A 2 2) :
    f' * A * mapRingEquiv conjRingEquiv f' = A := by
  have h00' : (f' * A * mapRingEquiv conjRingEquiv f') 0 0 = A 0 0 := by
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      mapRingEquiv_apply, conjRingEquiv_apply]
    exact h00
  have h01' : (f' * A * mapRingEquiv conjRingEquiv f') 0 1 = A 0 1 := by
    rw [IncidenceAlgebra.mul_apply, fin3_Icc_01, Finset.sum_pair (by decide),
      IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      IncidenceAlgebra.mul_apply, fin3_Icc_01, Finset.sum_pair (by decide),
      mapRingEquiv_apply, mapRingEquiv_apply, conjRingEquiv_apply, conjRingEquiv_apply]
    exact h01
  have h02' : (f' * A * mapRingEquiv conjRingEquiv f') 0 2 = A 0 2 := by
    rw [IncidenceAlgebra.mul_apply, fin3_Icc_02, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), IncidenceAlgebra.mul_apply, Finset.Icc_self,
      Finset.sum_singleton, IncidenceAlgebra.mul_apply, fin3_Icc_01, Finset.sum_pair (by decide),
      IncidenceAlgebra.mul_apply, fin3_Icc_02, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), mapRingEquiv_apply, mapRingEquiv_apply, mapRingEquiv_apply,
      conjRingEquiv_apply, conjRingEquiv_apply, conjRingEquiv_apply]
    linear_combination h02
  have h11' : (f' * A * mapRingEquiv conjRingEquiv f') 1 1 = A 1 1 := by
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      mapRingEquiv_apply, conjRingEquiv_apply]
    exact h11
  have h12' : (f' * A * mapRingEquiv conjRingEquiv f') 1 2 = A 1 2 := by
    rw [IncidenceAlgebra.mul_apply, fin3_Icc_12, Finset.sum_pair (by decide),
      IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      IncidenceAlgebra.mul_apply, fin3_Icc_12, Finset.sum_pair (by decide),
      mapRingEquiv_apply, mapRingEquiv_apply, conjRingEquiv_apply, conjRingEquiv_apply]
    exact h12
  have h22' : (f' * A * mapRingEquiv conjRingEquiv f') 2 2 = A 2 2 := by
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      mapRingEquiv_apply, conjRingEquiv_apply]
    exact h22
  ext x y hxy
  fin_cases x <;> fin_cases y
  · exact h00'
  · exact h01'
  · exact h02'
  · exfalso; revert hxy; decide
  · exact h11'
  · exact h12'
  · exfalso; revert hxy; decide
  · exfalso; revert hxy; decide
  · exact h22'

/-- Helper: explicit 6-equation criterion for `A * conj A = 1` in `IncidenceAlgebra ℂ (Fin 3)`. -/
private lemma fin3_coninv_of_eqs (A : IncidenceAlgebra ℂ (Fin 3))
    (h00 : A 0 0 * starRingEnd ℂ (A 0 0) = 1)
    (h01 : A 0 0 * starRingEnd ℂ (A 0 1) + A 0 1 * starRingEnd ℂ (A 1 1) = 0)
    (h02 : A 0 0 * starRingEnd ℂ (A 0 2) + A 0 1 * starRingEnd ℂ (A 1 2) + A 0 2 * starRingEnd ℂ (A 2 2) = 0)
    (h11 : A 1 1 * starRingEnd ℂ (A 1 1) = 1)
    (h12 : A 1 1 * starRingEnd ℂ (A 1 2) + A 1 2 * starRingEnd ℂ (A 2 2) = 0)
    (h22 : A 2 2 * starRingEnd ℂ (A 2 2) = 1) :
    IsConinvolutory conjRingEquiv A := by
  rw [IsConinvolutory]
  have h00' : (A * mapRingEquiv conjRingEquiv A) 0 0 = (1 : IncidenceAlgebra ℂ (Fin 3)) 0 0 := by
    simpa [IncidenceAlgebra.mul_apply] using h00
  have h01' : (A * mapRingEquiv conjRingEquiv A) 0 1 = (1 : IncidenceAlgebra ℂ (Fin 3)) 0 1 := by
    rw [IncidenceAlgebra.mul_apply, fin3_Icc_01, Finset.sum_pair (by decide)]
    simpa using h01
  have h02' : (A * mapRingEquiv conjRingEquiv A) 0 2 = (1 : IncidenceAlgebra ℂ (Fin 3)) 0 2 := by
    rw [IncidenceAlgebra.mul_apply, fin3_Icc_02, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simpa [add_assoc] using h02
  have h11' : (A * mapRingEquiv conjRingEquiv A) 1 1 = (1 : IncidenceAlgebra ℂ (Fin 3)) 1 1 := by
    simpa [IncidenceAlgebra.mul_apply] using h11
  have h12' : (A * mapRingEquiv conjRingEquiv A) 1 2 = (1 : IncidenceAlgebra ℂ (Fin 3)) 1 2 := by
    rw [IncidenceAlgebra.mul_apply, fin3_Icc_12, Finset.sum_pair (by decide)]
    simpa using h12
  have h22' : (A * mapRingEquiv conjRingEquiv A) 2 2 = (1 : IncidenceAlgebra ℂ (Fin 3)) 2 2 := by
    simpa [IncidenceAlgebra.mul_apply] using h22
  ext x y hxy
  fin_cases x <;> fin_cases y
  · exact h00'
  · exact h01'
  · exact h02'
  · exfalso; revert hxy; decide
  · exact h11'
  · exact h12'
  · exfalso; revert hxy; decide
  · exfalso; revert hxy; decide
  · exact h22'

/-- Helper for `borel_width_two_fin_three`: block-diagonalized `f'` on `Fin 3` is a product
of 2 coninvolutions. -/
private lemma fin3_two_of_block (f' : IncidenceAlgebra ℂ (Fin 3))
    (hf'norm : ∀ x, ‖f' x x‖ = 1) (hf'block : ∀ x y, f' x y ≠ 0 → f' x x = f' y y) :
    IsProdConinvolutory conjRingEquiv f' 2 := by
  have hf'u : ∀ x, f' x x * starRingEnd ℂ (f' x x) = 1 := fun x => by
    have hmc : f' x x * star (f' x x) = ((‖f' x x‖ : ℂ) ^ 2) := by
      simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (f' x x)
    change f' x x * star (f' x x) = 1
    rw [hmc, hf'norm x]; norm_num
  have hf'0 : ∀ x, f' x x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one (hf'u x)
  let D : IncidenceAlgebra ℂ (Fin 3) := diagElem (fun x => f' x x)
  let Dinv : IncidenceAlgebra ℂ (Fin 3) := diagElem (fun x => (f' x x)⁻¹)
  let U : IncidenceAlgebra ℂ (Fin 3) := Dinv * f'
  have hU1 : ∀ x, U x x = 1 := fun x => by
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton]
    simp [U, Dinv, inv_mul_cancel₀ (hf'0 x)]
  have hU_entry : ∀ x y : Fin 3, U x y = (f' x x)⁻¹ * f' x y := fun x y => by
    rw [IncidenceAlgebra.mul_apply]
    by_cases hle : x ≤ y
    · rw [Finset.sum_eq_single x]
      · simp [Dinv]
      · intro z _ hzx; simp [Dinv, hzx.symm]
      · intro hx; exact (hx (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)).elim
    · change (Dinv * f') x y = (f' x x)⁻¹ * f' x y
      rw [IncidenceAlgebra.mul_apply, Finset.Icc_eq_empty hle, Finset.sum_empty,
        f'.apply_eq_zero_of_not_le hle, mul_zero]
  have hU_block : ∀ x y, U x y ≠ 0 → f' x x = f' y y := fun x y hxy => by
    rw [hU_entry x y] at hxy
    have hf'xy0 : f' x y ≠ 0 := fun h => hxy (by rw [h, mul_zero])
    exact hf'block x y hf'xy0
  have hf'_entry : ∀ x y : Fin 3, f' x y = f' x x * U x y := fun x y => by
    rw [hU_entry x y, mul_inv_cancel_left₀ (hf'0 x)]
  have hfinish : ∀ A : IncidenceAlgebra ℂ (Fin 3),
      IsConinvolutory conjRingEquiv A →
      f' * A * mapRingEquiv conjRingEquiv f' = A →
      IsProdConinvolutory conjRingEquiv f' 2 := fun A hA hcomm => by
    refine (isProdConinvolutory_two_iff conjRingEquiv f').mpr ⟨A, mapRingEquiv conjRingEquiv A * f', hA, ?_, ?_⟩
    · rw [IsConinvolutory]
      calc (mapRingEquiv conjRingEquiv A * f') * mapRingEquiv conjRingEquiv (mapRingEquiv conjRingEquiv A * f')
          = mapRingEquiv conjRingEquiv A * (f' * A * mapRingEquiv conjRingEquiv f') := by
              simp [map_mul, mapRingEquiv_involutive conjRingEquiv Complex.conj_conj, mul_assoc]
      _ = mapRingEquiv conjRingEquiv A * A := by rw [hcomm]
      _ = 1 := by
              have := congrArg (mapRingEquiv conjRingEquiv) hA
              rw [map_mul, map_one, mapRingEquiv_involutive conjRingEquiv Complex.conj_conj] at this
              exact this
    · symm
      calc A * (mapRingEquiv conjRingEquiv A * f')
          = (A * mapRingEquiv conjRingEquiv A) * f' := by rw [mul_assoc]
      _ = f' := by rw [hA, one_mul]
  by_cases h01 : U 0 1 = 0
  · let a2 : ℂ := if U 0 2 = 0 then 1 else -(starRingEnd ℂ (U 0 2) / U 0 2)
    let a1 : ℂ := if U 1 2 = 0 then 1 else -(U 1 2 / starRingEnd ℂ (U 1 2)) * a2
    let a : Fin 3 → ℂ := fun i => if i = 0 then 1 else if i = 1 then a1 else a2
    have ha2_norm : ‖a2‖ = 1 := by
      dsimp only [a2]; split_ifs with h
      · exact norm_one
      · simp only [norm_neg, norm_div, Complex.norm_conj]; exact div_self (norm_ne_zero_iff.mpr h)
    have ha1_norm : ‖a1‖ = 1 := by
      dsimp only [a1]; split_ifs with h
      · exact norm_one
      · simp only [norm_mul, norm_neg, norm_div, Complex.norm_conj, ha2_norm, mul_one]
        exact div_self (norm_ne_zero_iff.mpr h)
    have ha_norm : ∀ i, ‖a i‖ = 1 := fun i => by fin_cases i <;> simp [a, norm_one, ha1_norm, ha2_norm]
    let A := diagElem a
    have hA : IsConinvolutory conjRingEquiv A := isConinvolutory_diagonal conjRingEquiv a (fun i => by
      have hmc : a i * star (a i) = ((‖a i‖ : ℂ) ^ 2) := by
        simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (a i)
      change a i * star (a i) = 1; rw [hmc, ha_norm i]; norm_num)
    apply hfinish A hA
    apply fin3_comm_of_eqs f' A
    · simp only [A, diagElem_apply, ite_true]
      calc f' 0 0 * a 0 * starRingEnd ℂ (f' 0 0) = (f' 0 0 * starRingEnd ℂ (f' 0 0)) * a 0 := by ring
      _ = a 0 := by rw [hf'u 0, one_mul]
    · simp [A, hf'_entry 0 1, h01]
    · simp only [A, diagElem_apply, ite_false, show (0 : Fin 3) ≠ 1 by decide,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        mul_zero, add_zero, zero_add, hf'_entry 0 1, h01, zero_mul]
      by_cases h02 : U 0 2 = 0
      · simp [hf'_entry 0 2, h02]
      · have heq : f' 0 0 = f' 2 2 := hU_block 0 2 h02
        have ha2v : a 2 = -(starRingEnd ℂ (U 0 2) / U 0 2) := by simp [a, a2, h02]
        rw [hf'_entry 0 2, ha2v, ← heq, map_mul]
        calc f' 0 0 * a 0 * (starRingEnd ℂ (f' 0 0) * starRingEnd ℂ (U 0 2)) +
                f' 0 0 * U 0 2 * -(starRingEnd ℂ (U 0 2) / U 0 2) * starRingEnd ℂ (f' 0 0)
            = (f' 0 0 * starRingEnd ℂ (f' 0 0)) *
                (a 0 * starRingEnd ℂ (U 0 2) - U 0 2 * (starRingEnd ℂ (U 0 2) / U 0 2)) := by ring
        _ = 0 := by rw [hf'u 0, one_mul, mul_div_cancel₀ _ h02]; simp [a]
    · simp only [A, diagElem_apply, ite_true]
      calc f' 1 1 * a 1 * starRingEnd ℂ (f' 1 1) = (f' 1 1 * starRingEnd ℂ (f' 1 1)) * a 1 := by ring
      _ = a 1 := by rw [hf'u 1, one_mul]
    · simp only [A, diagElem_apply, ite_true, ite_false, show (1 : Fin 3) ≠ 2 by decide,
        mul_zero, zero_add]
      by_cases h12 : U 1 2 = 0
      · simp [hf'_entry 1 2, h12]
      · have heq : f' 1 1 = f' 2 2 := hU_block 1 2 h12
        have ha1v : a 1 = -(U 1 2 / starRingEnd ℂ (U 1 2)) * a 2 := by simp [a, a1, h12]
        have hstar12 : starRingEnd ℂ (U 1 2) ≠ 0 := fun h =>
          h12 (conjRingEquiv.injective (h.trans (map_zero conjRingEquiv).symm))
        rw [hf'_entry 1 2, ha1v, ← heq, map_mul]
        calc f' 1 1 * (-(U 1 2 / starRingEnd ℂ (U 1 2)) * a 2) *
                  (starRingEnd ℂ (f' 1 1) * starRingEnd ℂ (U 1 2)) +
                f' 1 1 * U 1 2 * a 2 * starRingEnd ℂ (f' 1 1)
            = (f' 1 1 * starRingEnd ℂ (f' 1 1)) *
                (-(U 1 2 / starRingEnd ℂ (U 1 2) * starRingEnd ℂ (U 1 2)) * a 2 + U 1 2 * a 2) := by ring
        _ = 0 := by rw [hf'u 1, one_mul, div_mul_cancel₀ _ hstar12]; ring
    · simp only [A, diagElem_apply, ite_true]
      calc f' 2 2 * a 2 * starRingEnd ℂ (f' 2 2) = (f' 2 2 * starRingEnd ℂ (f' 2 2)) * a 2 := by ring
      _ = a 2 := by rw [hf'u 2, one_mul]
  · by_cases h12 : U 1 2 = 0
    · let a1 : ℂ := -(starRingEnd ℂ (U 0 1) / U 0 1)
      let a2 : ℂ := if U 0 2 = 0 then 1 else -(starRingEnd ℂ (U 0 2) / U 0 2)
      let a : Fin 3 → ℂ := fun i => if i = 0 then 1 else if i = 1 then a1 else a2
      have ha1_norm : ‖a1‖ = 1 := by
        dsimp only [a1]; simp only [norm_neg, norm_div, Complex.norm_conj]
        exact div_self (norm_ne_zero_iff.mpr h01)
      have ha2_norm : ‖a2‖ = 1 := by
        dsimp only [a2]; split_ifs with h
        · exact norm_one
        · simp only [norm_neg, norm_div, Complex.norm_conj]; exact div_self (norm_ne_zero_iff.mpr h)
      have ha_norm : ∀ i, ‖a i‖ = 1 := fun i => by fin_cases i <;> simp [a, norm_one, ha1_norm, ha2_norm]
      let A := diagElem a
      have hA : IsConinvolutory conjRingEquiv A := isConinvolutory_diagonal conjRingEquiv a (fun i => by
        have hmc : a i * star (a i) = ((‖a i‖ : ℂ) ^ 2) := by
          simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (a i)
        change a i * star (a i) = 1; rw [hmc, ha_norm i]; norm_num)
      apply hfinish A hA
      apply fin3_comm_of_eqs f' A
      · simp only [A, diagElem_apply, ite_true]
        change f' 0 0 * 1 * starRingEnd ℂ (f' 0 0) = 1
        rw [mul_one, hf'u 0]
      · have hA00 : A 0 0 = 1 := by
          change (if (0 : Fin 3) = 0 then a 0 else 0) = 1
          rw [if_pos rfl]
          exact if_pos rfl
        have hA01 : A 0 1 = 0 := by
          change (if (0 : Fin 3) = 1 then a 0 else 0) = 0
          exact if_neg (by decide)
        have hA11 : A 1 1 = -(starRingEnd ℂ (U 0 1) / U 0 1) := by
          change (if (1 : Fin 3) = 1 then a 1 else 0) = _
          rw [if_pos rfl]
          change (if (1 : Fin 3) = 0 then 1 else if (1 : Fin 3) = 1 then a1 else a2) = _
          rw [if_neg (by decide), if_pos rfl]
        have heq : f' 0 0 = f' 1 1 := hU_block 0 1 h01
        rw [hA00, hA01, hA11, mul_zero, zero_add, hf'_entry 0 1, ← heq, map_mul]
        calc f' 0 0 * 1 * (starRingEnd ℂ (f' 0 0) * starRingEnd ℂ (U 0 1)) +
                f' 0 0 * U 0 1 * -(starRingEnd ℂ (U 0 1) / U 0 1) * starRingEnd ℂ (f' 0 0)
            = (f' 0 0 * starRingEnd ℂ (f' 0 0)) *
                (starRingEnd ℂ (U 0 1) - U 0 1 * (starRingEnd ℂ (U 0 1) / U 0 1)) := by ring
        _ = 0 := by rw [hf'u 0, one_mul, mul_div_cancel₀ _ h01, sub_self]
      · have hA00 : A 0 0 = 1 := by
          change (if (0 : Fin 3) = 0 then a 0 else 0) = 1
          rw [if_pos rfl]
          exact if_pos rfl
        have hA01 : A 0 1 = 0 := by
          change (if (0 : Fin 3) = 1 then a 0 else 0) = 0
          exact if_neg (by decide)
        have hA02 : A 0 2 = 0 := by
          change (if (0 : Fin 3) = 2 then a 0 else 0) = 0
          exact if_neg (by decide)
        have hA12 : A 1 2 = 0 := by
          change (if (1 : Fin 3) = 2 then a 1 else 0) = 0
          exact if_neg (by decide)
        have hA22 : A 2 2 = a2 := by
          change (if (2 : Fin 3) = 2 then a 2 else 0) = a2
          rw [if_pos rfl]
          change (if (2 : Fin 3) = 0 then 1 else if (2 : Fin 3) = 1 then a1 else a2) = a2
          rw [if_neg (by decide), if_neg (by decide)]
        rw [hA00, hA01, hA02, hA12, hA22, hf'_entry 1 2, h12, mul_zero]
        simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero]
        by_cases h02 : U 0 2 = 0
        · simp [hf'_entry 0 2, h02]
        · have heq : f' 0 0 = f' 2 2 := hU_block 0 2 h02
          have ha2v : a2 = -(starRingEnd ℂ (U 0 2) / U 0 2) := by
            change (if U 0 2 = 0 then 1 else -(starRingEnd ℂ (U 0 2) / U 0 2)) = _
            exact if_neg h02
          rw [ha2v, hf'_entry 0 2, ← heq, map_mul]
          calc f' 0 0 * 1 * (starRingEnd ℂ (f' 0 0) * starRingEnd ℂ (U 0 2)) +
                  f' 0 0 * U 0 2 * -(starRingEnd ℂ (U 0 2) / U 0 2) * starRingEnd ℂ (f' 0 0)
              = (f' 0 0 * starRingEnd ℂ (f' 0 0)) *
                  (starRingEnd ℂ (U 0 2) - U 0 2 * (starRingEnd ℂ (U 0 2) / U 0 2)) := by ring
          _ = 0 := by rw [hf'u 0, one_mul, mul_div_cancel₀ _ h02, sub_self]
      · simp only [A, diagElem_apply, ite_true]
        calc f' 1 1 * a 1 * starRingEnd ℂ (f' 1 1) = (f' 1 1 * starRingEnd ℂ (f' 1 1)) * a 1 := by ring
        _ = a 1 := by rw [hf'u 1, one_mul]
      · simp [A, hf'_entry 1 2, h12]
      · simp only [A, diagElem_apply, ite_true]
        calc f' 2 2 * a 2 * starRingEnd ℂ (f' 2 2) = (f' 2 2 * starRingEnd ℂ (f' 2 2)) * a 2 := by ring
        _ = a 2 := by rw [hf'u 2, one_mul]
    · have heq01 : f' 0 0 = f' 1 1 := hU_block 0 1 h01
      have heq12 : f' 1 1 = f' 2 2 := hU_block 1 2 h12
      let u := U 0 1
      let v := U 1 2
      let w := U 0 2
      let a1 : ℂ := -(starRingEnd ℂ u / u)
      let a2 : ℂ := (starRingEnd ℂ u / u) * (starRingEnd ℂ v / v)
      let α12 : ℂ := -(starRingEnd ℂ w - starRingEnd ℂ u * starRingEnd ℂ v + w * a2) / u
      let A : IncidenceAlgebra ℂ (Fin 3) :=
        ⟨fun i j =>
          if i = j then (if i = 0 then 1 else if i = 1 then a1 else a2)
          else if i = 1 ∧ j = 2 then α12 else 0,
         fun i j hij => by
           have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
           have hnot : ¬(i = 1 ∧ j = 2) := by rintro ⟨rfl, rfl⟩; exact hij (by decide)
           simp [hne, hnot]⟩
      have hu : u ≠ 0 := h01
      have hv : v ≠ 0 := h12
      have hstar_u : starRingEnd ℂ u ≠ 0 := fun h =>
        hu (conjRingEquiv.injective (h.trans (map_zero conjRingEquiv).symm))
      have hstar_v : starRingEnd ℂ v ≠ 0 := fun h =>
        hv (conjRingEquiv.injective (h.trans (map_zero conjRingEquiv).symm))
      have hA00 : A 0 0 = 1 := by
        change (if (0 : Fin 3) = 0 then (if (0 : Fin 3) = 0 then 1 else if (0 : Fin 3) = 1 then a1 else a2)
          else if (0 : Fin 3) = 1 ∧ (0 : Fin 3) = 2 then α12 else 0) = 1
        rw [if_pos rfl, if_pos rfl]
      have hA01 : A 0 1 = 0 := by
        change (if (0 : Fin 3) = 1 then (if (0 : Fin 3) = 0 then 1 else if (0 : Fin 3) = 1 then a1 else a2)
          else if (0 : Fin 3) = 1 ∧ (1 : Fin 3) = 2 then α12 else 0) = 0
        rw [if_neg (by decide), if_neg (by decide)]
      have hA02 : A 0 2 = 0 := by
        change (if (0 : Fin 3) = 2 then (if (0 : Fin 3) = 0 then 1 else if (0 : Fin 3) = 1 then a1 else a2)
          else if (0 : Fin 3) = 1 ∧ (2 : Fin 3) = 2 then α12 else 0) = 0
        rw [if_neg (by decide), if_neg (by decide)]
      have hA11 : A 1 1 = a1 := by
        change (if (1 : Fin 3) = 1 then (if (1 : Fin 3) = 0 then 1 else if (1 : Fin 3) = 1 then a1 else a2)
          else if (1 : Fin 3) = 1 ∧ (1 : Fin 3) = 2 then α12 else 0) = a1
        rw [if_pos rfl, if_neg (by decide), if_pos rfl]
      have hA12 : A 1 2 = α12 := by
        change (if (1 : Fin 3) = 2 then (if (1 : Fin 3) = 0 then 1 else if (1 : Fin 3) = 1 then a1 else a2)
          else if (1 : Fin 3) = 1 ∧ (2 : Fin 3) = 2 then α12 else 0) = α12
        rw [if_neg (by decide), if_pos (by decide)]
      have hA22 : A 2 2 = a2 := by
        change (if (2 : Fin 3) = 2 then (if (2 : Fin 3) = 0 then 1 else if (2 : Fin 3) = 1 then a1 else a2)
          else if (2 : Fin 3) = 1 ∧ (2 : Fin 3) = 2 then α12 else 0) = a2
        rw [if_pos rfl, if_neg (by decide), if_neg (by decide)]
      have hA : IsConinvolutory conjRingEquiv A := by
        apply fin3_coninv_of_eqs A
        · rw [hA00]; simp
        · rw [hA00, hA01]; simp
        · rw [hA00, hA01, hA02]; simp
        · rw [hA11]
          simp only [a1, map_neg, map_div₀, Complex.conj_conj]
          field_simp [hu, hstar_u]
        · rw [hA11, hA12, hA22]
          simp only [a1, a2, α12, map_neg, map_div₀, map_sub, map_add, map_mul, Complex.conj_conj]
          field_simp [hu, hv, hstar_u, hstar_v]
          ring
        · rw [hA22]
          simp only [a2, map_mul, map_div₀, Complex.conj_conj]
          field_simp [hu, hv, hstar_u, hstar_v]
      apply hfinish A hA
      apply fin3_comm_of_eqs f' A
      · rw [hA00]; simp [hf'u 0]
      · rw [hA00, hA01, hA11, mul_zero, zero_add, hf'_entry 0 1]
        change f' 0 0 * 1 * starRingEnd ℂ (f' 0 0 * u) + f' 0 0 * u * a1 * starRingEnd ℂ (f' 1 1) = 0
        rw [← heq01, map_mul]
        have h1 : f' 0 0 * 1 * (starRingEnd ℂ (f' 0 0) * starRingEnd ℂ u) +
            f' 0 0 * u * a1 * starRingEnd ℂ (f' 0 0) =
            (f' 0 0 * starRingEnd ℂ (f' 0 0)) * (starRingEnd ℂ u + u * a1) := by ring
        rw [h1, hf'u 0, one_mul]
        simp [a1, mul_div_cancel₀ _ hu]
      · rw [hA00, hA01, hA02, hA11, hA12, hA22, hf'_entry 0 1, hf'_entry 1 2, hf'_entry 0 2]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        change f' 0 0 * 1 * starRingEnd ℂ (f' 0 0 * w) +
            f' 0 0 * u * a1 * starRingEnd ℂ (f' 1 1 * v) +
            (f' 0 0 * u * α12 + f' 0 0 * w * a2) * starRingEnd ℂ (f' 2 2) = 0
        rw [← heq12, ← heq01, map_mul, map_mul]
        have h1 : f' 0 0 * 1 * (starRingEnd ℂ (f' 0 0) * starRingEnd ℂ w) +
            f' 0 0 * u * a1 * (starRingEnd ℂ (f' 0 0) * starRingEnd ℂ v) +
            (f' 0 0 * u * α12 + f' 0 0 * w * a2) * starRingEnd ℂ (f' 0 0) =
            (f' 0 0 * starRingEnd ℂ (f' 0 0)) *
              (starRingEnd ℂ w + u * a1 * starRingEnd ℂ v + u * α12 + w * a2) := by ring
        rw [h1, hf'u 0, one_mul]
        dsimp only [a1, α12]
        field_simp [hu]
        ring
      · rw [hA11]
        calc f' 1 1 * a1 * starRingEnd ℂ (f' 1 1) = (f' 1 1 * starRingEnd ℂ (f' 1 1)) * a1 := by ring
        _ = a1 := by rw [hf'u 1, one_mul]
      · rw [hA11, hA12, hA22, hf'_entry 1 2]
        change f' 1 1 * a1 * starRingEnd ℂ (f' 1 1 * v) +
            (f' 1 1 * α12 + f' 1 1 * v * a2) * starRingEnd ℂ (f' 2 2) = α12
        rw [← heq12, map_mul]
        have h1 : f' 1 1 * a1 * (starRingEnd ℂ (f' 1 1) * starRingEnd ℂ v) +
            (f' 1 1 * α12 + f' 1 1 * v * a2) * starRingEnd ℂ (f' 1 1) =
            (f' 1 1 * starRingEnd ℂ (f' 1 1)) * (a1 * starRingEnd ℂ v + v * a2 + α12) := by ring
        rw [h1, hf'u 1, one_mul]
        dsimp only [a1, a2]
        field_simp [hu, hv]
        ring
      · rw [hA22]
        calc f' 2 2 * a2 * starRingEnd ℂ (f' 2 2) = (f' 2 2 * starRingEnd ℂ (f' 2 2)) * a2 := by ring
        _ = a2 := by rw [hf'u 2, one_mul]

/-- For `n = 3`, `B_3(ℂ)_{S¹}` has coninvolution width ≤ 2. -/
theorem borel_width_two_fin_three (f : IncidenceAlgebra ℂ (Fin 3)) (hnorm : ∀ i, ‖f i i‖ = 1) :
    IsProdConinvolutory conjRingEquiv f 2 := by
  obtain ⟨Q, f', hf_eq, hf'diag, hf'block⟩ := exists_conj_eigenspace_block_diag f
  rw [hf_eq]
  apply isProdConinvolutory_two_conj conjRingEquiv Complex.conj_conj Q
  exact fin3_two_of_block f' (fun x => by rw [hf'diag x]; exact hnorm x)
    (fun x y hxy => by rw [hf'diag x, hf'diag y]; exact hf'block x y hxy)

/-- Dimension phase transition for `n ≥ 6`: `B_n(ℂ)_{S¹}` has coninvolution width 3,
witnessed by the explicit unipotent `U = I + iE₀₁ + E₀₂ + E₁₃ + E₂₃ + E₂₄ + E₄₅ ⊕ I_{n-6}`. -/
def borelCounterexample (n : ℕ) : IncidenceAlgebra ℂ (Fin n) :=
  ⟨fun i j =>
    if i = j then 1
    else if i.1 = 0 ∧ j.1 = 1 then Complex.I
    else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 2 ∧ j.1 = 3) ∨
            (i.1 = 2 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 5) then 1
    else 0,
   fun i j hij => by
     have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
     have hlt : ¬(i.1 < j.1) := fun h => hij (Fin.le_def.mpr h.le)
     simp only [hne, ite_false]
     split_ifs with h1 h2
     · exact (hlt (by omega)).elim
     · rcases h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
         exact (hlt (by omega)).elim
     · rfl⟩

theorem borel_width_three_ge_six (n : ℕ) (hn : 6 ≤ n) :
    (∀ i, borelCounterexample n i i = 1) ∧
    (¬ ∃ A : (IncidenceAlgebra ℂ (Fin n))ˣ,
      borelCounterexample n * A.1 * mapRingEquiv conjRingEquiv (borelCounterexample n) = A.1) ∧
    ¬ IsProdConinvolutory conjRingEquiv (borelCounterexample n) 2 ∧
    IsProdConinvolutory conjRingEquiv (borelCounterexample n) 3 := by
  let U := borelCounterexample n
  have hU1 : ∀ i, U i i = 1 := fun i => if_pos rfl
  have hnot : ¬ ∃ A : (IncidenceAlgebra ℂ (Fin n))ˣ,
      U * A.1 * mapRingEquiv conjRingEquiv U = A.1 := by
    rintro ⟨A, hEq⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    let i4 : Fin n := ⟨4, by omega⟩
    let i5 : Fin n := ⟨5, by omega⟩
    have hentry : ∀ x y : Fin n,
        ∑ p ∈ Finset.Icc x y, ∑ q ∈ Finset.Icc x p,
          U x q * A.1 q p * starRingEnd ℂ (U p y) = A.1 x y := by
      intro x y
      have h := congrArg (fun g : IncidenceAlgebra ℂ (Fin n) => g x y) hEq
      rw [IncidenceAlgebra.mul_apply] at h
      simp_rw [IncidenceAlgebra.mul_apply, Finset.sum_mul, mapRingEquiv_apply, conjRingEquiv_apply] at h
      exact h
    have hIcc01 : Finset.Icc i0 i1 = {i0, i1} := by
      ext z; simp [i0, i1, Fin.ext_iff, Fin.le_def]; omega
    have hIcc23 : Finset.Icc i2 i3 = {i2, i3} := by
      ext z; simp [i2, i3, Fin.ext_iff, Fin.le_def]; omega
    have hIcc02 : Finset.Icc i0 i2 = {i0, i1, i2} := by
      ext z; simp [i0, i1, i2, Fin.ext_iff, Fin.le_def]; omega
    have hIcc13 : Finset.Icc i1 i3 = {i1, i2, i3} := by
      ext z; simp [i1, i2, i3, Fin.ext_iff, Fin.le_def]; omega
    have hIcc35 : Finset.Icc i3 i5 = {i3, i4, i5} := by
      ext z; simp [i3, i4, i5, Fin.ext_iff, Fin.le_def]; omega
    have hIcc14 : Finset.Icc i1 i4 = {i1, i2, i3, i4} := by
      ext z; simp [i1, i2, i3, i4, Fin.ext_iff, Fin.le_def]; omega
    have hIcc33 : Finset.Icc i3 i3 = {i3} := Finset.Icc_self i3
    have hIcc34 : Finset.Icc i3 i4 = {i3, i4} := by
      ext z; simp [i3, i4, Fin.ext_iff, Fin.le_def]; omega
    have hIcc11 : Finset.Icc i1 i1 = {i1} := Finset.Icc_self i1
    have hIcc12 : Finset.Icc i1 i2 = {i1, i2} := by
      ext z; simp [i1, i2, Fin.ext_iff, Fin.le_def]; omega
    have hIcc00 : Finset.Icc i0 i0 = {i0} := Finset.Icc_self i0
    have hIcc22 : Finset.Icc i2 i2 = {i2} := Finset.Icc_self i2
    -- Evaluate `U` entries at `i0..i5`
    have hUval : U i0 i0 = 1 ∧ U i1 i1 = 1 ∧ U i2 i2 = 1 ∧ U i3 i3 = 1 ∧ U i4 i4 = 1 ∧ U i5 i5 = 1 ∧
        U i0 i1 = Complex.I ∧ U i0 i2 = 1 ∧ U i1 i3 = 1 ∧ U i2 i3 = 1 ∧ U i2 i4 = 1 ∧ U i4 i5 = 1 ∧
        U i0 i3 = 0 ∧ U i0 i4 = 0 ∧ U i0 i5 = 0 ∧ U i1 i2 = 0 ∧ U i1 i4 = 0 ∧ U i1 i5 = 0 ∧
        U i2 i5 = 0 ∧ U i3 i4 = 0 ∧ U i3 i5 = 0 := by
      refine ⟨hU1 _, hU1 _, hU1 _, hU1 _, hU1 _, hU1 _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [U, borelCounterexample, i0, i1, i2, i3, i4, i5, Fin.ext_iff]
    -- 1. `(3, 5)` -> `A i3 i4 = 0`
    have h35 := hentry i3 i5
    rw [hIcc35, Finset.sum_insert (by simp [i3, i4, i5, Fin.ext_iff]),
      Finset.sum_pair (by simp [i4, i5, Fin.ext_iff]),
      hIcc33, hIcc34, hIcc35, Finset.sum_singleton,
      Finset.sum_pair (by simp [i3, i4, Fin.ext_iff]),
      Finset.sum_insert (by simp [i3, i4, i5, Fin.ext_iff]),
      Finset.sum_pair (by simp [i4, i5, Fin.ext_iff])] at h35
    simp only [hUval, map_zero, map_one, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add] at h35
    have hA34 : A.1 i3 i4 = 0 := by linear_combination h35
    -- 2. `(1, 4)` -> `A i1 i2 + A i3 i4 = 0` -> `A i1 i2 = 0`
    have h14 := hentry i1 i4
    rw [hIcc14, Finset.sum_insert (by simp [i1, i2, i3, i4, Fin.ext_iff]),
      Finset.sum_insert (by simp [i2, i3, i4, Fin.ext_iff]),
      Finset.sum_pair (by simp [i3, i4, Fin.ext_iff]),
      hIcc11, hIcc12, hIcc13, hIcc14, Finset.sum_singleton,
      Finset.sum_pair (by simp [i1, i2, Fin.ext_iff]),
      Finset.sum_insert (by simp [i1, i2, i3, Fin.ext_iff]),
      Finset.sum_pair (by simp [i2, i3, Fin.ext_iff]),
      Finset.sum_insert (by simp [i1, i2, i3, i4, Fin.ext_iff]),
      Finset.sum_insert (by simp [i2, i3, i4, Fin.ext_iff]),
      Finset.sum_pair (by simp [i3, i4, Fin.ext_iff])] at h14
    simp only [hUval, hA34, map_zero, map_one, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add] at h14
    have hA12 : A.1 i1 i2 = 0 := by linear_combination h14
    -- 3. `(0, 1)` -> `A i1 i1 = A i0 i0`
    have h01 := hentry i0 i1
    rw [hIcc01, Finset.sum_pair (by simp [i0, i1, Fin.ext_iff]),
      hIcc00, hIcc01, Finset.sum_singleton, Finset.sum_pair (by simp [i0, i1, Fin.ext_iff])] at h01
    simp only [hUval, Complex.conj_I, map_one, one_mul, mul_one] at h01
    have hA11 : A.1 i1 i1 = A.1 i0 i0 := by
      have hdiff : Complex.I * (A.1 i1 i1 - A.1 i0 i0) = 0 := by linear_combination h01
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left Complex.I_ne_zero)
    -- 4. `(2, 3)` -> `A i3 i3 = - A i2 i2`
    have h23 := hentry i2 i3
    rw [hIcc23, Finset.sum_pair (by simp [i2, i3, Fin.ext_iff]),
      hIcc22, hIcc23, Finset.sum_singleton, Finset.sum_pair (by simp [i2, i3, Fin.ext_iff])] at h23
    simp only [hUval, map_one, one_mul, mul_one] at h23
    have hA33 : A.1 i3 i3 = -A.1 i2 i2 := by linear_combination h23
    -- 5. `(0, 2)` -> `A i0 i0 + A i2 i2 = 0`
    have h02 := hentry i0 i2
    rw [hIcc02, Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
      Finset.sum_pair (by simp [i1, i2, Fin.ext_iff]),
      hIcc00, hIcc01, hIcc02, Finset.sum_singleton,
      Finset.sum_pair (by simp [i0, i1, Fin.ext_iff]),
      Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
      Finset.sum_pair (by simp [i1, i2, Fin.ext_iff])] at h02
    simp only [hUval, hA12, map_zero, map_one, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add] at h02
    -- 6. `(1, 3)` -> `A i1 i1 + A i3 i3 = 0`
    have h13 := hentry i1 i3
    rw [hIcc13, Finset.sum_insert (by simp [i1, i2, i3, Fin.ext_iff]),
      Finset.sum_pair (by simp [i2, i3, Fin.ext_iff]),
      hIcc11, hIcc12, hIcc13, Finset.sum_singleton,
      Finset.sum_pair (by simp [i1, i2, Fin.ext_iff]),
      Finset.sum_insert (by simp [i1, i2, i3, Fin.ext_iff]),
      Finset.sum_pair (by simp [i2, i3, Fin.ext_iff])] at h13
    simp only [hUval, hA12, map_zero, map_one, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add] at h13
    rw [hA11, hA33] at h13
    have hA00 : A.1 i0 i0 ≠ 0 := (isUnit_iff_diag_ne_zero A.1).mp A.isUnit i0
    have h2 : 2 * A.1 i0 i0 = 0 := by linear_combination h02 + h13
    exact hA00 ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  refine ⟨hU1, hnot, fun h2 => hnot (exists_unit_conj_eq_of_isProdConinvolutory_two U h2), ?_⟩
  exact (isProdConinvolutory_three_iff_complex U).mpr (fun i => by rw [hU1 i]; exact norm_one)

/-- The 5-point X-tree poset `0, 1 < 2 < 3, 4` (height 3, acyclic Hasse graph). -/
@[ext]
structure XTree where
  val : Fin 5
  deriving DecidableEq

instance : Fintype XTree :=
  Fintype.ofEquiv (Fin 5) ⟨XTree.mk, XTree.val, fun _ => rfl, fun _ => rfl⟩

instance : PartialOrder XTree where
  le x y := x = y ∨ x.val = 2 ∧ (y.val = 3 ∨ y.val = 4) ∨
    (x.val = 0 ∨ x.val = 1) ∧ (y.val = 2 ∨ y.val = 3 ∨ y.val = 4)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hzy := by
    rcases hxy with rfl | ⟨hx2, hy⟩ | ⟨hx, hy⟩ <;>
    rcases hzy with rfl | ⟨hy2, hz⟩ | ⟨hy', hz⟩ <;>
    simp_all <;> omega
  le_antisymm x y hxy hyx := by
    ext
    rcases hxy with hxy | ⟨hx2, hy⟩ | ⟨hx, hy⟩ <;>
    rcases hyx with hyx | ⟨hy2, hx'⟩ | ⟨hy', hx'⟩ <;>
    first | simp [hxy] | simp [hyx] | omega

instance : DecidableLE XTree := fun x y => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidableLT XTree := fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬y ≤ x))
instance : LocallyFiniteOrder XTree := Fintype.toLocallyFiniteOrder

/-- `XTree` has an acyclic Hasse graph (`¬ HasHasseCycle XTree`), yet admits a real `{0,1}`-valued
unipotent `U_X` that is not a product of 2 coninvolutions (showing acyclicity is no longer
sufficient in height 3). -/
theorem x_tree_counterexample :
    ¬ HasHasseCycle XTree ∧
    ∃ U : IncidenceAlgebra ℂ XTree, (∀ x, U x x = 1) ∧
      ¬ IsProdConinvolutory conjRingEquiv U 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk3, v, hv_inj, hv_adj⟩
    have hcov_two : ∀ x y : XTree, HasseAdj x y → x.val = 2 ∨ y.val = 2 := by
      intro x y h
      rcases h with ⟨hlt, hno⟩ | ⟨hlt, hno⟩
      · by_contra h2
        push Not at h2
        obtain ⟨hx2_ne, hy2_ne⟩ := h2
        have hle : x ≤ y := hlt.le
        rcases hle with hxy | ⟨hx2, _⟩ | ⟨hx, hy⟩
        · exact lt_irrefl _ (hxy ▸ hlt)
        · exact hx2_ne hx2
        · rcases hy with hy2 | hy34
          · exact hy2_ne hy2
          · refine hno ⟨2⟩ ⟨?_, ?_⟩
            · refine ⟨Or.inr (Or.inr ⟨hx, Or.inl rfl⟩), fun h => ?_⟩
              rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
              · exact hx2_ne (congrArg XTree.val h).symm
              · omega
              · rcases h with h0 | h1 <;> [exact absurd h0 (by decide); exact absurd h1 (by decide)]
            · refine ⟨Or.inr (Or.inl ⟨rfl, hy34⟩), fun h => ?_⟩
              rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
              · exact hy2_ne (congrArg XTree.val h)
              · rcases h with h3 | h4 <;> [exact absurd h3 (by decide); exact absurd h4 (by decide)]
              · rcases h with h0 | h1 <;> omega
      · by_contra h2
        push Not at h2
        obtain ⟨hx2_ne, hy2_ne⟩ := h2
        have hle : y ≤ x := hlt.le
        rcases hle with hyx | ⟨hy2, _⟩ | ⟨hy, hx⟩
        · exact lt_irrefl _ (hyx ▸ hlt)
        · exact hy2_ne hy2
        · rcases hx with hx2 | hx34
          · exact hx2_ne hx2
          · refine hno ⟨2⟩ ⟨?_, ?_⟩
            · refine ⟨Or.inr (Or.inr ⟨hy, Or.inl rfl⟩), fun h => ?_⟩
              rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
              · exact hy2_ne (congrArg XTree.val h).symm
              · omega
              · rcases h with h0 | h1 <;> [exact absurd h0 (by decide); exact absurd h1 (by decide)]
            · refine ⟨Or.inr (Or.inl ⟨rfl, hx34⟩), fun h => ?_⟩
              rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
              · exact hx2_ne (congrArg XTree.val h)
              · rcases h with h3 | h4 <;> [exact absurd h3 (by decide); exact absurd h4 (by decide)]
              · rcases h with h0 | h1 <;> omega
    have h0 : (v ⟨0, by omega⟩).val = 2 ∨ (v ⟨1, by omega⟩).val = 2 := by
      simpa [Nat.mod_eq_of_lt (by omega : 1 < k)] using hcov_two _ _ (hv_adj ⟨0, by omega⟩)
    have h1 : (v ⟨1, by omega⟩).val = 2 ∨ (v ⟨2, by omega⟩).val = 2 := by
      simpa [Nat.mod_eq_of_lt (by omega : 2 < k)] using hcov_two _ _ (hv_adj ⟨1, by omega⟩)
    have hne02 : v ⟨0, by omega⟩ ≠ v ⟨2, by omega⟩ :=
      hv_inj.ne (by simp [Fin.ext_iff])
    rcases h0 with hv0 | hv1
    · rcases h1 with hv1 | hv2
      · exact hv_inj.ne (by simp [Fin.ext_iff]) (XTree.ext (hv0.trans hv1.symm))
      · exact hne02 (XTree.ext (hv0.trans hv2.symm))
    · by_cases hk3eq : k = 3
      · subst hk3eq
        have h2 : (v ⟨2, by omega⟩).val = 2 ∨ (v ⟨0, by omega⟩).val = 2 := by
          simpa using hcov_two _ _ (hv_adj ⟨2, by omega⟩)
        rcases h2 with hv2 | hv0
        · exact hv_inj.ne (by simp [Fin.ext_iff]) (XTree.ext (hv1.trans hv2.symm))
        · exact hv_inj.ne (by simp [Fin.ext_iff]) (XTree.ext (hv1.trans hv0.symm))
      · have h2 : (v ⟨2, by omega⟩).val = 2 ∨ (v ⟨3, by omega⟩).val = 2 := by
          simpa [Nat.mod_eq_of_lt (by omega : 3 < k)] using hcov_two _ _ (hv_adj ⟨2, by omega⟩)
        rcases h2 with hv2 | hv3
        · exact hv_inj.ne (by simp [Fin.ext_iff]) (XTree.ext (hv1.trans hv2.symm))
        · exact hv_inj.ne (by simp [Fin.ext_iff]) (XTree.ext (hv1.trans hv3.symm))
  · let U : IncidenceAlgebra ℂ XTree :=
      ⟨fun x y =>
        if x = y then 1
        else if (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 2) ∨
                (x.val = 2 ∧ y.val = 3) ∨ (x.val = 2 ∧ y.val = 4) ∨
                (x.val = 0 ∧ y.val = 3) ∨ (x.val = 1 ∧ y.val = 4) then 1
        else 0,
       fun x y hxy => by
         have hne : x ≠ y := fun h => hxy (h ▸ le_rfl)
         have hnot : ¬((x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 2) ∨
                (x.val = 2 ∧ y.val = 3) ∨ (x.val = 2 ∧ y.val = 4) ∨
                (x.val = 0 ∧ y.val = 3) ∨ (x.val = 1 ∧ y.val = 4)) := by
           rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
             apply hxy <;> simp [LE.le, h1, h2]
         simp [hne, hnot]⟩
    refine ⟨U, fun x => if_pos rfl, fun h2 => ?_⟩
    obtain ⟨A, hEq⟩ := exists_unit_conj_eq_of_isProdConinvolutory_two U h2
    have hentry : ∀ x y : XTree,
        ∑ p ∈ Finset.Icc x y, ∑ q ∈ Finset.Icc x p,
          U x q * A.1 q p * starRingEnd ℂ (U p y) = A.1 x y := fun x y => by
      have h := congrArg (fun g : IncidenceAlgebra ℂ XTree => g x y) hEq
      rw [IncidenceAlgebra.mul_apply] at h
      simp_rw [IncidenceAlgebra.mul_apply, Finset.sum_mul, mapRingEquiv_apply, conjRingEquiv_apply] at h
      exact h
    let x0 : XTree := ⟨0⟩
    let x1 : XTree := ⟨1⟩
    let x2 : XTree := ⟨2⟩
    let x3 : XTree := ⟨3⟩
    let x4 : XTree := ⟨4⟩
    have h02 := hentry x0 x2
    have h12 := hentry x1 x2
    have h23 := hentry x2 x3
    have h24 := hentry x2 x4
    have h03 := hentry x0 x3
    have h04 := hentry x0 x4
    have h13 := hentry x1 x3
    have h14 := hentry x1 x4
    have hI02 : Finset.Icc x0 x2 = {x0, x2} := by
      ext ⟨z⟩; simp [x0, x2, LE.le]; fin_cases z <;> simp
    have hI12 : Finset.Icc x1 x2 = {x1, x2} := by
      ext ⟨z⟩; simp [x1, x2, LE.le]; fin_cases z <;> simp
    have hI23 : Finset.Icc x2 x3 = {x2, x3} := by
      ext ⟨z⟩; simp [x2, x3, LE.le]; fin_cases z <;> simp
    have hI24 : Finset.Icc x2 x4 = {x2, x4} := by
      ext ⟨z⟩; simp [x2, x4, LE.le]; fin_cases z <;> simp
    have hI03 : Finset.Icc x0 x3 = {x0, x2, x3} := by
      ext ⟨z⟩; simp [x0, x2, x3, LE.le]; fin_cases z <;> simp
    have hI04 : Finset.Icc x0 x4 = {x0, x2, x4} := by
      ext ⟨z⟩; simp [x0, x2, x4, LE.le]; fin_cases z <;> simp
    have hI13 : Finset.Icc x1 x3 = {x1, x2, x3} := by
      ext ⟨z⟩; simp [x1, x2, x3, LE.le]; fin_cases z <;> simp
    have hI14 : Finset.Icc x1 x4 = {x1, x2, x4} := by
      ext ⟨z⟩; simp [x1, x2, x4, LE.le]; fin_cases z <;> simp
    have hI00 : Finset.Icc x0 x0 = {x0} := Finset.Icc_self x0
    have hI11 : Finset.Icc x1 x1 = {x1} := Finset.Icc_self x1
    have hI22 : Finset.Icc x2 x2 = {x2} := Finset.Icc_self x2
    rw [hI02, Finset.sum_pair (by decide), hI00, hI02, Finset.sum_singleton,
      Finset.sum_pair (by decide)] at h02
    rw [hI12, Finset.sum_pair (by decide), hI11, hI12, Finset.sum_singleton,
      Finset.sum_pair (by decide)] at h12
    rw [hI23, Finset.sum_pair (by decide), hI22, hI23, Finset.sum_singleton,
      Finset.sum_pair (by decide)] at h23
    rw [hI24, Finset.sum_pair (by decide), hI22, hI24, Finset.sum_singleton,
      Finset.sum_pair (by decide)] at h24
    rw [hI03, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hI00, hI02, hI03, Finset.sum_singleton, Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h03
    rw [hI04, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hI00, hI02, hI04, Finset.sum_singleton, Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h04
    rw [hI13, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hI11, hI12, hI13, Finset.sum_singleton, Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h13
    rw [hI14, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hI11, hI12, hI14, Finset.sum_singleton, Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h14
    have hUval : U x0 x0 = 1 ∧ U x1 x1 = 1 ∧ U x2 x2 = 1 ∧ U x3 x3 = 1 ∧ U x4 x4 = 1 ∧
        U x0 x2 = 1 ∧ U x1 x2 = 1 ∧ U x2 x3 = 1 ∧ U x2 x4 = 1 ∧ U x0 x3 = 1 ∧ U x1 x4 = 1 ∧
        U x0 x4 = 0 ∧ U x1 x3 = 0 := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [U, x0, x1, x2, x3, x4]
    simp only [hUval, map_zero, map_one, mul_zero, zero_mul, one_mul, mul_one,
      add_zero, zero_add] at h02 h12 h23 h24 h03 h04 h13 h14
    have hA22 : A.1 x2 x2 ≠ 0 := (isUnit_iff_diag_ne_zero A.1).mp A.isUnit x2
    have h4 : 4 * A.1 x2 x2 = 0 := by
      linear_combination -(h03 - h04 - h13 + h14 - h02 - h12 - h23 - h24)
    exact hA22 ((mul_eq_zero.mp h4).resolve_left (by norm_num))

/-- The 4-crown poset `K_{2,2}` (`0, 1 < 2, 3`), a height-2 poset with a 4-cycle. -/
@[ext]
structure Crown4 where
  val : Fin 4
  deriving DecidableEq

instance : Fintype Crown4 :=
  Fintype.ofEquiv (Fin 4) ⟨Crown4.mk, Crown4.val, fun _ => rfl, fun _ => rfl⟩

instance : PartialOrder Crown4 where
  le x y := x = y ∨ (x.val = 0 ∨ x.val = 1) ∧ (y.val = 2 ∨ y.val = 3)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hzy := by
    rcases hxy with rfl | ⟨hx, hy⟩ <;> rcases hzy with rfl | ⟨hy', hz⟩ <;> simp_all <;> omega
  le_antisymm x y hxy hyx := by
    ext
    rcases hxy with hxy | ⟨hx, hy⟩ <;> rcases hyx with hyx | ⟨hy', hx'⟩ <;>
    first | simp [hxy] | simp [hyx] | omega

instance : DecidableLE Crown4 := fun x y => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidableLT Crown4 := fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬y ≤ x))
instance : LocallyFiniteOrder Crown4 := Fintype.toLocallyFiniteOrder

/-! ### Top-level non-degenerate examples -/

/-- Example 1: In `B_6(ℂ)_{S¹}`, `borelCounterexample 6` is NOT a product of 2 coninvolutions,
but IS a product of 3 coninvolutions. -/
example :
    ¬ IsProdConinvolutory conjRingEquiv (borelCounterexample 6) 2 ∧
      IsProdConinvolutory conjRingEquiv (borelCounterexample 6) 3 :=
  let h := borel_width_three_ge_six 6 le_rfl
  ⟨h.2.2.1, h.2.2.2⟩

/-- Example 2: The 4-crown `K_{2,2}` has a Hasse 4-cycle and hence admits a unipotent element
with coninvolution width 3. -/
example :
    ∃ U : IncidenceAlgebra ℂ Crown4, (∀ x, ‖U x x‖ = 1) ∧
      ¬ IsProdConinvolutory conjRingEquiv U 2 ∧
      IsProdConinvolutory conjRingEquiv U 3 := by
  have hht : ∀ x y z : Crown4, ¬ (x < y ∧ y < z) := by
    rintro x y z ⟨h1, h2⟩
    rcases h1.le with rfl | ⟨hx, hy⟩
    · exact lt_irrefl _ h1
    · rcases h2.le with rfl | ⟨hy', hz⟩
      · exact lt_irrefl _ h2
      · omega
  have hcyc : HasHasseCycle Crown4 := by
    refine ⟨4, by omega, ![⟨0⟩, ⟨2⟩, ⟨1⟩, ⟨3⟩], by decide, fun i => ?_⟩
    fin_cases i
    · exact Or.inl ⟨by decide, fun z => hht _ z _⟩
    · exact Or.inr ⟨by decide, fun z => hht _ z _⟩
    · exact Or.inl ⟨by decide, fun z => hht _ z _⟩
    · exact Or.inr ⟨by decide, fun z => hht _ z _⟩
  obtain ⟨U, hnorm, hnot2⟩ := (height_le_two_trichotomy hht).2.2 hcyc
  exact ⟨U, hnorm, hnot2, (isProdConinvolutory_three_iff_complex U).mpr hnorm⟩

/-- Example 3: On the 3-chain `Fin 3`, a non-diagonal upper-triangular matrix with unit-circle
diagonal is a product of 2 coninvolutions. -/
example :
    IsProdConinvolutory conjRingEquiv
      (⟨fun i j => if i = j then 1 else if i < j then 1 else 0,
        fun i j hij => by
          have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
          have hnlt : ¬i < j := fun h => hij h.le
          simp [hne, hnlt]⟩ : IncidenceAlgebra ℂ (Fin 3)) 2 :=
  borel_width_two_fin_three _ (fun i => by simp)

end BorelAndXTree

end IncidenceConinvolution
