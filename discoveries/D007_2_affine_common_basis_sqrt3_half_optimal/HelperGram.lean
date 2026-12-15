import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace HelperGram

open scoped BigOperators Matrix

abbrev Idx (q : ℕ) := ZMod q × ZMod q × ZMod q

noncomputable def P (q : ℕ) : Matrix (Idx q) (Idx q) ℝ :=
  fun a b => if a.2.1 = b.1 * a.1 + b.2.1 then (1 : ℝ) / (q : ℝ) ^ 2 else 0

theorem gram_entry_eq {q : ℕ} [Fact q.Prime] (a c : Idx q) :
    (P q * (P q)ᵀ) a c =
      if a.1 = c.1 then
        (if a.2.1 = c.2.1 then (1 : ℝ) / (q : ℝ) ^ 2 else 0)
      else (1 : ℝ) / (q : ℝ) ^ 3 := by
  have hq_ne : (q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases a with ⟨x, y, r⟩
  rcases c with ⟨x', y', r'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Fintype.sum_prod_type]
  have hsum_s : ∀ m b : ZMod q,
      (∑ _s : ZMod q,
        (if y = m * x + b then (1 : ℝ) / (q : ℝ) ^ 2 else 0) *
        (if y' = m * x' + b then (1 : ℝ) / (q : ℝ) ^ 2 else 0)) =
      (q : ℝ) *
        ((if y = m * x + b then (1 : ℝ) / (q : ℝ) ^ 2 else 0) *
        (if y' = m * x' + b then (1 : ℝ) / (q : ℝ) ^ 2 else 0)) := by
    intro m b
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp_rw [hsum_s, ← Finset.mul_sum]
  have hsum_b : ∀ m : ZMod q,
      (∑ b : ZMod q,
        (if y = m * x + b then (1 : ℝ) / (q : ℝ) ^ 2 else 0) *
        (if y' = m * x' + b then (1 : ℝ) / (q : ℝ) ^ 2 else 0)) =
      if y - m * x = y' - m * x' then (1 : ℝ) / (q : ℝ) ^ 4 else 0 := by
    intro m
    rw [Finset.sum_eq_single (y - m * x)]
    · have hy1 : y = m * x + (y - m * x) := by ring
      have hy2 : (y' = m * x' + (y - m * x)) ↔ (y - m * x = y' - m * x') := by
        constructor <;> intro h
        · rw [h]; ring
        · calc y' = m * x' + (y' - m * x') := by ring
            _ = m * x' + (y - m * x) := by rw [h]
      by_cases h : y - m * x = y' - m * x'
      · have hy2' : y' = m * x' + (y - m * x) := hy2.mpr h
        split_ifs <;> first | contradiction | ring
      · have hy2' : y' ≠ m * x' + (y - m * x) := fun h' => h (hy2.mp h')
        split_ifs <;> first | contradiction | ring
    · intro b _ hb
      have hne : y ≠ m * x + b := by
        intro h
        apply hb
        rw [h]
        ring
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsum_b]
  by_cases hx : x = x'
  · subst hx
    by_cases hy : y = y'
    · subst hy
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    · have hfalse : ∀ m : ZMod q, y - m * x ≠ y' - m * x := by
        intro m h
        apply hy
        calc y = (y - m * x) + m * x := by ring
          _ = (y' - m * x) + m * x := by rw [h]
          _ = y' := by ring
      simp [hy, hfalse]
  · simp only [hx, ↓reduceIte]
    have h_iff : ∀ m : ZMod q, (y - m * x = y' - m * x') ↔ (m = (y - y') / (x - x')) := by
      intro m
      have hsub : x - x' ≠ 0 := sub_ne_zero.mpr hx
      constructor <;> intro h
      · apply eq_div_of_mul_eq hsub
        calc m * (x - x') = (y - y') - ((y - m * x) - (y' - m * x')) := by ring
          _ = y - y' := by rw [h]; ring
      · rw [h]
        have hmul : ((y - y') / (x - x')) * (x - x') = y - y' := div_mul_cancel₀ (y - y') hsub
        calc y - ((y - y') / (x - x')) * x
            = y - ((y - y') / (x - x')) * (x - x' + x') := by ring
          _ = y - (((y - y') / (x - x')) * (x - x') + ((y - y') / (x - x')) * x') := by ring
          _ = y - ((y - y') + ((y - y') / (x - x')) * x') := by rw [hmul]
          _ = y' - ((y - y') / (x - x')) * x' := by ring
    simp_rw [h_iff]
    rw [Finset.sum_eq_single ((y - y') / (x - x'))]
    · simp only [↓reduceIte]
      field_simp
    · intro m _ hm
      simp [hm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

theorem gram_entry_same_x_same_y {q : ℕ} [Fact q.Prime] {a c : Idx q}
    (hx : a.1 = c.1) (hy : a.2.1 = c.2.1) :
    (P q * (P q)ᵀ) a c = (1 : ℝ) / (q : ℝ) ^ 2 := by
  simp [gram_entry_eq, hx, hy]

theorem gram_entry_same_x_ne_y {q : ℕ} [Fact q.Prime] {a c : Idx q}
    (hx : a.1 = c.1) (hy : a.2.1 ≠ c.2.1) :
    (P q * (P q)ᵀ) a c = 0 := by
  simp [gram_entry_eq, hx, hy]

theorem gram_entry_ne_x {q : ℕ} [Fact q.Prime] {a c : Idx q}
    (hx : a.1 ≠ c.1) :
    (P q * (P q)ᵀ) a c = (1 : ℝ) / (q : ℝ) ^ 3 := by
  simp [gram_entry_eq, hx]

#print axioms P
#print axioms gram_entry_eq
#print axioms gram_entry_same_x_same_y
#print axioms gram_entry_same_x_ne_y
#print axioms gram_entry_ne_x

end HelperGram
