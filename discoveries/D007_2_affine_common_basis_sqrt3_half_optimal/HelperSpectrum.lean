import HelperGram
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace HelperSpectrum

open scoped BigOperators Matrix
open HelperGram

noncomputable def M (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℝ :=
  P q * (P q)ᵀ - Matrix.of (fun _ _ => (1 : ℝ) / (q : ℝ) ^ 3)

theorem M_entry_eq {q : ℕ} [Fact q.Prime] (a c : Idx q) :
    M q a c =
      if a.1 = c.1 then
        (if a.2.1 = c.2.1 then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3
      else 0 := by
  rcases a with ⟨x, y, r⟩
  rcases c with ⟨x', y', r'⟩
  simp only [M, Matrix.sub_apply, Matrix.of_apply, gram_entry_eq]
  split_ifs <;> ring

theorem M_mul_M {q : ℕ} [Fact q.Prime] :
    M q * M q = ((1 : ℝ) / (q : ℝ)) • M q := by
  have hq_ne : (q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext a c
  rcases a with ⟨x, y, r⟩
  rcases c with ⟨x', y', r'⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, M_entry_eq, Fintype.sum_prod_type]
  by_cases hx : x = x'
  · subst hx
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have hsum_r : ∀ y'' : ZMod q,
          (∑ _r'' : ZMod q,
            ((if y = y'' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3) *
            ((if y'' = y' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3)) =
          (q : ℝ) *
            (((if y = y'' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3) *
            ((if y'' = y' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3)) := by
        intro y''
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp_rw [hsum_r, ← Finset.mul_sum]
      have hsum_y :
          (∑ y'' : ZMod q,
            ((if y = y'' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3) *
            ((if y'' = y' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3)) =
          (if y = y' then (1 : ℝ) / (q : ℝ) ^ 4 else 0) - (1 : ℝ) / (q : ℝ) ^ 5 := by
        have h_expand : ∀ y'' : ZMod q,
            ((if y = y'' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3) *
            ((if y'' = y' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) - (1 : ℝ) / (q : ℝ) ^ 3) =
            (if y = y'' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) *
              (if y'' = y' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) -
            (if y = y'' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) * ((1 : ℝ) / (q : ℝ) ^ 3) -
            ((1 : ℝ) / (q : ℝ) ^ 3) * (if y'' = y' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) +
            ((1 : ℝ) / (q : ℝ) ^ 3) * ((1 : ℝ) / (q : ℝ) ^ 3) := by
          intro y''; ring
        simp_rw [h_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 :
            (∑ y'' : ZMod q,
              (if y = y'' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) *
              (if y'' = y' then (1 : ℝ) / (q : ℝ) ^ 2 else 0)) =
            if y = y' then (1 : ℝ) / (q : ℝ) ^ 4 else 0 := by
          rw [Finset.sum_eq_single y]
          · by_cases hy : y = y'
            · subst hy; simp; ring
            · simp [hy]
          · intro y'' _ hy''
            simp [Ne.symm hy'']
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have h2 :
            (∑ y'' : ZMod q,
              (if y = y'' then (1 : ℝ) / (q : ℝ) ^ 2 else 0) * ((1 : ℝ) / (q : ℝ) ^ 3)) =
            (1 : ℝ) / (q : ℝ) ^ 5 := by
          rw [Finset.sum_eq_single y]
          · simp only [↓reduceIte]; ring
          · intro y'' _ hy''
            simp [Ne.symm hy'']
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have h3 :
            (∑ y'' : ZMod q,
              ((1 : ℝ) / (q : ℝ) ^ 3) * (if y'' = y' then (1 : ℝ) / (q : ℝ) ^ 2 else 0)) =
            (1 : ℝ) / (q : ℝ) ^ 5 := by
          rw [Finset.sum_eq_single y']
          · simp only [↓reduceIte]; ring
          · intro y'' _ hy''
            simp [hy'']
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have h4 :
            (∑ _y'' : ZMod q, ((1 : ℝ) / (q : ℝ) ^ 3) * ((1 : ℝ) / (q : ℝ) ^ 3)) =
            (1 : ℝ) / (q : ℝ) ^ 5 := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          field_simp
        rw [h1, h2, h3, h4]
        ring
      rw [hsum_y]
      split_ifs <;> field_simp <;> ring
    · intro x'' _ hx''
      simp [Ne.symm hx'']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hx, ↓reduceIte, mul_zero]
    apply Finset.sum_eq_zero
    intro x'' _
    by_cases hx1 : x = x''
    · subst hx1
      simp [hx]
    · simp [hx1]

theorem M_ne_zero {q : ℕ} [Fact q.Prime] : M q ≠ 0 := by
  have hq_gt : (1 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Fact.out (p := q.Prime)).one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  intro h
  have h0 : M q (0, 0, 0) (0, 0, 0) = 0 := by
    rw [h]
    rfl
  rw [M_entry_eq] at h0
  simp only [↓reduceIte] at h0
  have h_pos : (0 : ℝ) < (1 : ℝ) / (q : ℝ) ^ 2 - (1 : ℝ) / (q : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) / (q : ℝ) ^ 2 - (1 : ℝ) / (q : ℝ) ^ 3 = ((q : ℝ) - 1) / (q : ℝ) ^ 3 := by
      field_simp
    rw [h1]
    exact div_pos (by linarith) (pow_pos hq_pos 3)
  linarith

#print axioms M
#print axioms M_entry_eq
#print axioms M_mul_M
#print axioms M_ne_zero

end HelperSpectrum
