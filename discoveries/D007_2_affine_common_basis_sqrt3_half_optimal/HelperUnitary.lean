import HelperGram
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace HelperUnitary

open scoped BigOperators Matrix

noncomputable def U (q : ℕ) [Fact q.Prime] : Matrix (HelperGram.Idx q) (HelperGram.Idx q) ℂ :=
  fun a b =>
    if a.2.1 = b.1 * a.1 + b.2.1 then
      ZMod.stdAddChar (N := q) (a.2.2 * b.1 + b.2.2 * a.1) / (q : ℂ)
    else 0

private lemma norm_stdAddChar {q : ℕ} [Fact q.Prime] (a : ZMod q) :
    ‖ZMod.stdAddChar (N := q) a‖ = 1 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle a).norm_coe

private lemma conj_stdAddChar {q : ℕ} [Fact q.Prime] (a : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar (N := q) a) = ZMod.stdAddChar (N := q) (-a) := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hnorm : ‖ZMod.stdAddChar (N := q) a‖ = 1 := norm_stdAddChar a
  rw [← Complex.inv_eq_conj hnorm, ← AddChar.map_neg_eq_inv]

theorem norm_sq_U_eq_P (q : ℕ) [Fact q.Prime] (a b : HelperGram.Idx q) :
    ‖U q a b‖ ^ 2 = HelperGram.P q a b := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  simp only [U, HelperGram.P]
  split_ifs with h
  · rw [norm_div, norm_stdAddChar, Complex.norm_natCast, one_div, inv_pow, one_div]
  · simp

theorem U_conjTranspose_mul (q : ℕ) [Fact q.Prime] : (U q)ᴴ * U q = 1 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext j k
  rcases j with ⟨m, b, s⟩
  rcases k with ⟨m', b', s'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod q,
      (∑ y : ZMod q, ∑ r : ZMod q,
        star (if y = m * x + b then ZMod.stdAddChar (N := q) (r * m + s * x) / (q : ℂ) else 0) *
        (if y = m' * x + b' then ZMod.stdAddChar (N := q) (r * m' + s' * x) / (q : ℂ) else 0)) =
      if m * x + b = m' * x + b' then
        (ZMod.stdAddChar (N := q) ((s' - s) * x) / (q : ℂ) ^ 2) *
          ∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (m' - m))
      else 0 := by
    intro x
    rw [Finset.sum_eq_single (m * x + b)]
    · by_cases hline : m * x + b = m' * x + b'
      · simp only [hline, ↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Complex.star_def, map_div₀, map_natCast, conj_stdAddChar]
        have hadd :
            ZMod.stdAddChar (N := q) (-(r * m + s * x)) *
              ZMod.stdAddChar (N := q) (r * m' + s' * x) =
            ZMod.stdAddChar (N := q) ((s' - s) * x) *
              ZMod.stdAddChar (N := q) (r * (m' - m)) := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1
          ring
        calc (ZMod.stdAddChar (N := q) (-(r * m + s * x)) / (q : ℂ)) *
              (ZMod.stdAddChar (N := q) (r * m' + s' * x) / (q : ℂ))
            = (ZMod.stdAddChar (N := q) (-(r * m + s * x)) *
                ZMod.stdAddChar (N := q) (r * m' + s' * x)) / (q : ℂ) ^ 2 := by ring
          _ = (ZMod.stdAddChar (N := q) ((s' - s) * x) *
                ZMod.stdAddChar (N := q) (r * (m' - m))) / (q : ℂ) ^ 2 := by rw [hadd]
          _ = (ZMod.stdAddChar (N := q) ((s' - s) * x) / (q : ℂ) ^ 2) *
                ZMod.stdAddChar (N := q) (r * (m' - m)) := by ring
      · simp [hline]
    · intro y _ hy
      simp [hy]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  by_cases hm : m = m'
  · subst hm
    have hrsum : (∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (m - m))) = (q : ℂ) := by
      simp [sub_self, ZMod.card]
    simp only [hrsum]
    by_cases hb : b = b'
    · subst hb
      simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      have hterm : ∀ x : ZMod q,
          (ZMod.stdAddChar (N := q) ((s' - s) * x) / (q : ℂ) ^ 2) * (q : ℂ) =
          (1 / (q : ℂ)) * ZMod.stdAddChar (N := q) (x * (s' - s)) := by
        intro x
        rw [mul_comm (s' - s) x]
        field_simp
      simp_rw [hterm, ← Finset.mul_sum]
      rw [AddChar.sum_mulShift (s' - s) (ZMod.isPrimitive_stdAddChar q)]
      by_cases hs : s = s'
      · subst hs
        simp [sub_self, ZMod.card, hq_ne]
      · have hs_sub : s' - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
        simp [hs_sub, hs]
    · have hline_ne : ∀ x : ZMod q, m * x + b ≠ m * x + b' := fun x h =>
        hb (add_left_cancel h)
      simp [hline_ne, hb]
  · have hm_sub : m' - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
    have hrsum : (∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (m' - m))) = 0 := by
      simp [AddChar.sum_mulShift (m' - m) (ZMod.isPrimitive_stdAddChar q), hm_sub]
    simp [hrsum, hm]

#print axioms U
#print axioms norm_sq_U_eq_P
#print axioms U_conjTranspose_mul

end HelperUnitary
