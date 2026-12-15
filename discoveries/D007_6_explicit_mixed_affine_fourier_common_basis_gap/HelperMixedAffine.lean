import HelperRigidity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace HelperMixedAffine

open scoped BigOperators Matrix InnerProductSpace
open HelperRigidity (atom pinchOp atom_apply pinchOp_apply inner_atom_atom
  inner_atom_self_eq_ite pinchOp_apply_atom_self common_basis_gap_of_modulus_asymmetry)

/-! ### Index types and cardinalities -/

abbrev Idx (q : ℕ) := ZMod q × ZMod q × ZMod q

abbrev MixedIdx (q : ℕ) := Bool × Idx q

lemma card_idx (q : ℕ) [Fact q.Prime] : Fintype.card (Idx q) = q ^ 3 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  simp only [Idx, Fintype.card_prod, ZMod.card]
  ring

lemma card_mixedIdx (q : ℕ) [Fact q.Prime] : Fintype.card (MixedIdx q) = 2 * q ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_bool, card_idx]

/-! ### Elementary character and unitary helpers -/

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

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

private lemma sum_norm_sq_col_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (j : ι) :
    ∑ i : ι, ‖A i j‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h1 : ∀ i : ι, ((‖A i j‖ ^ 2 : ℝ) : ℂ) = star (A i j) * A i j := fun i =>
    (star_mul_eq_norm_sq _).symm
  simp_rw [h1]
  have hjj : (Aᴴ * A) j j = (1 : Matrix ι ι ℂ) j j := congrFun (congrFun hA j) j
  calc
    ∑ i : ι, star (A i j) * A i j = (Aᴴ * A) j j := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = 1 := by simpa using hjj

private lemma sum_norm_sq_row_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ∑ j : ι, ‖A i j‖ ^ 2 = 1 := by
  have hA' : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h1 : ∀ j : ι, ((‖A i j‖ ^ 2 : ℝ) : ℂ) = A i j * star (A i j) := fun j =>
    (mul_star_eq_norm_sq _).symm
  simp_rw [h1]
  have hii : (A * Aᴴ) i i = (1 : Matrix ι ι ℂ) i i := congrFun (congrFun hA' i) i
  calc
    ∑ j : ι, A i j * star (A i j) = (A * Aᴴ) i i := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = 1 := by simpa using hii

/-! ### Affine-plane unitary `affineU q` and its centered Gram matrix `M q` -/

noncomputable def P (q : ℕ) : Matrix (Idx q) (Idx q) ℝ :=
  fun a b => if a.2.1 = b.1 * a.1 + b.2.1 then (1 : ℝ) / (q : ℝ) ^ 2 else 0

noncomputable def affineU (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℂ :=
  fun a b =>
    if a.2.1 = b.1 * a.1 + b.2.1 then
      ZMod.stdAddChar (N := q) (a.2.2 * b.1 + b.2.2 * a.1) / (q : ℂ)
    else 0

theorem norm_sq_affineU_eq_P (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖affineU q a b‖ ^ 2 = P q a b := by
  simp only [affineU, P]
  split_ifs with h
  · rw [norm_div, norm_stdAddChar, Complex.norm_natCast, one_div, inv_pow, one_div]
  · simp

theorem affineU_conjTranspose_mul (q : ℕ) [Fact q.Prime] :
    (affineU q)ᴴ * affineU q = 1 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext j k
  rcases j with ⟨m, b, s⟩
  rcases k with ⟨m', b', s'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, affineU, Fintype.sum_prod_type]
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

lemma norm_affineU_le (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖affineU q a b‖ ≤ 1 / (q : ℝ) := by
  simp only [affineU]
  split_ifs
  · rw [norm_div, norm_stdAddChar, Complex.norm_natCast]
  · rw [norm_zero]
    positivity

lemma sum_norm_col_affineU (q : ℕ) [Fact q.Prime] (b : Idx q) :
    ∑ a : Idx q, ‖affineU q a b‖ = (q : ℝ) := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases b with ⟨m, c, s⟩
  simp only [Idx, Fintype.sum_prod_type, affineU]
  have hinner : ∀ x : ZMod q,
      (∑ y : ZMod q, ∑ r : ZMod q,
        ‖if y = m * x + c then ZMod.stdAddChar (N := q) (r * m + s * x) / (q : ℂ) else 0‖) = 1 := by
    intro x
    rw [Finset.sum_eq_single (m * x + c)]
    · simp only [↓reduceIte, norm_div, norm_stdAddChar, Complex.norm_natCast,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hq_ne]
    · intro y _ hy
      simp [hy]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  simp [ZMod.card]

lemma sum_P_row (q : ℕ) [Fact q.Prime] (a : Idx q) :
    ∑ b : Idx q, P q a b = 1 := by
  have h := sum_norm_sq_row_unitary (affineU q) (affineU_conjTranspose_mul q) a
  simp_rw [norm_sq_affineU_eq_P] at h
  exact h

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
        split_ifs
        ring
      · have hy2' : y' ≠ m * x' + (y - m * x) := fun h' => h (hy2.mp h')
        split_ifs
        ring
    · intro b _ hb
      have hne : y ≠ m * x + b := by
        intro h; apply hb; rw [h]; ring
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
        intro m h; apply hy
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
      split_ifs
      · field_simp
      · field_simp; ring
    · intro x'' _ hx''
      simp [Ne.symm hx'']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hx, ↓reduceIte, mul_zero]
    apply Finset.sum_eq_zero
    intro x'' _
    by_cases hx1 : x = x''
    · subst hx1; simp [hx]
    · simp [hx1]

theorem M_ne_zero {q : ℕ} [Fact q.Prime] : M q ≠ 0 := by
  have hq_gt : (1 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Fact.out (p := q.Prime)).one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  intro h
  have h0 : M q (0, 0, 0) (0, 0, 0) = 0 := by
    rw [h]; rfl
  rw [M_entry_eq] at h0
  simp only [↓reduceIte] at h0
  have h_pos : (0 : ℝ) < (1 : ℝ) / (q : ℝ) ^ 2 - (1 : ℝ) / (q : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) / (q : ℝ) ^ 2 - (1 : ℝ) / (q : ℝ) ^ 3 = ((q : ℝ) - 1) / (q : ℝ) ^ 3 := by
      field_simp
    rw [h1]
    exact div_pos (by linarith) (pow_pos hq_pos 3)
  linarith

/-! ### Explicit 3-coordinate normalized Fourier unitary `fourierU q` -/

noncomputable def fourierU (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℂ :=
  fun a b =>
    ZMod.stdAddChar (N := q) (a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2) /
      ((q : ℂ) * (Real.sqrt (q : ℝ) : ℂ))

theorem norm_fourierU (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖fourierU q a b‖ = 1 / ((q : ℝ) * Real.sqrt (q : ℝ)) := by
  simp only [fourierU, norm_div, norm_stdAddChar, norm_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_sq_fourierU (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖fourierU q a b‖ ^ 2 = 1 / (q : ℝ) ^ 3 := by
  rw [norm_fourierU, div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  ring

theorem fourierU_conjTranspose_mul (q : ℕ) [Fact q.Prime] :
    (fourierU q)ᴴ * fourierU q = 1 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  have hdenom : star ((q : ℂ) * (Real.sqrt (q : ℝ) : ℂ)) * ((q : ℂ) * (Real.sqrt (q : ℝ) : ℂ)) =
      (q : ℂ) ^ 3 := by
    rw [star_mul, Complex.star_def, map_natCast, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (q : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ)) = (q : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]
      simp
    calc
      ((Real.sqrt (q : ℝ) : ℂ) * (q : ℂ)) * ((q : ℂ) * (Real.sqrt (q : ℝ) : ℂ))
          = (q : ℂ) * (q : ℂ) * ((Real.sqrt (q : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ)) := by ring
      _ = (q : ℂ) * (q : ℂ) * (q : ℂ) := by rw [hsq]
      _ = (q : ℂ) ^ 3 := by ring
  ext j k
  rcases j with ⟨m, b, s⟩
  rcases k with ⟨m', b', s'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierU, Fintype.sum_prod_type]
  have hterm : ∀ x y r : ZMod q,
      star (ZMod.stdAddChar (N := q) (x * m + y * b + r * s) / ((q : ℂ) * (Real.sqrt (q : ℝ) : ℂ))) *
        (ZMod.stdAddChar (N := q) (x * m' + y * b' + r * s') / ((q : ℂ) * (Real.sqrt (q : ℝ) : ℂ))) =
      ((1 : ℂ) / (q : ℂ) ^ 3) *
        (ZMod.stdAddChar (N := q) (x * (m' - m)) *
         (ZMod.stdAddChar (N := q) (y * (b' - b)) *
          ZMod.stdAddChar (N := q) (r * (s' - s)))) := by
    intro x y r
    rw [star_div₀, Complex.star_def, conj_stdAddChar]
    have hnum :
        ZMod.stdAddChar (N := q) (-(x * m + y * b + r * s)) *
          ZMod.stdAddChar (N := q) (x * m' + y * b' + r * s') =
        ZMod.stdAddChar (N := q) (x * (m' - m)) *
          (ZMod.stdAddChar (N := q) (y * (b' - b)) *
           ZMod.stdAddChar (N := q) (r * (s' - s))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [div_mul_div_comm, hnum, ← Complex.star_def, hdenom]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift (s' - s) (ZMod.isPrimitive_stdAddChar q)]
  simp_rw [← Finset.sum_mul]
  rw [AddChar.sum_mulShift (b' - b) (ZMod.isPrimitive_stdAddChar q)]
  rw [AddChar.sum_mulShift (m' - m) (ZMod.isPrimitive_stdAddChar q)]
  by_cases hm : m = m'
  · subst hm
    by_cases hb : b = b'
    · subst hb
      by_cases hs : s = s'
      · subst hs
        simp only [sub_self, ↓reduceIte, ZMod.card, Matrix.one_apply_eq]
        field_simp [hq_ne]
      · have hs' : s' - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
        have hne : (m, b, s) ≠ (m, b, s') := fun h => hs (by simpa using h)
        simp [hs', Matrix.one_apply_ne hne]
    · have hb' : b' - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      have hne : (m, b, s) ≠ (m, b', s') := fun h => hb (Prod.mk.inj (Prod.mk.inj h).2).1
      simp [hb', Matrix.one_apply_ne hne]
  · have hm' : m' - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
    have hne : (m, b, s) ≠ (m', b', s') := fun h => hm (Prod.mk.inj h).1
    simp [hm', Matrix.one_apply_ne hne]

/-! ### Explicit mixed block unitary `mixedW q = 2^(-1/2) [A A; F -F]` -/

noncomputable def mixedW (q : ℕ) [Fact q.Prime] : Matrix (MixedIdx q) (MixedIdx q) ℂ :=
  fun i j =>
    match i.1, j.1 with
    | true, true   => affineU q i.2 j.2 / (Real.sqrt 2 : ℂ)
    | true, false  => affineU q i.2 j.2 / (Real.sqrt 2 : ℂ)
    | false, true  => fourierU q i.2 j.2 / (Real.sqrt 2 : ℂ)
    | false, false => -(fourierU q i.2 j.2) / (Real.sqrt 2 : ℂ)

private lemma sqrt2_mul_sqrt2_complex :
    star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem mixedW_unitary (q : ℕ) [Fact q.Prime] :
    (mixedW q)ᴴ * mixedW q = 1 := by
  have hA := affineU_conjTranspose_mul q
  have hF := fourierU_conjTranspose_mul q
  have h2 : star (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := sqrt2_mul_sqrt2_complex
  ext ⟨s₁, b₁⟩ ⟨s₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Matrix.conjTranspose_apply]
  have hA_eq : ∑ a : Idx q, star (affineU q a b₁) * affineU q a b₂ =
      (1 : Matrix (Idx q) (Idx q) ℂ) b₁ b₂ := by
    have := congrFun (congrFun hA b₁) b₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  have hF_eq : ∑ a : Idx q, star (fourierU q a b₁) * fourierU q a b₂ =
      (1 : Matrix (Idx q) (Idx q) ℂ) b₁ b₂ := by
    have := congrFun (congrFun hF b₁) b₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  cases s₁ <;> cases s₂
  · -- false, false
    have h1 : ∀ a : Idx q,
        star (mixedW q (true, a) (false, b₁)) * mixedW q (true, a) (false, b₂) =
        (star (affineU q a b₁) * affineU q a b₂) / 2 := by
      intro a; simp only [mixedW, star_div₀, div_mul_div_comm, h2]
    have h2' : ∀ a : Idx q,
        star (mixedW q (false, a) (false, b₁)) * mixedW q (false, a) (false, b₂) =
        (star (fourierU q a b₁) * fourierU q a b₂) / 2 := by
      intro a; simp only [mixedW, star_div₀, star_neg, div_mul_div_comm, h2, neg_mul_neg]
    simp_rw [h1, h2', ← Finset.sum_div, hA_eq, hF_eq]
    by_cases hb : b₁ = b₂
    · subst hb; simp; ring
    · simp [Matrix.one_apply_ne hb, Matrix.one_apply_ne (show (false, b₁) ≠ (false, b₂) by simpa)]
  · -- false, true
    have h1 : ∀ a : Idx q,
        star (mixedW q (true, a) (false, b₁)) * mixedW q (true, a) (true, b₂) =
        (star (affineU q a b₁) * affineU q a b₂) / 2 := by
      intro a; simp only [mixedW, star_div₀, div_mul_div_comm, h2]
    have h2' : ∀ a : Idx q,
        star (mixedW q (false, a) (false, b₁)) * mixedW q (false, a) (true, b₂) =
        -((star (fourierU q a b₁) * fourierU q a b₂) / 2) := by
      intro a; simp only [mixedW, star_div₀, star_neg, div_mul_div_comm, h2, neg_mul, neg_div]
    simp_rw [h1, h2', Finset.sum_neg_distrib, ← Finset.sum_div, hA_eq, hF_eq]
    simp [Matrix.one_apply_ne (show (false, b₁) ≠ (true, b₂) by simp)]
  · -- true, false
    have h1 : ∀ a : Idx q,
        star (mixedW q (true, a) (true, b₁)) * mixedW q (true, a) (false, b₂) =
        (star (affineU q a b₁) * affineU q a b₂) / 2 := by
      intro a; simp only [mixedW, star_div₀, div_mul_div_comm, h2]
    have h2' : ∀ a : Idx q,
        star (mixedW q (false, a) (true, b₁)) * mixedW q (false, a) (false, b₂) =
        -((star (fourierU q a b₁) * fourierU q a b₂) / 2) := by
      intro a; simp only [mixedW, star_div₀, div_mul_div_comm, h2, mul_neg, neg_div]
    simp_rw [h1, h2', Finset.sum_neg_distrib, ← Finset.sum_div, hA_eq, hF_eq]
    simp [Matrix.one_apply_ne (show (true, b₁) ≠ (false, b₂) by simp)]
  · -- true, true
    have h1 : ∀ a : Idx q,
        star (mixedW q (true, a) (true, b₁)) * mixedW q (true, a) (true, b₂) =
        (star (affineU q a b₁) * affineU q a b₂) / 2 := by
      intro a; simp only [mixedW, star_div₀, div_mul_div_comm, h2]
    have h2' : ∀ a : Idx q,
        star (mixedW q (false, a) (true, b₁)) * mixedW q (false, a) (true, b₂) =
        (star (fourierU q a b₁) * fourierU q a b₂) / 2 := by
      intro a; simp only [mixedW, star_div₀, div_mul_div_comm, h2]
    simp_rw [h1, h2', ← Finset.sum_div, hA_eq, hF_eq]
    by_cases hb : b₁ = b₂
    · subst hb; simp; ring
    · simp [Matrix.one_apply_ne hb, Matrix.one_apply_ne (show (true, b₁) ≠ (true, b₂) by simpa)]

theorem norm_mixedW_flat (q : ℕ) [Fact q.Prime] (a : Idx q) (j : MixedIdx q) :
    ‖mixedW q (false, a) j‖ = 1 / (Real.sqrt 2 * (q : ℝ) * Real.sqrt (q : ℝ)) := by
  rcases j with ⟨s, b⟩
  cases s
  · simp only [mixedW, norm_div, norm_neg, norm_fourierU, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    ring
  · simp only [mixedW, norm_div, norm_fourierU, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    ring

theorem norm_mixedW_le (q : ℕ) [Fact q.Prime] (i j : MixedIdx q) :
    ‖mixedW q i j‖ ≤ 1 / (Real.sqrt 2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hsqrtq_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hq_pos.le]
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
    nlinarith
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases i with ⟨r, a⟩
  rcases j with ⟨s, b⟩
  cases r
  · rw [norm_mixedW_flat]
    have hden : Real.sqrt 2 * (q : ℝ) ≤ Real.sqrt 2 * (q : ℝ) * Real.sqrt (q : ℝ) := by
      have hpos : 0 ≤ Real.sqrt 2 * (q : ℝ) := mul_nonneg hsqrt2_pos.le hq_pos.le
      nlinarith
    exact one_div_le_one_div_of_le (mul_pos hsqrt2_pos hq_pos) hden
  · cases s <;>
    · simp only [mixedW, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc
        ‖affineU q a b‖ / Real.sqrt 2 ≤ (1 / (q : ℝ)) / Real.sqrt 2 :=
          div_le_div_of_nonneg_right (norm_affineU_le q a b) hsqrt2_pos.le
        _ = 1 / (Real.sqrt 2 * (q : ℝ)) := by ring

theorem norm_mixedW_le_sq (q : ℕ) [Fact q.Prime] (hq : 10 ^ 8 ≤ q) (i j : MixedIdx q) :
    ‖mixedW q i j‖ ≤ (1 / 10000 : ℝ) ^ 2 := by
  have hq_ge : (10 ^ 8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  refine (norm_mixedW_le q i j).trans ?_
  have hden : (10 ^ 8 : ℝ) ≤ Real.sqrt 2 * (q : ℝ) := by nlinarith
  have h1 : 1 / (Real.sqrt 2 * (q : ℝ)) ≤ 1 / (10 ^ 8 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith [show (1 / (10 ^ 8 : ℝ)) = (1 / 10000 : ℝ) ^ 2 by norm_num]

lemma sum_norm_col_mixedW (q : ℕ) [Fact q.Prime] (j : MixedIdx q) :
    ∑ i : MixedIdx q, ‖mixedW q i j‖ =
      ((q : ℝ) + (q : ℝ) * Real.sqrt (q : ℝ)) / Real.sqrt 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hsqrtq_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases j with ⟨s, b⟩
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : ∑ a : Idx q, ‖mixedW q (true, a) (s, b)‖ = (q : ℝ) / Real.sqrt 2 := by
    have hterm : ∀ a : Idx q, ‖mixedW q (true, a) (s, b)‖ = ‖affineU q a b‖ / Real.sqrt 2 := by
      intro a
      cases s <;>
        simp [mixedW, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    simp_rw [hterm, ← Finset.sum_div, sum_norm_col_affineU]
  have hfalse : ∑ a : Idx q, ‖mixedW q (false, a) (s, b)‖ =
      (q : ℝ) * Real.sqrt (q : ℝ) / Real.sqrt 2 := by
    simp_rw [norm_mixedW_flat]
    rw [Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul]
    have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hsqrtq_ne : Real.sqrt (q : ℝ) ≠ 0 := hsqrtq_pos.ne'
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
    push_cast
    field_simp [hq_ne, hsqrtq_ne, hsqrt2_ne]
    nlinarith [hsq]
  rw [htrue, hfalse, add_div]

/-! ### Block-diagonal centered Gram matrix `MW q` and its quadratic identity -/

noncomputable def PW (q : ℕ) [Fact q.Prime] : Matrix (MixedIdx q) (MixedIdx q) ℝ :=
  fun i j => ‖mixedW q i j‖ ^ 2

lemma PW_true_apply (q : ℕ) [Fact q.Prime] (a : Idx q) (j : MixedIdx q) :
    PW q (true, a) j = P q a j.2 / 2 := by
  rcases j with ⟨s, b⟩
  cases s <;>
  · simp only [PW, mixedW, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_affineU_eq_P]

lemma PW_false_apply (q : ℕ) [Fact q.Prime] (a : Idx q) (j : MixedIdx q) :
    PW q (false, a) j = 1 / (2 * (q : ℝ) ^ 3) := by
  simp only [PW, norm_mixedW_flat, div_pow, one_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg q)]
  ring

noncomputable def MW (q : ℕ) [Fact q.Prime] : Matrix (MixedIdx q) (MixedIdx q) ℝ :=
  PW q * (PW q)ᵀ - Matrix.of (fun _ _ => (1 : ℝ) / (2 * (q : ℝ) ^ 3))

theorem MW_entry_eq (q : ℕ) [Fact q.Prime] (i k : MixedIdx q) :
    MW q i k = if i.1 = true ∧ k.1 = true then (1 / 2 : ℝ) * M q i.2 k.2 else 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases i with ⟨r₁, a⟩
  rcases k with ⟨r₂, c⟩
  simp only [MW, Matrix.sub_apply, Matrix.of_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Matrix.transpose_apply]
  cases r₁ <;> cases r₂
  · -- false, false
    simp only [PW_false_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Bool.false_eq_true, and_self, ↓reduceIte]
    rw [card_idx]
    push_cast
    field_simp [hq_ne]
    ring
  · -- false, true
    simp only [PW_false_apply, PW_true_apply, Bool.false_eq_true, false_and, ↓reduceIte]
    have hsum : ∑ b : Idx q, (1 / (2 * (q : ℝ) ^ 3)) * (P q c b / 2) =
        1 / (4 * (q : ℝ) ^ 3) := by
      have hterm : ∀ b : Idx q, (1 / (2 * (q : ℝ) ^ 3)) * (P q c b / 2) =
          (1 / (4 * (q : ℝ) ^ 3)) * P q c b := fun b => by ring
      simp_rw [hterm, ← Finset.mul_sum, sum_P_row, mul_one]
    rw [hsum]
    ring
  · -- true, false
    simp only [PW_true_apply, PW_false_apply, Bool.false_eq_true, and_false, ↓reduceIte]
    have hsum : ∑ b : Idx q, (P q a b / 2) * (1 / (2 * (q : ℝ) ^ 3)) =
        1 / (4 * (q : ℝ) ^ 3) := by
      have hterm : ∀ b : Idx q, (P q a b / 2) * (1 / (2 * (q : ℝ) ^ 3)) =
          (1 / (4 * (q : ℝ) ^ 3)) * P q a b := fun b => by ring
      simp_rw [hterm, ← Finset.mul_sum, sum_P_row, mul_one]
    rw [hsum]
    ring
  · -- true, true
    simp only [PW_true_apply, and_self, ↓reduceIte, M, Matrix.sub_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    have hsum : ∑ b : Idx q, (P q a b / 2) * (P q c b / 2) =
        (1 / 4 : ℝ) * ∑ b : Idx q, P q a b * P q c b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum]
    ring

theorem MW_mul_MW (q : ℕ) [Fact q.Prime] :
    MW q * MW q = ((1 : ℝ) / (2 * (q : ℝ))) • MW q := by
  ext ⟨r₁, a⟩ ⟨r₂, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Matrix.smul_apply, smul_eq_mul, MW_entry_eq]
  cases r₁ <;> cases r₂
  · simp
  · simp
  · simp
  · simp only [Bool.false_eq_true, and_false, false_and, and_self, ↓reduceIte,
      mul_zero, Finset.sum_const_zero, add_zero]
    have hM : (M q * M q) a c = ((1 : ℝ) / (q : ℝ)) * M q a c := by
      simp only [M_mul_M (q := q), Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ x : Idx q, ((1 / 2 : ℝ) * M q a x) * ((1 / 2 : ℝ) * M q x c) =
        (1 / 4 : ℝ) * (M q * M q) a c := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, hM]
    ring

theorem MW_ne_zero (q : ℕ) [Fact q.Prime] : MW q ≠ 0 := by
  intro h
  apply M_ne_zero (q := q)
  ext a c
  have h1 : MW q (true, a) (true, c) = 0 := by rw [h]; rfl
  rw [MW_entry_eq] at h1
  simp only [and_self, ↓reduceIte] at h1
  simp only [Matrix.zero_apply]
  linarith

/-! ### Projection commutator identity and operator norm bound -/

private lemma norm_eq_of_isSelfAdjoint_sq_eq_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {H : E →L[ℂ] E} (hH_sa : IsSelfAdjoint H) (hH_ne : H ≠ 0)
    {c : ℝ} (hc : 0 < c) (hH_sq : H * H = c • H) :
    ‖H‖ = c := by
  have h1 : ‖H‖ * ‖H‖ = c * ‖H‖ := by
    calc ‖H‖ * ‖H‖
        = ‖H‖ ^ 2 := (sq ‖H‖).symm
      _ = ‖H * H‖ := hH_sa.norm_mul_self.symm
      _ = ‖c • H‖ := by rw [hH_sq]
      _ = ‖c‖ * ‖H‖ := norm_smul c H
      _ = c * ‖H‖ := by rw [Real.norm_of_nonneg hc.le]
  have hH_norm_ne : ‖H‖ ≠ 0 := norm_ne_zero_iff.mpr hH_ne
  exact mul_right_cancel₀ hH_norm_ne h1

private lemma norm_commutator_of_projections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E}
    (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B)
    (hA_idem : A * A = A) (hB_idem : B * B = B)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hT_ne : A * B * A ≠ 0)
    (hT_sq : (A * B * A) * (A * B * A) = t • (A * B * A)) :
    ‖A * B - B * A‖ = Real.sqrt (t * (1 - t)) := by
  set T : E →L[ℂ] E := A * B * A
  have hT_sa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, show T = A * B * A from rfl, star_mul, star_mul,
      hA_sa.star_eq, hB_sa.star_eq, ← mul_assoc]
  set X : E →L[ℂ] E := A * B - T
  have hX_star : star X = B * A - T := by
    rw [show X = A * B - T from rfl, star_sub, star_mul,
      hA_sa.star_eq, hB_sa.star_eq, hT_sa.star_eq]
  have hK_eq : X - star X = A * B - B * A := by
    rw [hX_star, show X = A * B - T from rfl]; noncomm_ring
  have hAB_T : (A * B) * T = T * T := by
    dsimp [T]
    calc (A * B) * (A * B * A)
        = A * B * (A * A) * B * A := by rw [hA_idem]; simp only [mul_assoc]
      _ = (A * B * A) * (A * B * A) := by simp only [mul_assoc]
  have hT_BA : T * (B * A) = T * T := by
    dsimp [T]
    calc (A * B * A) * (B * A)
        = A * B * (A * A) * B * A := by rw [hA_idem]; simp only [mul_assoc]
      _ = (A * B * A) * (A * B * A) := by simp only [mul_assoc]
  have hT_AB : T * (A * B) = A * B * A * B := by
    dsimp [T]
    calc (A * B * A) * (A * B)
        = A * B * (A * A) * B := by simp only [mul_assoc]
      _ = A * B * A * B := by rw [hA_idem]
  have hX_sq : X * X = 0 := by
    calc (A * B - T) * (A * B - T)
        = (A * B) * (A * B) - (A * B) * T - T * (A * B) + T * T := by noncomm_ring
      _ = A * B * A * B - T * T - A * B * A * B + T * T := by
          rw [hAB_T, hT_AB]; simp only [mul_assoc]
      _ = 0 := by noncomm_ring
  have hX_star_sq : star X * star X = 0 := by
    rw [← star_mul, hX_sq, star_zero]
  have hX_mul_star : X * star X = (1 - t) • T := by
    rw [hX_star]
    have hAB_BA : (A * B) * (B * A) = T := by
      calc (A * B) * (B * A) = A * (B * B) * A := by simp only [mul_assoc]
        _ = T := by rw [hB_idem]
    calc (A * B - T) * (B * A - T)
        = (A * B) * (B * A) - (A * B) * T - T * (B * A) + T * T := by noncomm_ring
      _ = T - T * T - T * T + T * T := by rw [hAB_BA, hAB_T, hT_BA]
      _ = T - T * T := by noncomm_ring
      _ = T - t • T := by rw [hT_sq]
      _ = (1 : ℝ) • T - t • T := by rw [one_smul]
      _ = (1 - t) • T := (sub_smul (1 : ℝ) t T).symm
  set S : E →L[ℂ] E := B * A * B
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, show S = B * A * B from rfl, star_mul, star_mul,
      hB_sa.star_eq, hA_sa.star_eq, ← mul_assoc]
  set D : E →L[ℂ] E := S * S - t • S
  have hD_sa : IsSelfAdjoint D := by
    simp [IsSelfAdjoint, D, hS_sa.star_eq]
  have hD_A : D * A = 0 := by
    have h1 : S * S * A = B * (T * T) := by
      dsimp [S, T]
      calc B * A * B * (B * A * B) * A
          = B * A * (B * B) * A * B * A := by simp only [mul_assoc]
        _ = B * A * B * (A * A) * B * A := by rw [hB_idem, hA_idem]
        _ = B * ((A * B * A) * (A * B * A)) := by simp only [mul_assoc]
    have h2 : S * A = B * T := by dsimp [S, T]; simp only [mul_assoc]
    rw [show D = S * S - t • S from rfl, sub_mul, smul_mul_assoc, h1, h2,
      hT_sq, mul_smul_comm, sub_self]
  have hS_B : S * B = S := by dsimp [S]; rw [mul_assoc, hB_idem]
  have hD_B : D * B = D := by
    dsimp [D]; rw [sub_mul, mul_assoc S S B, hS_B, smul_mul_assoc, hS_B]
  have hD_S : D * S = 0 := by
    calc D * S = D * (B * A * B) := rfl
      _ = (D * B) * A * B := by simp only [mul_assoc]
      _ = (D * A) * B := by rw [hD_B]
      _ = 0 := by rw [hD_A, zero_mul]
  have hD_sq : D * D = 0 := by
    calc D * (S * S - t • S)
        = (D * S) * S - t • (D * S) := by rw [mul_sub, mul_smul_comm, ← mul_assoc D S S]
      _ = 0 := by rw [hD_S, zero_mul, smul_zero, sub_zero]
  have hD_zero : D = 0 := by
    rw [← norm_eq_zero]
    have hnorm : ‖D‖ ^ 2 = 0 := by rw [← hD_sa.norm_mul_self, hD_sq, norm_zero]
    exact sq_eq_zero_iff.mp hnorm
  have hS_sq : S * S = t • S := sub_eq_zero.mp hD_zero
  have hX_star_mul_X : star X * X = S - B * T - T * B + t • T := by
    rw [hX_star]
    have h1 : (B * A) * (A * B) = S := by
      dsimp [S]
      calc B * A * (A * B) = B * (A * A) * B := by simp only [mul_assoc]
        _ = B * A * B := by rw [hA_idem]
    have h2 : (B * A) * T = B * T := by
      dsimp [T]
      calc B * A * (A * B * A) = B * (A * A) * B * A := by simp only [mul_assoc]
        _ = B * (A * B * A) := by rw [hA_idem]; simp only [mul_assoc]
    have h3 : T * (A * B) = T * B := by
      dsimp [T]
      calc A * B * A * (A * B) = A * B * (A * A) * B := by simp only [mul_assoc]
        _ = A * B * A * B := by rw [hA_idem]
    calc (B * A - T) * (A * B - T)
        = (B * A) * (A * B) - (B * A) * T - T * (A * B) + T * T := by noncomm_ring
      _ = S - B * T - T * B + t • T := by rw [h1, h2, h3, hT_sq]
  have hX_star_T_X : star X * T * X = t • (star X * X) := by
    rw [hX_star_mul_X, hX_star]
    have hBA_T : (B * A) * T = B * T := by
      dsimp [T]
      calc B * A * (A * B * A) = B * (A * A) * B * A := by simp only [mul_assoc]
        _ = B * (A * B * A) := by rw [hA_idem]; simp only [mul_assoc]
    have hBT_AB : (B * T) * (A * B) = S * S := by
      dsimp [T, S]
      calc B * (A * B * A) * (A * B)
          = B * A * B * (A * A) * B := by simp only [mul_assoc]
        _ = B * A * (B * B) * A * B := by rw [hA_idem, hB_idem]
        _ = (B * A * B) * (B * A * B) := by simp only [mul_assoc]
    have hBT_T : (B * T) * T = t • (B * T) := by rw [mul_assoc, hT_sq, mul_smul_comm]
    have hTT_AB : (T * T) * (A * B) = t • (T * B) := by
      have hT_AB' : T * (A * B) = T * B := by
        dsimp [T]
        calc A * B * A * (A * B) = A * B * (A * A) * B := by simp only [mul_assoc]
          _ = A * B * A * B := by rw [hA_idem]
      rw [hT_sq, smul_mul_assoc, hT_AB']
    have hTT_T : (T * T) * T = t • (t • T) := by rw [hT_sq, smul_mul_assoc, hT_sq]
    calc (B * A - T) * T * (A * B - T)
        = (B * T - T * T) * (A * B - T) := by rw [sub_mul, hBA_T]
      _ = (B * T) * (A * B) - (B * T) * T - (T * T) * (A * B) + (T * T) * T := by noncomm_ring
      _ = t • S - t • (B * T) - t • (T * B) + t • (t • T) := by
          rw [hBT_AB, hS_sq, hBT_T, hTT_AB, hTT_T]
      _ = t • (S - B * T - T * B + t • T) := by simp only [smul_add, smul_sub]
  set H : E →L[ℂ] E := (X - star X) * star (X - star X)
  have hH_eq : H = X * star X + star X * X := by
    have h_star_K : star (X - star X) = star X - X := by
      rw [sub_eq_add_neg, star_add, star_neg, star_star, ← sub_eq_add_neg]
    calc H = (X - star X) * star (X - star X) := rfl
      _ = (X - star X) * (star X - X) := by rw [h_star_K]
      _ = X * star X - X * X - star X * star X + star X * X := by noncomm_ring
      _ = X * star X + star X * X := by rw [hX_sq, hX_star_sq]; noncomm_ring
  have hH_sa : IsSelfAdjoint H := by
    rw [IsSelfAdjoint, show H = (X - star X) * star (X - star X) from rfl, star_mul, star_star]
  have hH_sq : H * H = (t * (1 - t)) • H := by
    have h1_sq : (X * star X) * (X * star X) = (t * (1 - t)) • (X * star X) := by
      rw [hX_mul_star, smul_mul_assoc, mul_smul_comm, hT_sq, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    have h2_sq : (star X * X) * (star X * X) = (t * (1 - t)) • (star X * X) := by
      calc (star X * X) * (star X * X)
          = star X * (X * star X) * X := by simp only [mul_assoc]
        _ = star X * ((1 - t) • T) * X := by rw [hX_mul_star]
        _ = (1 - t) • (star X * T * X) := by rw [mul_smul_comm, smul_mul_assoc]
        _ = (1 - t) • (t • (star X * X)) := by rw [hX_star_T_X]
        _ = (t * (1 - t)) • (star X * X) := by rw [smul_smul, mul_comm]
    have h12 : (X * star X) * (star X * X) = 0 := by
      calc (X * star X) * (star X * X)
          = X * (star X * star X) * X := by simp only [mul_assoc]
        _ = 0 := by rw [hX_star_sq, mul_zero, zero_mul]
    have h21 : (star X * X) * (X * star X) = 0 := by
      calc (star X * X) * (X * star X)
          = star X * (X * X) * star X := by simp only [mul_assoc]
        _ = 0 := by rw [hX_sq, mul_zero, zero_mul]
    calc H * H
        = (X * star X + star X * X) * (X * star X + star X * X) := by rw [hH_eq]
      _ = (X * star X) * (X * star X) + (X * star X) * (star X * X) +
          (star X * X) * (X * star X) + (star X * X) * (star X * X) := by noncomm_ring
      _ = (t * (1 - t)) • (X * star X) + 0 + 0 + (t * (1 - t)) • (star X * X) := by
          rw [h1_sq, h12, h21, h2_sq]
      _ = (t * (1 - t)) • (X * star X + star X * X) := by
          rw [add_zero, add_zero, ← smul_add]
      _ = (t * (1 - t)) • H := by rw [← hH_eq]
  have ht_pos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
  have hH_ne : H ≠ 0 := by
    have hX_T : X * T = 0 := by
      rw [show X = A * B - T from rfl, sub_mul, hAB_T, sub_self]
    have hT_X_star : T * star X = 0 := by
      have := congr_arg star hX_T
      simpa [star_mul, hT_sa.star_eq] using this
    have hTH : T * H = (t * (1 - t)) • T := by
      rw [hH_eq, mul_add, hX_mul_star, mul_smul_comm, hT_sq, smul_smul,
        ← mul_assoc, hT_X_star, zero_mul, add_zero, mul_comm (1 - t) t]
    intro h0
    rw [h0, mul_zero] at hTH
    exact hT_ne ((smul_eq_zero.mp hTH.symm).resolve_left ht_pos.ne')
  have hH_norm : ‖H‖ = t * (1 - t) :=
    norm_eq_of_isSelfAdjoint_sq_eq_smul hH_sa hH_ne ht_pos hH_sq
  have hK_sq : ‖A * B - B * A‖ ^ 2 = t * (1 - t) := by
    calc ‖A * B - B * A‖ ^ 2
        = ‖X - star X‖ ^ 2 := by rw [hK_eq]
      _ = ‖X - star X‖ * ‖X - star X‖ := sq _
      _ = ‖H‖ := CStarRing.norm_self_mul_star.symm
      _ = t * (1 - t) := hH_norm
  rw [← Real.sqrt_sq (norm_nonneg (A * B - B * A)), hK_sq]

/-! ### Centered pinching operators on `HelperRigidity.pinchOp` -/

private noncomputable def idVec {ι : Type*} [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι => if p.1 = p.2 then (1 : ℂ) else 0)

private lemma idVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (k l : ι) :
    (idVec : EuclideanSpace ℂ (ι × ι)) (k, l) = if k = l then (1 : ℂ) else 0 := rfl

private lemma sum_atom_eq_idVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    ∑ i : ι, atom A i = idVec := by
  have hA_right : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  ext ⟨k, l⟩
  have hsum : (∑ i : ι, atom A i) (k, l) = ∑ i : ι, atom A i (k, l) := by
    simp [WithLp.ofLp_sum]
  rw [hsum, idVec_apply]
  have hmul : (∑ i : ι, atom A i (k, l)) = (A * Aᴴ) k l := by
    simp [atom_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hmul, hA_right, Matrix.one_apply]

private lemma inner_idVec_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ⟪(idVec : EuclideanSpace ℂ (ι × ι)), atom A i⟫_ℂ = 1 := by
  rw [← sum_atom_eq_idVec A hA, sum_inner]
  have hterm : ∀ j : ι, ⟪atom A j, atom A i⟫_ℂ = if j = i then (1 : ℂ) else 0 := fun j =>
    inner_atom_self_eq_ite A hA j i
  simp_rw [hterm]
  simp

private lemma inner_atom_idVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ⟪atom A i, (idVec : EuclideanSpace ℂ (ι × ι))⟫_ℂ = 1 := by
  rw [← inner_conj_symm, inner_idVec_atom A hA i, map_one]

private lemma inner_idVec_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ⟪(idVec : EuclideanSpace ℂ (ι × ι)), idVec⟫_ℂ = (Fintype.card ι : ℂ) := by
  have h1 : (1 : Matrix ι ι ℂ)ᴴ * (1 : Matrix ι ι ℂ) = 1 := by simp
  have hterm : ∀ i : ι, ⟪atom (1 : Matrix ι ι ℂ) i, idVec⟫_ℂ = 1 := fun i =>
    inner_atom_idVec (1 : Matrix ι ι ℂ) h1 i
  calc
    ⟪(idVec : EuclideanSpace ℂ (ι × ι)), idVec⟫_ℂ
        = ⟪∑ i : ι, atom (1 : Matrix ι ι ℂ) i, idVec⟫_ℂ :=
          congrArg (fun v => ⟪v, (idVec : EuclideanSpace ℂ (ι × ι))⟫_ℂ)
            (sum_atom_eq_idVec (1 : Matrix ι ι ℂ) h1).symm
    _ = ∑ i : ι, ⟪atom (1 : Matrix ι ι ℂ) i, idVec⟫_ℂ := by rw [sum_inner]
    _ = ∑ _i : ι, (1 : ℂ) := by simp_rw [hterm]
    _ = (Fintype.card ι : ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma pinchOp_isSymmetric {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪pinchOp A x, y⟫_ℂ = ⟪x, pinchOp A y⟫_ℂ := by
  rw [pinchOp_apply, pinchOp_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

private lemma pinchOp_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A (pinchOp A x) = pinchOp A x := by
  rw [pinchOp_apply A x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, pinchOp_apply_atom_self A hA i]

private lemma pinchOp_idVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    pinchOp A idVec = idVec := by
  rw [← sum_atom_eq_idVec A hA, map_sum]
  refine Finset.sum_congr rfl fun i _ => pinchOp_apply_atom_self A hA i

private lemma inner_idVec_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ (ι × ι)) :
    ⟪idVec, pinchOp A x⟫_ℂ = ⟪idVec, x⟫_ℂ := by
  rw [← pinchOp_isSymmetric, pinchOp_idVec A hA]

private noncomputable def depol {ι : Type*} [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  ((Fintype.card ι : ℂ)⁻¹) •
    (innerSL ℂ (idVec : EuclideanSpace ℂ (ι × ι))).smulRight idVec

private lemma depol_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : EuclideanSpace ℂ (ι × ι)) :
    depol z = (⟪(idVec : EuclideanSpace ℂ (ι × ι)), z⟫_ℂ / (Fintype.card ι : ℂ)) • idVec := by
  simp [depol, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul, div_eq_inv_mul]

private noncomputable def centered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  pinchOp A - depol

private lemma centered_isSelfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : IsSelfAdjoint (centered A) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪pinchOp A x - depol x, y⟫_ℂ = ⟪x, pinchOp A y - depol y⟫_ℂ
  rw [inner_sub_left, inner_sub_right]
  refine congrArg₂ (· - ·) (pinchOp_isSymmetric A x y) ?_
  rw [depol_apply, depol_apply, inner_smul_left, inner_smul_right,
    map_div₀, map_natCast, inner_conj_symm]
  ring

private lemma depol_mul_depol {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    (depol (ι := ι)) * depol = depol := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  refine ContinuousLinearMap.ext fun z => ?_
  change depol (depol z) = depol z
  rw [depol_apply (depol z), depol_apply z, inner_smul_right, inner_idVec_self,
    div_mul_cancel₀ _ hn]

private lemma pinchOp_mul_depol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    pinchOp A * depol = depol := by
  refine ContinuousLinearMap.ext fun z => ?_
  change pinchOp A (depol z) = depol z
  rw [depol_apply, map_smul, pinchOp_idVec A hA]

private lemma depol_mul_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    depol * pinchOp A = depol := by
  refine ContinuousLinearMap.ext fun z => ?_
  change depol (pinchOp A z) = depol z
  rw [depol_apply, depol_apply, inner_idVec_pinchOp A hA z]

private lemma pinchOp_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    pinchOp A * pinchOp A = pinchOp A :=
  ContinuousLinearMap.ext fun z => pinchOp_idem A hA z

private lemma centered_mul_self {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    centered A * centered A = centered A := by
  calc centered A * centered A
      = (pinchOp A - depol) * (pinchOp A - depol) := rfl
    _ = pinchOp A * pinchOp A - pinchOp A * depol - (depol * pinchOp A - depol * depol) := by
        rw [sub_mul, mul_sub, mul_sub]
    _ = pinchOp A - depol - (depol - depol) := by
        rw [pinchOp_mul_self A hA, pinchOp_mul_depol A hA,
          depol_mul_pinchOp A hA, depol_mul_depol]
    _ = centered A := by rw [sub_self, sub_zero]; rfl

private lemma centered_mul_centered {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    centered A * centered B = pinchOp A * pinchOp B - depol := by
  calc centered A * centered B
      = (pinchOp A - depol) * (pinchOp B - depol) := rfl
    _ = pinchOp A * pinchOp B - pinchOp A * depol - (depol * pinchOp B - depol * depol) := by
        rw [sub_mul, mul_sub, mul_sub]
    _ = pinchOp A * pinchOp B - depol - (depol - depol) := by
        rw [pinchOp_mul_depol A hA, depol_mul_pinchOp B hB, depol_mul_depol]
    _ = pinchOp A * pinchOp B - depol := by rw [sub_self, sub_zero]

private lemma centered_mul_centered_mul_centered {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    centered A * centered B * centered A = pinchOp A * pinchOp B * pinchOp A - depol := by
  rw [centered_mul_centered A B hA hB]
  calc
    (pinchOp A * pinchOp B - depol) * (pinchOp A - depol)
        = (pinchOp A * pinchOp B) * pinchOp A - (pinchOp A * pinchOp B) * depol -
          (depol * pinchOp A - depol * depol) := by rw [sub_mul, mul_sub, mul_sub]
    _ = pinchOp A * pinchOp B * pinchOp A - pinchOp A * (pinchOp B * depol) -
          (depol - depol) := by
          rw [mul_assoc (pinchOp A) (pinchOp B) depol, depol_mul_pinchOp A hA, depol_mul_depol]
    _ = pinchOp A * pinchOp B * pinchOp A - depol := by
          rw [pinchOp_mul_depol B hB, pinchOp_mul_depol A hA, sub_self, sub_zero]

private lemma centered_mul_pinchOp_self {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    centered A * pinchOp A = centered A := by
  calc centered A * pinchOp A
      = (pinchOp A - depol) * pinchOp A := rfl
    _ = pinchOp A * pinchOp A - depol * pinchOp A := sub_mul _ _ _
    _ = centered A := by rw [pinchOp_mul_self A hA, depol_mul_pinchOp A hA]; rfl

private lemma centered_one_mixedW_one_atom (q : ℕ) [Fact q.Prime] (j : MixedIdx q) :
    (centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * centered (mixedW q) *
        centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ))
      (atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) =
      ∑ i : MixedIdx q, ((MW q i j : ℝ) : ℂ) •
        atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) i := by
  have hI : (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)ᴴ * 1 = 1 := by simp
  have hW : (mixedW q)ᴴ * mixedW q = 1 := mixedW_unitary q
  rw [centered_mul_centered_mul_centered 1 (mixedW q) hI hW]
  change (pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * pinchOp (mixedW q) *
        pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ))
      (atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) -
      depol (atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) = _
  have h1 : (pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * pinchOp (mixedW q) *
        pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ))
      (atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) =
      ∑ i : MixedIdx q, (((PW q * (PW q)ᵀ) i j : ℝ) : ℂ) •
        atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) i := by
    change pinchOp 1 (pinchOp (mixedW q) (pinchOp 1 (atom 1 j))) = _
    rw [pinchOp_apply_atom_self 1 hI j, pinchOp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [pinchOp_apply, inner_sum, Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, inner_atom_atom 1 (mixedW q) i k, inner_atom_atom (mixedW q) 1 k j]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_apply,
      norm_star, Matrix.transpose_apply, PW, mul_comm]
  have h2 : depol (atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) =
      ∑ i : MixedIdx q, (((1 : ℝ) / (2 * (q : ℝ) ^ 3) : ℝ) : ℂ) •
        atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) i := by
    rw [depol_apply, inner_idVec_atom 1 hI j, card_mixedIdx q,
      ← sum_atom_eq_idVec (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) hI, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rfl
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  simp only [MW, Matrix.sub_apply, Matrix.of_apply, Complex.ofReal_sub]

private lemma centered_one_mixedW_one_sq (q : ℕ) [Fact q.Prime] :
    (centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * centered (mixedW q) *
        centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)) *
      (centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * centered (mixedW q) *
        centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)) =
      ((1 : ℝ) / (2 * (q : ℝ))) •
        (centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * centered (mixedW q) *
          centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)) := by
  have hI : (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)ᴴ * 1 = 1 := by simp
  set T := centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * centered (mixedW q) *
      centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)
  have hT_pinch_op : T * pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) = T := by
    dsimp [T]
    rw [mul_assoc, centered_mul_pinchOp_self 1 hI]
  have hT_pinch : ∀ x, T (pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) x) = T x := fun x =>
    congr_arg (fun L => L x) hT_pinch_op
  have hsq_atom : ∀ j : MixedIdx q,
      (T * T) (atom 1 j) = (((1 : ℝ) / (2 * (q : ℝ))) • T) (atom 1 j) := by
    intro j
    change T (T (atom 1 j)) = ((1 : ℝ) / (2 * (q : ℝ))) • T (atom 1 j)
    rw [centered_one_mixedW_one_atom q j, map_sum]
    have hstep : ∀ i : MixedIdx q,
        T (((MW q i j : ℝ) : ℂ) • atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) i) =
          ∑ k : MixedIdx q, (((MW q i j : ℝ) : ℂ) * ((MW q k i : ℝ) : ℂ)) •
            atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) k := by
      intro i
      rw [map_smul, centered_one_mixedW_one_atom q i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
    rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, ← smul_assoc, Complex.real_smul]
    congr 1
    have hmul : (MW q * MW q) k j = ((1 : ℝ) / (2 * (q : ℝ))) * MW q k j := by
      simp only [MW_mul_MW (q := q), Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ i : MixedIdx q, ((MW q i j : ℝ) : ℂ) * ((MW q k i : ℝ) : ℂ)
          = ∑ i : MixedIdx q, (((MW q k i * MW q i j : ℝ)) : ℂ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Complex.ofReal_mul, mul_comm]
      _ = (((∑ i : MixedIdx q, MW q k i * MW q i j : ℝ)) : ℂ) := by rw [Complex.ofReal_sum]
      _ = (((MW q * MW q) k j : ℝ) : ℂ) := by rw [Matrix.mul_apply]
      _ = ((((1 : ℝ) / (2 * (q : ℝ))) * MW q k j : ℝ) : ℂ) := by rw [hmul]
      _ = (((1 : ℝ) / (2 * (q : ℝ)) : ℝ) : ℂ) * ((MW q k j : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul]
  refine ContinuousLinearMap.ext fun z => ?_
  calc
    (T * T) z = T (T z) := rfl
    _ = T (T (pinchOp 1 z)) := by rw [hT_pinch z]
    _ = (T * T) (pinchOp 1 z) := rfl
    _ = (T * T) (∑ j : MixedIdx q, ⟪atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j, z⟫_ℂ •
          atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) := by rw [pinchOp_apply]
    _ = ∑ j : MixedIdx q, ⟪atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j, z⟫_ℂ •
          (T * T) (atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
    _ = ∑ j : MixedIdx q, ⟪atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j, z⟫_ℂ •
          (((1 : ℝ) / (2 * (q : ℝ))) • T) (atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hsq_atom j]
    _ = (((1 : ℝ) / (2 * (q : ℝ))) • T)
          (∑ j : MixedIdx q, ⟪atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j, z⟫_ℂ •
            atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
    _ = (((1 : ℝ) / (2 * (q : ℝ))) • T) (pinchOp 1 z) := by rw [← pinchOp_apply]
    _ = ((1 : ℝ) / (2 * (q : ℝ))) • T (pinchOp 1 z) := rfl
    _ = ((1 : ℝ) / (2 * (q : ℝ))) • T z := by rw [hT_pinch z]
    _ = (((1 : ℝ) / (2 * (q : ℝ))) • T) z := rfl

private lemma centered_one_mixedW_one_ne_zero (q : ℕ) [Fact q.Prime] :
    (centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * centered (mixedW q) *
        centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)) ≠ 0 := by
  intro hT
  apply MW_ne_zero (q := q)
  ext i j
  have hI : (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)ᴴ * 1 = 1 := by simp
  have h0 :
      (centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * centered (mixedW q) *
        centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ))
        (atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) j) = 0 := by
    rw [hT]; rfl
  rw [centered_one_mixedW_one_atom q j] at h0
  have hinner :
      ⟪atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) i,
        ∑ k : MixedIdx q, ((MW q k j : ℝ) : ℂ) •
          atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) k⟫_ℂ = 0 := by
    rw [h0, inner_zero_right]
  rw [inner_sum] at hinner
  have hterm : ∀ k : MixedIdx q,
      ⟪atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) i,
        ((MW q k j : ℝ) : ℂ) • atom (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) k⟫_ℂ =
        if i = k then ((MW q k j : ℝ) : ℂ) else 0 := by
    intro k
    rw [inner_smul_right, inner_atom_self_eq_ite 1 hI i k]
    split_ifs <;> simp
  simp_rw [hterm] at hinner
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hinner
  exact Complex.ofReal_eq_zero.mp hinner

theorem norm_pinchOp_commutator_mixedW_eq (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * pinchOp (mixedW q) -
      pinchOp (mixedW q) * pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)‖ =
      Real.sqrt ((1 / (2 * (q : ℝ))) * (1 - 1 / (2 * (q : ℝ)))) := by
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.one_lt
  have ht0 : 0 < (1 : ℝ) / (2 * (q : ℝ)) := div_pos one_pos (by linarith)
  have ht1 : (1 : ℝ) / (2 * (q : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hI : (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)ᴴ * 1 = 1 := by simp
  have hW : (mixedW q)ᴴ * mixedW q = 1 := mixedW_unitary q
  have hcomm_eq :
      centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * centered (mixedW q) -
        centered (mixedW q) * centered (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) =
      pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * pinchOp (mixedW q) -
        pinchOp (mixedW q) * pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) := by
    rw [centered_mul_centered 1 (mixedW q) hI hW, centered_mul_centered (mixedW q) 1 hW hI]
    abel
  rw [← hcomm_eq]
  exact norm_commutator_of_projections
    (centered_isSelfAdjoint (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ))
    (centered_isSelfAdjoint (mixedW q))
    (centered_mul_self (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) hI)
    (centered_mul_self (mixedW q) hW)
    ht0 ht1
    (centered_one_mixedW_one_ne_zero q)
    (centered_one_mixedW_one_sq q)

theorem norm_pinchOp_commutator_mixedW_le (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * pinchOp (mixedW q) -
      pinchOp (mixedW q) * pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)‖ ≤
      1 / Real.sqrt (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  rw [norm_pinchOp_commutator_mixedW_eq q]
  have hle : (1 / (2 * (q : ℝ))) * (1 - 1 / (2 * (q : ℝ))) ≤ 1 / (q : ℝ) := by
    have h1 : 0 ≤ 1 / (2 * (q : ℝ)) := by positivity
    have h2 : 1 - 1 / (2 * (q : ℝ)) ≤ 1 := by linarith
    have h3 : (1 / (2 * (q : ℝ))) * (1 - 1 / (2 * (q : ℝ))) ≤ 1 / (2 * (q : ℝ)) := by
      nlinarith
    have h4 : 1 / (2 * (q : ℝ)) ≤ 1 / (q : ℝ) :=
      one_div_le_one_div_of_le hq_pos (by linarith)
    linarith
  calc
    Real.sqrt ((1 / (2 * (q : ℝ))) * (1 - 1 / (2 * (q : ℝ))))
        ≤ Real.sqrt (1 / (q : ℝ)) := Real.sqrt_le_sqrt hle
    _ = 1 / Real.sqrt (q : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-! ### Unconditional modulus-asymmetry lower bound across all independent permutations -/

theorem flat_row_asymmetry_eq (q : ℕ) [Fact q.Prime]
    (α β : Equiv.Perm (MixedIdx q)) (i : MixedIdx q) (hflat : (α i).1 = false) :
    ∑ j : MixedIdx q, (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2 =
      1 - 1 / Real.sqrt (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hsqrtq_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hW := mixedW_unitary q
  let c : ℝ := 1 / (Real.sqrt 2 * (q : ℝ) * Real.sqrt (q : ℝ))
  have hflat_val : ∀ j : MixedIdx q, ‖mixedW q (α i) (β j)‖ = c := by
    intro j
    have hαi : α i = (false, (α i).2) := Prod.ext hflat rfl
    rw [hαi]
    exact norm_mixedW_flat q (α i).2 (β j)
  have hrow : ∑ j : MixedIdx q, ‖mixedW q (α i) (β j)‖ ^ 2 = 1 := by
    rw [Equiv.sum_comp β (fun x => ‖mixedW q (α i) x‖ ^ 2)]
    exact sum_norm_sq_row_unitary (mixedW q) hW (α i)
  have hcol : ∑ j : MixedIdx q, ‖mixedW q (α j) (β i)‖ ^ 2 = 1 := by
    rw [Equiv.sum_comp α (fun x => ‖mixedW q x (β i)‖ ^ 2)]
    exact sum_norm_sq_col_unitary (mixedW q) hW (β i)
  have hl1 : ∑ j : MixedIdx q, ‖mixedW q (α j) (β i)‖ =
      ((q : ℝ) + (q : ℝ) * Real.sqrt (q : ℝ)) / Real.sqrt 2 := by
    rw [Equiv.sum_comp α (fun x => ‖mixedW q x (β i)‖)]
    exact sum_norm_col_mixedW q (β i)
  have hexpand : ∀ j : MixedIdx q,
      (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2 =
        ‖mixedW q (α i) (β j)‖ ^ 2 + ‖mixedW q (α j) (β i)‖ ^ 2 -
        2 * c * ‖mixedW q (α j) (β i)‖ := by
    intro j
    rw [hflat_val j]
    ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hrow, hcol, hl1]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hsqrtq_ne : Real.sqrt (q : ℝ) ≠ 0 := hsqrtq_pos.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  dsimp only [c]
  field_simp [hq_ne, hsqrtq_ne, hsqrt2_ne]
  nlinarith [hsq2]

theorem mixed_affine_modulus_asymmetry (q : ℕ) [Fact q.Prime]
    (α β : Equiv.Perm (MixedIdx q)) :
    (Fintype.card (MixedIdx q) : ℝ) / 10 <
      ∑ i : MixedIdx q, ∑ j : MixedIdx q,
        (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2 := by
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsqrtq_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  let S : Finset (MixedIdx q) := Finset.univ.filter fun i => (α i).1 = false
  have hS_card : S.card = q ^ 3 := by
    have hbij : S.card = (Finset.univ.filter fun p : MixedIdx q => p.1 = false).card := by
      refine Finset.card_bij (fun i _ => α i) ?_ ?_ ?_
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact α.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨α.symm p, ?_, α.apply_symm_apply p⟩
        simp [S, hp]
    rw [hbij]
    have heq : (Finset.univ.filter fun p : MixedIdx q => p.1 = false) =
        Finset.univ.image (fun a : Idx q => (false, a)) := by
      ext ⟨r, a⟩
      cases r <;> simp
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      Finset.card_univ, card_idx]
  have hsum_ge :
      (S.card : ℝ) * (1 - 1 / Real.sqrt (q : ℝ)) ≤
        ∑ i : MixedIdx q, ∑ j : MixedIdx q,
          (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2 := by
    have hsub : ∑ i ∈ S, ∑ j : MixedIdx q,
          (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2 ≤
        ∑ i : MixedIdx q, ∑ j : MixedIdx q,
          (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun i =>
        Finset.sum_nonneg fun j _ => sq_nonneg _
    have hS_eq : ∑ i ∈ S, ∑ j : MixedIdx q,
          (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2 =
        (S.card : ℝ) * (1 - 1 / Real.sqrt (q : ℝ)) := by
      calc
        ∑ i ∈ S, ∑ j : MixedIdx q,
            (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2
            = ∑ _i ∈ S, (1 - 1 / Real.sqrt (q : ℝ)) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact flat_row_asymmetry_eq q α β i hi
        _ = (S.card : ℝ) * (1 - 1 / Real.sqrt (q : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hgap : (1 / 5 : ℝ) < 1 - 1 / Real.sqrt (q : ℝ) := by
    have hsqrtq_gt : (5 / 4 : ℝ) < Real.sqrt (q : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hinv : 1 / Real.sqrt (q : ℝ) < 4 / 5 := by
      rw [div_lt_iff₀ hsqrtq_pos]
      linarith
    linarith
  have hcard : (Fintype.card (MixedIdx q) : ℝ) = 2 * ((q : ℝ) ^ 3) := by
    rw [card_mixedIdx]
    push_cast
    ring
  have hS_real : (S.card : ℝ) = (q : ℝ) ^ 3 := by
    rw [hS_card]
    push_cast
    ring
  have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := pow_pos hq_pos 3
  have hstrict : (Fintype.card (MixedIdx q) : ℝ) / 10 <
      (S.card : ℝ) * (1 - 1 / Real.sqrt (q : ℝ)) := by
    rw [hcard, hS_real]
    nlinarith
  linarith

/-! ### Main theorem: unconditional common-basis strict gap above `3 / 4` -/

theorem mixed_affine_common_basis_gap (q : ℕ) [Fact q.Prime] (hq : 10 ^ 8 ≤ q) :
    (mixedW q)ᴴ * mixedW q = 1 ∧
    ‖pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * pinchOp (mixedW q) -
      pinchOp (mixedW q) * pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)‖ ≤
      1 / Real.sqrt (q : ℝ) ∧
    ∀ B : Matrix (MixedIdx q) (MixedIdx q) ℂ, Bᴴ * B = 1 →
      3 / 4 + 1 / 10000 <
        max ‖pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) - pinchOp B‖
          ‖pinchOp (mixedW q) - pinchOp B‖ ^ 2 := by
  refine ⟨mixedW_unitary q, norm_pinchOp_commutator_mixedW_le q, ?_⟩
  intro B hB
  refine common_basis_gap_of_modulus_asymmetry (mixedW q) (mixedW_unitary q)
    (t := 1 / 10000) (by norm_num) (by norm_num)
    (norm_mixedW_le_sq q hq) ?_ B hB
  intro α β
  have h := mixed_affine_modulus_asymmetry q α β
  linarith

end HelperMixedAffine
