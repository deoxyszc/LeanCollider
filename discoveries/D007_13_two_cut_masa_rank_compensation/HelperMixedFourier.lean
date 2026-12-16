import HelperRankTransport

/-!
# Mixed-Rank Two-Color Fourier Repair (`HelperMixedFourier`)

Reuses the multiscale Fourier-coupled unitary family `U m q = W m q * H m q` from D-007.12,
and constructs the mixed-rank commuting MASA repair `(D_mix q, G_mix q)` on `U 2 q` with
`K_mix q = diag(W_block 2 q 0 * W_block 2 q 1, 1)`, achieving exact `Pr(r = 1) = Pr(r = q^2) = 1/2`
and `repairDist (U 2 q) (D_mix q) (G_mix q) ^ 2 ≤ 1 - (1 - 1 / Real.sqrt q) ^ 2 / 4`
for every prime `q`.
-/

namespace HelperMixedFourier

open scoped BigOperators Matrix InnerProductSpace
open HelperRankTransport


/-! ### Section 2: Index Types and Cardinalities -/

abbrev Idx (q : ℕ) := ZMod q × ZMod q × ZMod q
abbrev Idx2 (q : ℕ) := Idx q × Idx q

/-- Block index of dimension `q^(6m - 3) = q^3 * (q^6)^(m - 1)` for `m ≥ 1`. -/
abbrev BlockIdx (m q : ℕ) := Idx q × (Fin (m - 1) → Idx2 q)

/-- Full space index of dimension `n = m * q^(6m - 3)`. -/
abbrev MultiscaleIdx (m q : ℕ) := Fin m × BlockIdx m q

local instance (q : ℕ) [Fact q.Prime] : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩

noncomputable instance instDecidableEqBlockIdx (m q : ℕ) : DecidableEq (BlockIdx m q) :=
  Classical.decEq _

noncomputable instance instDecidableEqMultiscaleIdx (m q : ℕ) : DecidableEq (MultiscaleIdx m q) :=
  Classical.decEq _

lemma card_idx (q : ℕ) [Fact q.Prime] : Fintype.card (Idx q) = q ^ 3 := by
  simp only [Idx, Fintype.card_prod, ZMod.card]
  ring

lemma card_idx2 (q : ℕ) [Fact q.Prime] : Fintype.card (Idx2 q) = q ^ 6 := by
  rw [Fintype.card_prod, card_idx]
  ring

lemma card_blockIdx (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    Fintype.card (BlockIdx m q) = q ^ (6 * m - 3) := by
  rw [Fintype.card_prod, card_idx, Fintype.card_fun, Fintype.card_fin, card_idx2, ← pow_mul,
    ← pow_add]
  congr 1
  omega

lemma card_multiscaleIdx (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    Fintype.card (MultiscaleIdx m q) = m * q ^ (6 * m - 3) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_blockIdx m q hm]

/-! ### Section 3: Affine `A0`, Tensor Square `A`, and Symplectic Fourier `F` -/

private lemma norm_stdAddChar {q : ℕ} [Fact q.Prime] (a : ZMod q) :
    ‖ZMod.stdAddChar (N := q) a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle a).norm_coe

private lemma conj_stdAddChar {q : ℕ} [Fact q.Prime] (a : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar (N := q) a) = ZMod.stdAddChar (N := q) (-a) := by
  have hnorm : ‖ZMod.stdAddChar (N := q) a‖ = 1 := norm_stdAddChar a
  rw [← Complex.inv_eq_conj hnorm, ← AddChar.map_neg_eq_inv]

/-- Hermitian affine-plane unitary `A₀((x,y,r),(u,v,s)) = q⁻¹ 1_{y+v=xu} χ(ru-sx)`. -/
noncomputable def A0 (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℂ :=
  fun a b =>
    if a.2.1 + b.2.1 = a.1 * b.1 then
      ZMod.stdAddChar (N := q) (a.2.2 * b.1 - b.2.2 * a.1) / (q : ℂ)
    else 0

/-- Tensor square `A = A₀ ⊗ A₀` on `Idx2 q` of order `q⁶`. -/
noncomputable def A (q : ℕ) [Fact q.Prime] : Matrix (Idx2 q) (Idx2 q) ℂ :=
  fun a b => A0 q a.1 b.1 * A0 q a.2 b.2

/-- Standard 3D dot product on `Idx q = (ZMod q)³`. -/
def sympDot {q : ℕ} (x y : Idx q) : ZMod q :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

/-- 6D symplectic Fourier matrix `F((x,y),(u,v)) = q⁻³ χ(x·v - y·u)` on `Idx2 q`. -/
noncomputable def F (q : ℕ) [Fact q.Prime] : Matrix (Idx2 q) (Idx2 q) ℂ :=
  fun a b =>
    ZMod.stdAddChar (N := q) (sympDot a.1 b.2 - sympDot a.2 b.1) / (q : ℂ) ^ 3

theorem A0_conjTranspose (q : ℕ) [Fact q.Prime] : (A0 q)ᴴ = A0 q := by
  ext ⟨x, y, r⟩ ⟨u, v, s⟩
  simp only [Matrix.conjTranspose_apply, A0]
  have hcond : (v + y = u * x) ↔ (y + v = x * u) := by
    rw [add_comm v y, mul_comm u x]
  by_cases h : y + v = x * u
  · have h' : v + y = u * x := hcond.mpr h
    simp only [h, h', ↓reduceIte, star_div₀, Complex.star_def, conj_stdAddChar, map_natCast]
    congr 2; ring
  · have h' : ¬(v + y = u * x) := fun hc => h (hcond.mp hc)
    simp [h, h']

theorem A0_unitary (q : ℕ) [Fact q.Prime] : (A0 q)ᴴ * A0 q = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext ⟨u, v, s⟩ ⟨u', v', s'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A0, Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod q,
      (∑ y : ZMod q, ∑ r : ZMod q,
        star (if y + v = x * u then ZMod.stdAddChar (N := q) (r * u - s * x) / (q : ℂ) else 0) *
        (if y + v' = x * u' then ZMod.stdAddChar (N := q) (r * u' - s' * x) / (q : ℂ) else 0)) =
      if x * u - v + v' = x * u' then
        (ZMod.stdAddChar (N := q) ((s - s') * x) / (q : ℂ) ^ 2) *
          ∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (u' - u))
      else 0 := by
    intro x
    rw [Finset.sum_eq_single (x * u - v)]
    · have h1 : (x * u - v) + v = x * u := sub_add_cancel _ _
      simp only [h1, ↓reduceIte]
      by_cases h2 : x * u - v + v' = x * u'
      · simp only [h2, ↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Complex.star_def, map_div₀, map_natCast, conj_stdAddChar]
        have hadd :
            ZMod.stdAddChar (N := q) (-(r * u - s * x)) *
              ZMod.stdAddChar (N := q) (r * u' - s' * x) =
            ZMod.stdAddChar (N := q) ((s - s') * x) *
              ZMod.stdAddChar (N := q) (r * (u' - u)) := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1; ring
        calc (ZMod.stdAddChar (N := q) (-(r * u - s * x)) / (q : ℂ)) *
              (ZMod.stdAddChar (N := q) (r * u' - s' * x) / (q : ℂ))
            = (ZMod.stdAddChar (N := q) (-(r * u - s * x)) *
                ZMod.stdAddChar (N := q) (r * u' - s' * x)) / (q : ℂ) ^ 2 := by ring
          _ = (ZMod.stdAddChar (N := q) ((s - s') * x) *
                ZMod.stdAddChar (N := q) (r * (u' - u))) / (q : ℂ) ^ 2 := by rw [hadd]
          _ = (ZMod.stdAddChar (N := q) ((s - s') * x) / (q : ℂ) ^ 2) *
                ZMod.stdAddChar (N := q) (r * (u' - u)) := by ring
      · simp [h2]
    · intro y _ hy
      have hne : y + v ≠ x * u := fun h => hy (eq_sub_of_add_eq h)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  by_cases hu : u = u'
  · subst hu
    have hrsum : (∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (u - u))) = (q : ℂ) := by
      simp [sub_self, ZMod.card]
    simp only [hrsum]
    by_cases hv : v = v'
    · subst hv
      have hcond : ∀ x : ZMod q, x * u - v + v = x * u := fun x => sub_add_cancel _ _
      simp only [hcond, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      have hterm : ∀ x : ZMod q,
          (ZMod.stdAddChar (N := q) ((s - s') * x) / (q : ℂ) ^ 2) * (q : ℂ) =
          (1 / (q : ℂ)) * ZMod.stdAddChar (N := q) (x * (s - s')) := by
        intro x; rw [mul_comm (s - s') x]; field_simp
      simp_rw [hterm, ← Finset.mul_sum]
      rw [AddChar.sum_mulShift (s - s') (ZMod.isPrimitive_stdAddChar q)]
      by_cases hs : s = s'
      · subst hs; simp [sub_self, ZMod.card, hq_ne]
      · have hs' : s - s' ≠ 0 := sub_ne_zero.mpr hs
        simp [hs', hs]
    · have hcond : ∀ x : ZMod q, x * u - v + v' ≠ x * u := fun x h => by
        apply hv
        have : -v + v' = 0 := by linear_combination h
        linear_combination -this
      simp only [hcond, ↓reduceIte, Finset.sum_const_zero]
      have hne : (u, v, s) ≠ (u, v', s') := fun h => hv (Prod.mk.inj (Prod.mk.inj h).2).1
      simp [Matrix.one_apply_ne hne]
  · have hu' : u' - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
    have hrsum : (∑ r : ZMod q, ZMod.stdAddChar (N := q) (r * (u' - u))) = 0 := by
      rw [AddChar.sum_mulShift (u' - u) (ZMod.isPrimitive_stdAddChar q)]
      simp [hu']
    simp only [hrsum, mul_zero, ite_self, Finset.sum_const_zero]
    have hne : (u, v, s) ≠ (u', v', s') := fun h => hu (Prod.mk.inj h).1
    simp [Matrix.one_apply_ne hne]

lemma A0_diag_im (q : ℕ) [Fact q.Prime] (a : Idx q) : (A0 q a a).im = 0 := by
  rcases a with ⟨x, y, r⟩
  simp only [A0]
  split_ifs
  · have h0 : r * x - r * x = 0 := sub_self _
    rw [h0, AddChar.map_zero_eq_one]
    simp
  · simp

lemma norm_A0_le (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖A0 q a b‖ ≤ 1 / (q : ℝ) := by
  simp only [A0]
  split_ifs
  · rw [norm_div, norm_stdAddChar, Complex.norm_natCast]
  · rw [norm_zero]; positivity

lemma sum_norm_col_A0 (q : ℕ) [Fact q.Prime] (b : Idx q) :
    ∑ a : Idx q, ‖A0 q a b‖ = (q : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases b with ⟨u, v, s⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod q,
      ∑ p : ZMod q × ZMod q, ‖A0 q (x, p) (u, v, s)‖ = 1 := by
    intro x
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x * u - v)]
    · have h1 : x * u - v + v = x * u := sub_add_cancel _ _
      simp only [A0, h1, ↓reduceIte, norm_div, norm_stdAddChar, Complex.norm_natCast,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hq_ne]
    · intro y _ hy
      have hne : y + v ≠ x * u := fun h => hy (eq_sub_of_add_eq h)
      simp [A0, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

lemma sum_norm_row_A0 (q : ℕ) [Fact q.Prime] (a : Idx q) :
    ∑ b : Idx q, ‖A0 q a b‖ = (q : ℝ) := by
  have h := sum_norm_col_A0 q a
  refine (Finset.sum_congr rfl fun b _ => ?_).trans h
  have hconj := congrFun (congrFun (A0_conjTranspose q) a) b
  simp only [Matrix.conjTranspose_apply] at hconj
  rw [← hconj, norm_star]

theorem A_conjTranspose (q : ℕ) [Fact q.Prime] : (A q)ᴴ = A q := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  have h1 := congrFun (congrFun (A0_conjTranspose q) a1) b1
  have h2 := congrFun (congrFun (A0_conjTranspose q) a2) b2
  simp only [Matrix.conjTranspose_apply, A] at h1 h2 ⊢
  rw [star_mul, mul_comm, h1, h2]

theorem A_unitary (q : ℕ) [Fact q.Prime] : (A q)ᴴ * A q = 1 := by
  have h0 := A0_unitary q
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfactor : ∀ x1 : Idx q,
      (∑ x2 : Idx q, (A q)ᴴ (a1, a2) (x1, x2) * A q (x1, x2) (b1, b2)) =
      ((A0 q)ᴴ a1 x1 * A0 q x1 b1) * ((A0 q)ᴴ * A0 q) a2 b2 := by
    intro x1
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    simp only [Matrix.conjTranspose_apply, A, star_mul]
    ring
  simp_rw [hfactor, ← Finset.sum_mul, ← Matrix.mul_apply, h0]
  by_cases h1 : a1 = b1
  · subst h1
    by_cases h2 : a2 = b2
    · subst h2; simp
    · simp [Matrix.one_apply_ne h2, Matrix.one_apply_ne (show (a1, a2) ≠ (a1, b2) by simpa)]
  · simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne (show (a1, a2) ≠ (b1, b2) by simp [h1])]

lemma A_diag_im (q : ℕ) [Fact q.Prime] (a : Idx2 q) : (A q a a).im = 0 := by
  simp [A, Complex.mul_im, A0_diag_im]

lemma norm_A_le (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    ‖A q a b‖ ≤ 1 / (q : ℝ) ^ 2 := by
  have h1 := norm_A0_le q a.1 b.1
  have h2 := norm_A0_le q a.2 b.2
  calc ‖A q a b‖ = ‖A0 q a.1 b.1‖ * ‖A0 q a.2 b.2‖ := norm_mul _ _
    _ ≤ (1 / (q : ℝ)) * (1 / (q : ℝ)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 1 / (q : ℝ) ^ 2 := by ring

lemma sum_norm_col_A (q : ℕ) [Fact q.Prime] (b : Idx2 q) :
    ∑ a : Idx2 q, ‖A q a b‖ = (q : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a1 : Idx q,
      ∑ a2 : Idx q, ‖A q (a1, a2) b‖ = ‖A0 q a1 b.1‖ * (q : ℝ) := by
    intro a1
    simp_rw [A, norm_mul, ← Finset.mul_sum, sum_norm_col_A0]
  simp_rw [hterm, ← Finset.sum_mul, sum_norm_col_A0]
  ring

lemma sum_norm_row_A (q : ℕ) [Fact q.Prime] (a : Idx2 q) :
    ∑ b : Idx2 q, ‖A q a b‖ = (q : ℝ) ^ 2 := by
  have h := sum_norm_col_A q a
  refine (Finset.sum_congr rfl fun b _ => ?_).trans h
  have hconj := congrFun (congrFun (A_conjTranspose q) a) b
  simp only [Matrix.conjTranspose_apply] at hconj
  rw [← hconj, norm_star]

theorem F_conjTranspose (q : ℕ) [Fact q.Prime] : (F q)ᴴ = F q := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.conjTranspose_apply, F, star_div₀, Complex.star_def, conj_stdAddChar,
    map_pow, map_natCast]
  congr 2
  simp only [sympDot]
  ring

private lemma sum_stdAddChar_sympDot (q : ℕ) [Fact q.Prime] (c : Idx q) :
    ∑ x : Idx q, ZMod.stdAddChar (N := q) (sympDot x c) =
      if c = 0 then (q : ℂ) ^ 3 else 0 := by
  rcases c with ⟨c1, c2, c3⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, sympDot, AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift c3 (ZMod.isPrimitive_stdAddChar q)]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift c2 (ZMod.isPrimitive_stdAddChar q)]
  simp_rw [← Finset.sum_mul]
  rw [AddChar.sum_mulShift c1 (ZMod.isPrimitive_stdAddChar q)]
  by_cases h1 : c1 = 0
  · subst h1
    by_cases h2 : c2 = 0
    · subst h2
      by_cases h3 : c3 = 0
      · subst h3
        simp only [↓reduceIte, ZMod.card, Prod.mk_eq_zero, and_self]
        ring
      · simp [h3]
    · simp [h2]
  · simp [h1]

theorem F_unitary (q : ℕ) [Fact q.Prime] : (F q)ᴴ * F q = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext ⟨u, v⟩ ⟨u', v'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ x y : Idx q,
      (F q)ᴴ (u, v) (x, y) * F q (x, y) (u', v') =
      (1 / (q : ℂ) ^ 6) *
        (ZMod.stdAddChar (N := q) (sympDot x (v' - v)) *
         ZMod.stdAddChar (N := q) (sympDot y (u - u'))) := by
    intro x y
    simp only [Matrix.conjTranspose_apply, F, star_div₀, Complex.star_def, conj_stdAddChar,
      map_pow, map_natCast]
    have hadd :
        ZMod.stdAddChar (N := q) (-(sympDot x v - sympDot y u)) *
          ZMod.stdAddChar (N := q) (sympDot x v' - sympDot y u') =
        ZMod.stdAddChar (N := q) (sympDot x (v' - v)) *
          ZMod.stdAddChar (N := q) (sympDot y (u - u')) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [sympDot, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [div_mul_div_comm, hadd]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_stdAddChar_sympDot q (u - u'), sum_stdAddChar_sympDot q (v' - v)]
  by_cases hu : u = u'
  · subst hu
    by_cases hv : v = v'
    · subst hv
      simp only [sub_self, ↓reduceIte, Matrix.one_apply_eq]
      field_simp [hq_ne]
    · have hv' : v' - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      simp [hv', Matrix.one_apply_ne (show (u, v) ≠ (u, v') by simpa)]
  · have hu' : u - u' ≠ 0 := sub_ne_zero.mpr hu
    simp [hu', Matrix.one_apply_ne (show (u, v) ≠ (u', v') by simp [hu])]

lemma F_diag_im (q : ℕ) [Fact q.Prime] (a : Idx2 q) : (F q a a).im = 0 := by
  rcases a with ⟨x, y⟩
  have h0 : sympDot x y - sympDot y x = 0 := by
    simp only [sympDot]; ring
  simp only [F, h0, AddChar.map_zero_eq_one]
  have hcast : ((q : ℂ) ^ 3) = (((q : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_im]
  simp

lemma norm_F (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    ‖F q a b‖ = 1 / (q : ℝ) ^ 3 := by
  simp only [F, norm_div, norm_stdAddChar, norm_pow, Complex.norm_natCast]

lemma sum_norm_col_F (q : ℕ) [Fact q.Prime] (b : Idx2 q) :
    ∑ a : Idx2 q, ‖F q a b‖ = (q : ℝ) ^ 3 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  simp_rw [norm_F]
  rw [Finset.sum_const, Finset.card_univ, card_idx2, nsmul_eq_mul]
  push_cast
  field_simp [hq_ne]

lemma sum_norm_row_F (q : ℕ) [Fact q.Prime] (a : Idx2 q) :
    ∑ b : Idx2 q, ‖F q a b‖ = (q : ℝ) ^ 3 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  simp_rw [norm_F]
  rw [Finset.sum_const, Finset.card_univ, card_idx2, nsmul_eq_mul]
  push_cast
  field_simp [hq_ne]

/-! ### Section 4: Real Squared-Modulus Matrices and Tensor Centered Mixing -/

noncomputable def P0 (q : ℕ) : Matrix (Idx q) (Idx q) ℝ :=
  fun a b => if a.2.1 + b.2.1 = a.1 * b.1 then 1 / (q : ℝ) ^ 2 else 0

lemma norm_sq_A0_eq_P0 (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖A0 q a b‖ ^ 2 = P0 q a b := by
  simp only [A0, P0]
  split_ifs
  · rw [norm_div, norm_stdAddChar, Complex.norm_natCast, one_div, inv_pow, one_div]
  · simp

lemma P0_transpose (q : ℕ) : (P0 q)ᵀ = P0 q := by
  ext ⟨x, y, r⟩ ⟨u, v, s⟩
  simp only [Matrix.transpose_apply, P0]
  have hcond : (v + y = u * x) ↔ (y + v = x * u) := by
    rw [add_comm v y, mul_comm u x]
  by_cases h : y + v = x * u
  · simp [h, hcond.mpr h]
  · simp [h, show ¬(v + y = u * x) from fun hc => h (hcond.mp hc)]

lemma sum_P0_row (q : ℕ) [Fact q.Prime] (a : Idx q) :
    ∑ b : Idx q, P0 q a b = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases a with ⟨x, y, r⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : ZMod q, ∑ p : ZMod q × ZMod q, P0 q (x, y, r) (u, p) = 1 / (q : ℝ) := by
    intro u
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x * u - y)]
    · have h1 : y + (x * u - y) = x * u := add_sub_cancel _ _
      simp only [P0, h1, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hq_ne]
    · intro v _ hv
      have hne : y + v ≠ x * u := fun h => hv (by linear_combination h)
      simp [P0, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hq_ne]

lemma sum_P0_col (q : ℕ) [Fact q.Prime] (b : Idx q) :
    ∑ a : Idx q, P0 q a b = 1 := by
  have h := sum_P0_row q b
  refine (Finset.sum_congr rfl fun a _ => ?_).trans h
  have hT := congrFun (congrFun (P0_transpose q) b) a
  simpa [Matrix.transpose_apply] using hT

noncomputable def E0 (q : ℕ) : Matrix (Idx q) (Idx q) ℝ :=
  Matrix.of fun _ _ => 1 / (q : ℝ) ^ 3

noncomputable def K0 (q : ℕ) : Matrix (Idx q) (Idx q) ℝ :=
  P0 q - E0 q

noncomputable def M0 (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℝ :=
  P0 q * (P0 q)ᵀ - E0 q

lemma E0_transpose (q : ℕ) : (E0 q)ᵀ = E0 q := by ext a b; rfl

lemma E0_mul_E0 (q : ℕ) [Fact q.Prime] : E0 q * E0 q = E0 q := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext a b
  rw [Matrix.mul_apply]
  simp only [E0, Matrix.of_apply, Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul]
  push_cast
  field_simp [hq_ne]

lemma P0_mul_E0 (q : ℕ) [Fact q.Prime] : P0 q * E0 q = E0 q := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [E0, Matrix.of_apply, ← Finset.sum_mul, sum_P0_row, one_mul]

lemma E0_mul_P0 (q : ℕ) [Fact q.Prime] : E0 q * P0 q = E0 q := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [E0, Matrix.of_apply, ← Finset.mul_sum, sum_P0_col, mul_one]

lemma K0_mul_E0 (q : ℕ) [Fact q.Prime] : K0 q * E0 q = 0 := by
  simp [K0, Matrix.sub_mul, P0_mul_E0, E0_mul_E0]

lemma E0_mul_K0 (q : ℕ) [Fact q.Prime] : E0 q * K0 q = 0 := by
  simp [K0, Matrix.mul_sub, E0_mul_P0, E0_mul_E0]

lemma K0_transpose (q : ℕ) : (K0 q)ᵀ = K0 q := by
  simp [K0, P0_transpose, E0_transpose]

lemma K0_mul_K0 (q : ℕ) [Fact q.Prime] : K0 q * K0 q = M0 q := by
  simp [K0, M0, P0_transpose, Matrix.sub_mul, Matrix.mul_sub, P0_mul_E0, E0_mul_P0, E0_mul_E0]

lemma M0_entry (q : ℕ) [Fact q.Prime] (a c : Idx q) :
    M0 q a c =
      if a.1 = c.1 then
        if a.2.1 = c.2.1 then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)
      else 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases a with ⟨x, y, r⟩
  rcases c with ⟨x', y', r'⟩
  simp only [M0, E0, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type]
  have hinner : ∀ u : ZMod q,
      ∑ v : ZMod q, ∑ s : ZMod q, P0 q (x, y, r) (u, v, s) * P0 q (x', y', r') (u, v, s) =
      if x * u - y = x' * u - y' then 1 / (q : ℝ) ^ 3 else 0 := by
    intro u
    rw [Finset.sum_eq_single (x * u - y)]
    · have h1 : y + (x * u - y) = x * u := add_sub_cancel _ _
      by_cases h2 : x * u - y = x' * u - y'
      · have h3 : y' + (x * u - y) = x' * u := by linear_combination h2
        simp only [P0, h1, h3, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        simp only [h2, ↓reduceIte]
        field_simp [hq_ne]
      · have h3 : y' + (x * u - y) ≠ x' * u := fun h => h2 (by linear_combination h)
        simp [P0, h2, h3]
    · intro v _ hv
      have hne : y + v ≠ x * u := fun h => hv (by linear_combination h)
      simp [P0, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  by_cases hx : x = x'
  · subst hx
    by_cases hy : y = y'
    · subst hy
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hq_ne]
    · have hne : ∀ u : ZMod q, x * u - y ≠ x * u - y' := fun u h => hy (by linear_combination -h)
      simp [hne, hy]
  · have hxdiff : x - x' ≠ 0 := sub_ne_zero.mpr hx
    let u0 : ZMod q := (x - x')⁻¹ * (y - y')
    rw [Finset.sum_eq_single u0]
    · have hu0 : x * u0 - y = x' * u0 - y' := by
        have hmul : (x - x') * u0 = y - y' := by
          dsimp [u0]; rw [← mul_assoc, mul_inv_cancel₀ hxdiff, one_mul]
        linear_combination hmul
      simp [hu0, hx]
    · intro u _ hu
      have hne : x * u - y ≠ x' * u - y' := by
        intro h
        apply hu
        have hmul : (x - x') * u = y - y' := by linear_combination h
        dsimp [u0]
        rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hxdiff, one_mul]
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ u0) hmem

lemma M0_transpose (q : ℕ) [Fact q.Prime] : (M0 q)ᵀ = M0 q := by
  simp [M0, P0_transpose, E0_transpose]

lemma M0_mul_M0 (q : ℕ) [Fact q.Prime] : M0 q * M0 q = (1 / (q : ℝ)) • M0 q := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  ext ⟨x, y, r⟩ ⟨x', y', r'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, smul_eq_mul, M0_entry]
  by_cases hx : x = x'
  · subst hx
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      simp only [↓reduceIte]
      have hterm : ∀ y'' : ZMod q,
          ∑ _r'' : ZMod q,
            (if y = y'' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) *
            (if y'' = y' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) =
          (q : ℝ) *
            ((if y = y'' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) *
             (if y'' = y' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3))) := by
        intro y''
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      have hsplit : ∀ y'' : ZMod q,
          (if y = y'' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) =
            (if y = y'' then 1 / (q : ℝ) ^ 2 else 0) - 1 / (q : ℝ) ^ 3 := by
        intro y''; split_ifs <;> ring
      have hsplit2 : ∀ y'' : ZMod q,
          (if y'' = y' then 1 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 3 else -(1 / (q : ℝ) ^ 3)) =
            (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0) - 1 / (q : ℝ) ^ 3 := by
        intro y''; split_ifs <;> ring
      simp_rw [hsplit, hsplit2]
      have hexp : ∀ y'' : ZMod q,
          ((if y = y'' then 1 / (q : ℝ) ^ 2 else 0) - 1 / (q : ℝ) ^ 3) *
          ((if y'' = y' then 1 / (q : ℝ) ^ 2 else 0) - 1 / (q : ℝ) ^ 3) =
          (if y = y'' then 1 / (q : ℝ) ^ 2 else 0) * (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0)
          - (1 / (q : ℝ) ^ 3) * (if y = y'' then 1 / (q : ℝ) ^ 2 else 0)
          - (1 / (q : ℝ) ^ 3) * (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0)
          + 1 / (q : ℝ) ^ 6 := fun y'' => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs1 : ∑ y'' : ZMod q, (if y = y'' then 1 / (q : ℝ) ^ 2 else 0) = 1 / (q : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exact absurd (Finset.mem_univ y) hmem
      have hs2 : ∑ y'' : ZMod q, (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0) = 1 / (q : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single y']
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ y') hmem
      have hs3 : ∑ _y'' : ZMod q, (1 / (q : ℝ) ^ 6) = 1 / (q : ℝ) ^ 5 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp [hq_ne]
      have hs0 : ∑ y'' : ZMod q,
          (if y = y'' then 1 / (q : ℝ) ^ 2 else 0) * (if y'' = y' then 1 / (q : ℝ) ^ 2 else 0) =
          if y = y' then 1 / (q : ℝ) ^ 4 else 0 := by
        rw [Finset.sum_eq_single y]
        · by_cases hy : y = y' <;> simp [hy]; ring
        · intro y'' _ hy''; simp [Ne.symm hy'']
        · intro hmem; exact absurd (Finset.mem_univ y) hmem
      rw [hs0, hs1, hs2, hs3]
      by_cases hy : y = y'
      · subst hy; simp only [↓reduceIte]; field_simp [hq_ne]; ring
      · simp only [hy, ↓reduceIte]; field_simp [hq_ne]; ring
    · intro x'' _ hx''; simp [Ne.symm hx'']
    · intro hmem; exact absurd (Finset.mem_univ x) hmem
  · simp only [hx, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : x = x''
    · subst h1; simp [hx]
    · simp [h1]

private lemma quad_le_of_symm_idem {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) (hST : Sᵀ = S) (hSS : S * S = S) (v : ι → ℝ) :
    ∑ i : ι, v i * (S.mulVec v) i ≤ ∑ i : ι, v i ^ 2 := by
  have h0 : 0 ≤ ∑ i : ι, (v i - (S.mulVec v) i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSq : ∑ i : ι, ((S.mulVec v) i) ^ 2 = ∑ i : ι, v i * (S.mulVec v) i := by
    calc ∑ i : ι, ((S.mulVec v) i) ^ 2
        = ∑ i : ι, (S.mulVec v) i * (S.mulVec v) i := by
          refine Finset.sum_congr rfl fun i _ => sq _
      _ = ∑ i : ι, (∑ j : ι, S i j * v j) * (∑ k : ι, S i k * v k) := by
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, ∑ k : ι, v j * v k * (∑ i : ι, S j i * S i k) := by
          have h1 : ∀ i : ι, (∑ j : ι, S i j * v j) * (∑ k : ι, S i k * v k) =
              ∑ j : ι, ∑ k : ι, v j * v k * (S j i * S i k) := by
            intro i
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hji : S j i = S i j := congrFun (congrFun hST i) j
            rw [hji]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ j : ι, ∑ k : ι, v j * v k * S j k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hmul : ∑ i : ι, S j i * S i k = (S * S) j k := (Matrix.mul_apply (M := S) (N := S)).symm
          rw [hmul, hSS]
      _ = ∑ j : ι, v j * (S.mulVec v) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  have hexp : ∑ i : ι, (v i - (S.mulVec v) i) ^ 2 =
      (∑ i : ι, v i ^ 2) - ∑ i : ι, v i * (S.mulVec v) i := by
    have hterm : ∀ i : ι, (v i - (S.mulVec v) i) ^ 2 =
        v i ^ 2 - 2 * (v i * (S.mulVec v) i) + ((S.mulVec v) i) ^ 2 := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hSq]
    ring
  linarith

theorem quad_P0_centered_sq_le (q : ℕ) [Fact q.Prime] (v : Idx q → ℝ) :
    ∑ a : Idx q, (∑ b : Idx q, (P0 q a b - 1 / (Fintype.card (Idx q) : ℝ)) * v b) ^ 2 ≤
      (1 / (q : ℝ)) * ∑ b : Idx q, v b ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hcard : (Fintype.card (Idx q) : ℝ) = (q : ℝ) ^ 3 := by
    rw [card_idx]; push_cast; rfl
  have hKv : ∀ a : Idx q,
      ∑ b : Idx q, (P0 q a b - 1 / (Fintype.card (Idx q) : ℝ)) * v b =
        ((K0 q).mulVec v) a := by
    intro a
    rw [hcard]
    simp [Matrix.mulVec, dotProduct, K0, E0]
  simp_rw [hKv]
  have hnorm : ∑ a : Idx q, ((K0 q).mulVec v a) ^ 2 = ∑ a : Idx q, v a * ((M0 q).mulVec v a) := by
    calc ∑ a : Idx q, ((K0 q).mulVec v a) ^ 2
        = ∑ a : Idx q, (∑ b : Idx q, K0 q a b * v b) * (∑ c : Idx q, K0 q a c * v c) := by
          refine Finset.sum_congr rfl fun a _ => by simp [sq, Matrix.mulVec, dotProduct]
      _ = ∑ b : Idx q, ∑ c : Idx q, v b * v c * (∑ a : Idx q, K0 q b a * K0 q a c) := by
          have h1 : ∀ a : Idx q,
              (∑ b : Idx q, K0 q a b * v b) * (∑ c : Idx q, K0 q a c * v c) =
              ∑ b : Idx q, ∑ c : Idx q, v b * v c * (K0 q b a * K0 q a c) := by
            intro a
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hT : K0 q b a = K0 q a b := congrFun (congrFun (K0_transpose q) a) b
            rw [hT]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ b : Idx q, ∑ c : Idx q, v b * v c * M0 q b c := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          have hmul : ∑ a : Idx q, K0 q b a * K0 q a c = (K0 q * K0 q) b c :=
            (Matrix.mul_apply (M := K0 q) (N := K0 q)).symm
          rw [hmul, K0_mul_K0]
      _ = ∑ b : Idx q, v b * ((M0 q).mulVec v b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
  rw [hnorm]
  let S : Matrix (Idx q) (Idx q) ℝ := (q : ℝ) • M0 q
  have hST : Sᵀ = S := by
    ext a b
    simp only [S, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    have hT := congrFun (congrFun (M0_transpose q) a) b
    rw [Matrix.transpose_apply] at hT
    rw [hT]
  have hSS : S * S = S := by
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, M0_mul_M0, smul_smul, smul_smul]
    congr 1; field_simp [hq_ne]
  have hS_le := quad_le_of_symm_idem S hST hSS v
  have hS_eq : ∑ a : Idx q, v a * (S.mulVec v a) =
      (q : ℝ) * ∑ a : Idx q, v a * ((M0 q).mulVec v a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [S, Matrix.mulVec, dotProduct, Finset.mul_sum]; ring
  rw [hS_eq] at hS_le
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hq_pos]
  exact hS_le

/-! ### General Tensor Product Centered Mixing Lemma -/

/-- General tensor-product preservation of centered mixing for symmetric doubly stochastic
matrices: if `X` on `α` and `Y` on `β` are symmetric, have row sums `1`, and satisfy centered
mixing `≤ c` (`0 ≤ c ≤ 1`), then `X ⊗ Y` on `α × β` also satisfies centered mixing `≤ c`. -/
lemma centered_mixing_tensor {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (X : Matrix α α ℝ) (Y : Matrix β β ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hX_symm : ∀ a a', X a a' = X a' a)
    (hX_row : ∀ a, ∑ a' : α, X a a' = 1)
    (hY_symm : ∀ b b', Y b b' = Y b' b)
    (hY_row : ∀ b, ∑ b' : β, Y b b' = 1)
    (hX_mix : ∀ u : α → ℝ,
      ∑ a : α, (∑ a' : α, (X a a' - 1 / (Fintype.card α : ℝ)) * u a') ^ 2 ≤
        c * ∑ a' : α, u a' ^ 2)
    (hY_mix : ∀ w : β → ℝ,
      ∑ b : β, (∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b') ^ 2 ≤
        c * ∑ b' : β, w b' ^ 2)
    (v : α × β → ℝ) :
    ∑ p : α × β,
        (∑ q : α × β, (X p.1 q.1 * Y p.2 q.2 - 1 / (Fintype.card (α × β) : ℝ)) * v q) ^ 2 ≤
      c * ∑ q : α × β, v q ^ 2 := by
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (1 : ℝ) / (Fintype.card (α × β) : ℝ) =
      (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card β : ℝ)) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  -- Decompose v(a, b) = v0(b) + v1(a, b) where v0(b) = (1/|α|) ∑_a v(a, b)
  let v0 : β → ℝ := fun b => (1 / (Fintype.card α : ℝ)) * ∑ a : α, v (a, b)
  let v1 : α × β → ℝ := fun p => v p - v0 p.2
  have hv1_sum : ∀ b : β, ∑ a : α, v1 (a, b) = 0 := by
    intro b
    dsimp [v1, v0]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hα_pos.ne']
    ring
  have hpyth_v : ∑ p : α × β, v p ^ 2 =
      (Fintype.card α : ℝ) * (∑ b : β, v0 b ^ 2) + ∑ p : α × β, v1 p ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hswap : ∑ a : α, ∑ b : β, v (a, b) ^ 2 = ∑ b : β, ∑ a : α, v (a, b) ^ 2 :=
      Finset.sum_comm
    have hswap1 : ∑ a : α, ∑ b : β, v1 (a, b) ^ 2 = ∑ b : β, ∑ a : α, v1 (a, b) ^ 2 :=
      Finset.sum_comm
    rw [hswap, hswap1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hexp : ∑ a : α, v (a, b) ^ 2 =
        ∑ a : α, (v0 b ^ 2 + 2 * v0 b * v1 (a, b) + v1 (a, b) ^ 2) := by
      refine Finset.sum_congr rfl fun a _ => by dsimp [v1]; ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hv1_sum b,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Define the two orthogonal output pieces
  let out0 : β → ℝ := fun b =>
    ∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * v0 b'
  let out1 : α × β → ℝ := fun p =>
    ∑ a' : α, (X p.1 a' - 1 / (Fintype.card α : ℝ)) * (∑ b' : β, Y p.2 b' * v1 (a', b'))
  have hout1_sum : ∀ b : β, ∑ a : α, out1 (a, b) = 0 := by
    intro b
    dsimp [out1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [← Finset.sum_mul]
    have hXcol : ∑ a : α, (X a a' - 1 / (Fintype.card α : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcol : ∑ a : α, X a a' = 1 := by
        simpa [hX_symm] using hX_row a'
      rw [hcol]
      field_simp [hα_pos.ne']
      ring
    rw [hXcol, zero_mul]
  have hdecomp' : ∀ p : α × β,
      ∑ q : α × β, (X p.1 q.1 * Y p.2 q.2 - 1 / (Fintype.card (α × β) : ℝ)) * v q =
        out0 p.2 + out1 p := by
    intro ⟨a, b⟩
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ a' : α,
        ∑ b' : β, (X a a' * Y b b' - 1 / (Fintype.card (α × β) : ℝ)) * v (a', b') =
        ∑ b' : β, (X a a' * Y b b' - 1 / (Fintype.card (α × β) : ℝ)) * v0 b' +
        ∑ b' : β, (X a a' * Y b b' - 1 / (Fintype.card (α × β) : ℝ)) * v1 (a', b') := by
      intro a'
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b' _ => by dsimp [v1]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      dsimp [out0]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hX_row a, one_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      congr 1
      field_simp [hα_pos.ne']
    · dsimp [out1]
      have h1 : ∑ a' : α, ∑ b' : β,
            (X a a' * Y b b' - 1 / (Fintype.card (α × β) : ℝ)) * v1 (a', b') =
          ∑ a' : α, X a a' * (∑ b' : β, Y b b' * v1 (a', b')) := by
        have hzero : ∑ a' : α, ∑ b' : β,
            (1 / (Fintype.card (α × β) : ℝ)) * v1 (a', b') = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun b' _ => ?_
          rw [← Finset.mul_sum, hv1_sum b', mul_zero]
        have hsub : ∀ a' : α, ∑ b' : β,
            (X a a' * Y b b' - 1 / (Fintype.card (α × β) : ℝ)) * v1 (a', b') =
            X a a' * (∑ b' : β, Y b b' * v1 (a', b')) -
            ∑ b' : β, (1 / (Fintype.card (α × β) : ℝ)) * v1 (a', b') := by
          intro a'
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b' _ => by ring
        simp_rw [hsub, Finset.sum_sub_distrib, hzero, sub_zero]
      have h2 : ∑ a' : α, (1 / (Fintype.card α : ℝ)) * (∑ b' : β, Y b b' * v1 (a', b')) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hz : ∑ b' : β, ∑ a' : α, Y b b' * v1 (a', b') = 0 := by
          refine Finset.sum_eq_zero fun b' _ => ?_
          rw [← Finset.mul_sum, hv1_sum b', mul_zero]
        rw [hz, mul_zero]
      have h3 : ∑ a' : α, (X a a' - 1 / (Fintype.card α : ℝ)) * (∑ b' : β, Y b b' * v1 (a', b')) =
          (∑ a' : α, X a a' * (∑ b' : β, Y b b' * v1 (a', b'))) -
          (∑ a' : α, (1 / (Fintype.card α : ℝ)) * (∑ b' : β, Y b b' * v1 (a', b'))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a' _ => by ring
      rw [h1, h3, h2, sub_zero]
  -- Wait: hdecomp above had a leftover rfl; we don't need hdecomp, just use hdecomp'!
  simp_rw [hdecomp']
  -- Orthogonality of out0 and out1:
  have hpyth_out : ∑ p : α × β, (out0 p.2 + out1 p) ^ 2 =
      (Fintype.card α : ℝ) * (∑ b : β, out0 b ^ 2) + ∑ p : α × β, out1 p ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hswap : ∑ a : α, ∑ b : β, (out0 b + out1 (a, b)) ^ 2 =
        ∑ b : β, ∑ a : α, (out0 b + out1 (a, b)) ^ 2 := Finset.sum_comm
    have hswap1 : ∑ a : α, ∑ b : β, out1 (a, b) ^ 2 = ∑ b : β, ∑ a : α, out1 (a, b) ^ 2 :=
      Finset.sum_comm
    rw [hswap, hswap1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hexp : ∑ a : α, (out0 b + out1 (a, b)) ^ 2 =
        ∑ a : α, (out0 b ^ 2 + 2 * out0 b * out1 (a, b) + out1 (a, b) ^ 2) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hout1_sum b,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hpyth_out, hpyth_v, mul_add]
  -- Bound piece 0:
  have hbound0 : (Fintype.card α : ℝ) * (∑ b : β, out0 b ^ 2) ≤
      c * ((Fintype.card α : ℝ) * (∑ b : β, v0 b ^ 2)) := by
    have h0 := hY_mix v0
    have h1 := mul_le_mul_of_nonneg_left h0 hα_pos.le
    linarith
  -- Bound piece 1: first X-mixing on each b, then Y-contraction on each a'
  have hY_contr : ∀ w : β → ℝ, ∑ b : β, (∑ b' : β, Y b b' * w b') ^ 2 ≤ ∑ b' : β, w b' ^ 2 := by
    intro w
    let wbar : ℝ := (1 / (Fintype.card β : ℝ)) * ∑ b' : β, w b'
    have hsplit_Y : ∀ b : β,
        ∑ b' : β, Y b b' * w b' =
          wbar + ∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b' := by
      intro b
      dsimp [wbar]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b' _ => by ring
    have hsum_zero : ∑ b : β, ∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b' = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hcol : ∑ b : β, Y b b' = 1 := by simpa [hY_symm] using hY_row b'
      rw [hcol]
      have hz : (1 : ℝ) - (Fintype.card β : ℝ) * (1 / (Fintype.card β : ℝ)) = 0 := by
        field_simp [hβ_pos.ne']; ring
      rw [hz, zero_mul]
    have hpyth_Y : ∑ b : β, (∑ b' : β, Y b b' * w b') ^ 2 =
        (Fintype.card β : ℝ) * wbar ^ 2 +
        ∑ b : β, (∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b') ^ 2 := by
      simp_rw [hsplit_Y]
      have hexp : ∀ b : β,
          (wbar + ∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b') ^ 2 =
          wbar ^ 2 + 2 * wbar * (∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b') +
          (∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b') ^ 2 := fun b => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    -- Apply hY_mix to (w - wbar) instead!
    have hmix_c : ∑ b : β, (∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b') ^ 2 ≤
        c * ((∑ b' : β, w b' ^ 2) - (Fintype.card β : ℝ) * wbar ^ 2) := by
      let wc : β → ℝ := fun b' => w b' - wbar
      have hwc_sum : ∑ b' : β, wc b' = 0 := by
        dsimp [wc, wbar]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hβ_pos.ne']; ring
      have hwc_eq : ∀ b : β,
          ∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * w b' =
          ∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * wc b' := by
        intro b
        dsimp [wc]
        have hrow_zero : ∑ b' : β, (Y b b' - 1 / (Fintype.card β : ℝ)) * wbar = 0 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hY_row b, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          have hz : (1 : ℝ) - (Fintype.card β : ℝ) * (1 / (Fintype.card β : ℝ)) = 0 := by
            field_simp [hβ_pos.ne']; ring
          rw [hz, zero_mul]
        have hsub : ∀ b' : β,
            (Y b b' - 1 / (Fintype.card β : ℝ)) * (w b' - wbar) =
            (Y b b' - 1 / (Fintype.card β : ℝ)) * w b' -
            (Y b b' - 1 / (Fintype.card β : ℝ)) * wbar := fun b' => by ring
        simp_rw [hsub, Finset.sum_sub_distrib, hrow_zero, sub_zero]
      have hwc_norm : ∑ b' : β, wc b' ^ 2 =
          (∑ b' : β, w b' ^ 2) - (Fintype.card β : ℝ) * wbar ^ 2 := by
        have hexp : ∀ b' : β, w b' ^ 2 = wbar ^ 2 + 2 * wbar * wc b' + wc b' ^ 2 :=
          fun b' => by dsimp [wc]; ring
        have hsum : ∑ b' : β, w b' ^ 2 =
            (Fintype.card β : ℝ) * wbar ^ 2 + ∑ b' : β, wc b' ^ 2 := by
          calc ∑ b' : β, w b' ^ 2
              = ∑ b' : β, (wbar ^ 2 + 2 * wbar * wc b' + wc b' ^ 2) :=
                Finset.sum_congr rfl fun b' _ => hexp b'
            _ = (Fintype.card β : ℝ) * wbar ^ 2 + ∑ b' : β, wc b' ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hwc_sum,
                  mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith
      simp_rw [hwc_eq]
      rw [← hwc_norm]
      exact hY_mix wc
    have hdiff_nn : 0 ≤ (∑ b' : β, w b' ^ 2) - (Fintype.card β : ℝ) * wbar ^ 2 := by
      have h0 : 0 ≤ ∑ b' : β, (w b' - wbar) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ b' : β, (w b' - wbar) ^ 2 =
          (∑ b' : β, w b' ^ 2) - (Fintype.card β : ℝ) * wbar ^ 2 := by
        have h1 : ∀ b' : β, (w b' - wbar) ^ 2 = w b' ^ 2 - 2 * wbar * w b' + wbar ^ 2 :=
          fun b' => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsum_w : ∑ b' : β, w b' = (Fintype.card β : ℝ) * wbar := by
          dsimp [wbar]; field_simp [hβ_pos.ne']
        rw [hsum_w]; ring
      linarith
    rw [hpyth_Y]
    nlinarith
  have hbound1 : ∑ p : α × β, out1 p ^ 2 ≤ c * ∑ p : α × β, v1 p ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ b : β, ∑ a : α, out1 (a, b) ^ 2
        ≤ ∑ b : β, c * ∑ a' : α, (∑ b' : β, Y b b' * v1 (a', b')) ^ 2 := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact hX_mix (fun a' => ∑ b' : β, Y b b' * v1 (a', b'))
      _ = c * ∑ a' : α, ∑ b : β, (∑ b' : β, Y b b' * v1 (a', b')) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ c * ∑ a' : α, ∑ b' : β, v1 (a', b') ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a' _ => ?_) hc0
          exact hY_contr (fun b' => v1 (a', b'))
      _ = c * ∑ p : α × β, v1 p ^ 2 := by rw [Fintype.sum_prod_type]
  linarith

noncomputable def MA (q : ℕ) : Matrix (Idx2 q) (Idx2 q) ℝ :=
  fun a b => P0 q a.1 b.1 * P0 q a.2 b.2

noncomputable def E2 (q : ℕ) : Matrix (Idx2 q) (Idx2 q) ℝ :=
  Matrix.of fun _ _ => 1 / (q : ℝ) ^ 6

lemma norm_sq_A_eq_MA (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    ‖A q a b‖ ^ 2 = MA q a b := by
  simp only [A, MA, norm_mul, mul_pow, norm_sq_A0_eq_P0]

lemma norm_sq_F_eq_E2 (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    ‖F q a b‖ ^ 2 = E2 q a b := by
  rw [norm_F, E2, Matrix.of_apply]
  ring

lemma MA_symm (q : ℕ) (a b : Idx2 q) : MA q a b = MA q b a := by
  have h1 := congrFun (congrFun (P0_transpose q) a.1) b.1
  have h2 := congrFun (congrFun (P0_transpose q) a.2) b.2
  simp only [Matrix.transpose_apply] at h1 h2
  dsimp [MA]; rw [h1, h2]

lemma sum_MA_row (q : ℕ) [Fact q.Prime] (a : Idx2 q) : ∑ b : Idx2 q, MA q a b = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [MA, ← Finset.mul_sum, sum_P0_row, mul_one, sum_P0_row]

lemma E2_symm (q : ℕ) (a b : Idx2 q) : E2 q a b = E2 q b a := rfl

lemma sum_E2_row (q : ℕ) [Fact q.Prime] (a : Idx2 q) : ∑ b : Idx2 q, E2 q a b = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  simp only [E2, Matrix.of_apply, Finset.sum_const, Finset.card_univ, card_idx2, nsmul_eq_mul]
  push_cast
  field_simp [hq_ne]

lemma quad_MA_centered_sq_le (q : ℕ) [Fact q.Prime] (v : Idx2 q → ℝ) :
    ∑ a : Idx2 q, (∑ b : Idx2 q, (MA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * v b) ^ 2 ≤
      (1 / (q : ℝ)) * ∑ b : Idx2 q, v b ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  exact centered_mixing_tensor (P0 q) (P0 q) (by positivity)
    (div_le_one_of_le₀ hq_ge1 hq_pos.le)
    (fun a b => by
      have h := congrFun (congrFun (P0_transpose q) a) b
      simpa [Matrix.transpose_apply] using h.symm)
    (sum_P0_row q)
    (fun a b => by
      have h := congrFun (congrFun (P0_transpose q) a) b
      simpa [Matrix.transpose_apply] using h.symm)
    (sum_P0_row q)
    (quad_P0_centered_sq_le q)
    (quad_P0_centered_sq_le q)
    v

lemma quad_E2_centered_sq_le (q : ℕ) [Fact q.Prime] (v : Idx2 q → ℝ) :
    ∑ a : Idx2 q, (∑ b : Idx2 q, (E2 q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * v b) ^ 2 ≤
      (1 / (q : ℝ)) * ∑ b : Idx2 q, v b ^ 2 := by
  have hcard : (Fintype.card (Idx2 q) : ℝ) = (q : ℝ) ^ 6 := by
    rw [card_idx2]; push_cast; rfl
  have hzero : ∀ a b : Idx2 q, E2 q a b - 1 / (Fintype.card (Idx2 q) : ℝ) = 0 := by
    intro a b; rw [hcard]; simp [E2]
  simp_rw [hzero, zero_mul, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0),
    Finset.sum_const_zero]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Inductive tensor-product centered mixing over `Fin k → Idx2 q`. -/
lemma centered_mixing_pi_idx2 (q : ℕ) [Fact q.Prime] :
    ∀ (k : ℕ) (M : Fin k → Matrix (Idx2 q) (Idx2 q) ℝ),
      (∀ i, ∀ a b, M i a b = M i b a) →
      (∀ i, ∀ a, ∑ b : Idx2 q, M i a b = 1) →
      (∀ i, ∀ w : Idx2 q → ℝ,
        ∑ a : Idx2 q, (∑ b : Idx2 q, (M i a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * w b) ^ 2 ≤
          (1 / (q : ℝ)) * ∑ b : Idx2 q, w b ^ 2) →
      ∀ v : (Fin k → Idx2 q) → ℝ,
        ∑ x : Fin k → Idx2 q,
            (∑ y : Fin k → Idx2 q,
              ((∏ i : Fin k, M i (x i) (y i)) -
                1 / (Fintype.card (Fin k → Idx2 q) : ℝ)) * v y) ^ 2 ≤
          (1 / (q : ℝ)) * ∑ y : Fin k → Idx2 q, v y ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _ v
    have hcard : Fintype.card (Fin 0 → Idx2 q) = 1 := by simp
    simp [hcard]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  | succ k ih =>
    intro M hsymm hrow hmix v
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
    let e : (Fin (k + 1) → Idx2 q) ≃ Idx2 q × (Fin k → Idx2 q) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, g⟩ => Prod.ext rfl (funext fun _ => rfl) }
    let X : Matrix (Idx2 q) (Idx2 q) ℝ := M 0
    let Y : Matrix (Fin k → Idx2 q) (Fin k → Idx2 q) ℝ :=
      fun x y => ∏ i : Fin k, M i.succ (x i) (y i)
    have hY_symm : ∀ x y, Y x y = Y y x := fun x y =>
      Finset.prod_congr rfl fun i _ => hsymm i.succ (x i) (y i)
    have hY_row : ∀ x, ∑ y : Fin k → Idx2 q, Y x y = 1 := by
      intro x
      dsimp [Y]
      rw [← Fintype.prod_sum (fun i b => M i.succ (x i) b)]
      exact Finset.prod_eq_one fun i _ => hrow i.succ (x i)
    have hY_mix := ih (fun i => M i.succ) (fun i => hsymm i.succ) (fun i => hrow i.succ)
      (fun i => hmix i.succ)
    have hten := centered_mixing_tensor X Y (by positivity)
      (div_le_one_of_le₀ hq_ge1 hq_pos.le)
      (hsymm 0) (hrow 0) hY_symm hY_row (hmix 0) hY_mix (v ∘ e.symm)
    have hcard_eq : Fintype.card (Fin (k + 1) → Idx2 q) =
        Fintype.card (Idx2 q × (Fin k → Idx2 q)) := Fintype.card_congr e
    have hprod_eq : ∀ x y : Fin (k + 1) → Idx2 q,
        ∏ i : Fin (k + 1), M i (x i) (y i) = X (e x).1 (e y).1 * Y (e x).2 (e y).2 := by
      intro x y
      rw [Fin.prod_univ_succ]
      rfl
    have hLHS :
        ∑ x : Fin (k + 1) → Idx2 q,
          (∑ y : Fin (k + 1) → Idx2 q,
            ((∏ i : Fin (k + 1), M i (x i) (y i)) -
              1 / (Fintype.card (Fin (k + 1) → Idx2 q) : ℝ)) * v y) ^ 2 =
        ∑ p : Idx2 q × (Fin k → Idx2 q),
          (∑ r : Idx2 q × (Fin k → Idx2 q),
            (X p.1 r.1 * Y p.2 r.2 -
              1 / (Fintype.card (Idx2 q × (Fin k → Idx2 q)) : ℝ)) * (v ∘ e.symm) r) ^ 2 := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [hprod_eq, hcard_eq]
    have hRHS :
        ∑ y : Fin (k + 1) → Idx2 q, v y ^ 2 =
        ∑ r : Idx2 q × (Fin k → Idx2 q), (v ∘ e.symm) r ^ 2 := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun y _ => by simp
    rw [hLHS, hRHS]
    exact hten

/-! ### Section 5: Multiscale Tensor Family `W_block`, `W`, `H`, `U`, `B`, `C` -/

/-- Factor matrix on coordinate `k : Fin (m - 1)` for block `a : Fin m`:
`F q` if `k < a`, and `A q = A0 q ⊗ A0 q` if `a ≤ k`. -/
noncomputable def blockFactor (m q : ℕ) [Fact q.Prime] (a : Fin m) (k : Fin (m - 1)) :
    Matrix (Idx2 q) (Idx2 q) ℂ :=
  if k.val < a.val then F q else A q

/-- Block unitary `W_a = A0^⊗(2m-1-2a) ⊗ F^⊗a` on `BlockIdx m q` (up to coordinate ordering). -/
noncomputable def W_block (m q : ℕ) [Fact q.Prime] (a : Fin m) :
    Matrix (BlockIdx m q) (BlockIdx m q) ℂ :=
  fun x y => A0 q x.1 y.1 * ∏ k : Fin (m - 1), blockFactor m q a k (x.2 k) (y.2 k)

/-- Entrywise squared modulus of `W_block m q a`. -/
noncomputable def P_block (m q : ℕ) (a : Fin m) :
    Matrix (BlockIdx m q) (BlockIdx m q) ℝ :=
  fun x y => P0 q x.1 y.1 * ∏ k : Fin (m - 1),
    (if k.val < a.val then E2 q (x.2 k) (y.2 k) else MA q (x.2 k) (y.2 k))

lemma norm_sq_W_block_eq_P_block (m q : ℕ) [Fact q.Prime] (a : Fin m) (x y : BlockIdx m q) :
    ‖W_block m q a x y‖ ^ 2 = P_block m q a x y := by
  simp only [W_block, P_block, norm_mul, norm_prod, mul_pow, norm_sq_A0_eq_P0]
  rw [← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp [blockFactor]
  split_ifs
  · exact norm_sq_F_eq_E2 q (x.2 k) (y.2 k)
  · exact norm_sq_A_eq_MA q (x.2 k) (y.2 k)

theorem W_block_conjTranspose (m q : ℕ) [Fact q.Prime] (a : Fin m) :
    (W_block m q a)ᴴ = W_block m q a := by
  ext x y
  simp only [Matrix.conjTranspose_apply, W_block, star_mul', star_prod]
  have h0 : star (A0 q y.1 x.1) = A0 q x.1 y.1 := by
    have h := congrFun (congrFun (A0_conjTranspose q) x.1) y.1
    simpa [Matrix.conjTranspose_apply] using h
  have hprod : ∏ k : Fin (m - 1), star (blockFactor m q a k (y.2 k) (x.2 k)) =
      ∏ k : Fin (m - 1), blockFactor m q a k (x.2 k) (y.2 k) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [blockFactor]
    split_ifs
    · have h := congrFun (congrFun (F_conjTranspose q) (x.2 k)) (y.2 k)
      simpa [Matrix.conjTranspose_apply] using h
    · have h := congrFun (congrFun (A_conjTranspose q) (x.2 k)) (y.2 k)
      simpa [Matrix.conjTranspose_apply] using h
  rw [h0, hprod, mul_comm]

theorem W_block_unitary (m q : ℕ) [Fact q.Prime] (a : Fin m) :
    (W_block m q a)ᴴ * W_block m q a = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z0 : Idx q,
      ∑ z : Fin (m - 1) → Idx2 q,
        (W_block m q a)ᴴ x (z0, z) * W_block m q a (z0, z) y =
      ((A0 q)ᴴ x.1 z0 * A0 q z0 y.1) *
        ∏ k : Fin (m - 1),
          ((blockFactor m q a k)ᴴ * blockFactor m q a k) (x.2 k) (y.2 k) := by
    intro z0
    have hterm : ∀ z : Fin (m - 1) → Idx2 q,
        (W_block m q a)ᴴ x (z0, z) * W_block m q a (z0, z) y =
        ((A0 q)ᴴ x.1 z0 * A0 q z0 y.1) *
          ∏ k : Fin (m - 1),
            ((blockFactor m q a k)ᴴ (x.2 k) (z k) * blockFactor m q a k (z k) (y.2 k)) := by
      intro z
      simp only [Matrix.conjTranspose_apply, W_block, star_mul', star_prod, Finset.prod_mul_distrib]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun k zk => (blockFactor m q a k)ᴴ (x.2 k) zk * blockFactor m q a k zk (y.2 k))]
    refine Finset.prod_congr rfl fun k _ => by rw [Matrix.mul_apply]
  simp_rw [hinner, ← Finset.sum_mul, ← Matrix.mul_apply, A0_unitary q]
  have hunit_k : ∀ k : Fin (m - 1),
      (blockFactor m q a k)ᴴ * blockFactor m q a k = 1 := by
    intro k; dsimp [blockFactor]; split_ifs
    · exact F_unitary q
    · exact A_unitary q
  simp_rw [hunit_k]
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · have hxy : x = y := Prod.ext h1 h2
      subst hxy
      simp [Matrix.one_apply]
    · have hxy : x ≠ y := fun h => h2 (congrArg Prod.snd h)
      rw [Matrix.one_apply_ne hxy]
      have ⟨k0, hk0⟩ : ∃ k0 : Fin (m - 1), x.2 k0 ≠ y.2 k0 := by
        by_contra hall; push_neg at hall; exact h2 (funext hall)
      have hprod0 : ∏ k : Fin (m - 1), (1 : Matrix (Idx2 q) (Idx2 q) ℂ) (x.2 k) (y.2 k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k0) (Matrix.one_apply_ne hk0)
      rw [hprod0, mul_zero]
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne h1, zero_mul]

lemma W_block_diag_im (m q : ℕ) [Fact q.Prime] (a : Fin m) (x : BlockIdx m q) :
    (W_block m q a x x).im = 0 := by
  have hreal : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz => by
    apply Complex.ext <;> simp [hz]
  have hprod_im : ∀ (s : Finset (Fin (m - 1))),
      (∏ k ∈ s, blockFactor m q a k (x.2 k) (x.2 k)).im = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Complex.mul_im, ih]
      have hfk : (blockFactor m q a k (x.2 k) (x.2 k)).im = 0 := by
        dsimp [blockFactor]; split_ifs
        · exact F_diag_im q (x.2 k)
        · exact A_diag_im q (x.2 k)
      rw [hfk]; ring
  simp only [W_block, Complex.mul_im, A0_diag_im, hprod_im]
  ring

private lemma card_fin_lt (m : ℕ) (a : Fin m) :
    (Finset.univ.filter fun k : Fin (m - 1) => k.val < a.val).card = a.val := by
  have hsub : (Finset.univ.filter fun k : Fin (m - 1) => k.val < a.val).image Fin.val =
      Finset.range a.val := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hn
      have hlt : n < m - 1 := by omega
      exact ⟨⟨n, hlt⟩, hn, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]

private lemma card_fin_ge (m : ℕ) (a : Fin m) :
    (Finset.univ.filter fun k : Fin (m - 1) => ¬ k.val < a.val).card = (m - 1) - a.val := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m - 1))))
    (p := fun k : Fin (m - 1) => k.val < a.val)
  rw [Finset.card_univ, Fintype.card_fin, card_fin_lt m a] at h
  omega

lemma norm_W_block_le (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (a : Fin m) (x y : BlockIdx m q) :
    ‖W_block m q a x y‖ ≤ 1 / (q : ℝ) ^ (2 * m - 1 + a.val) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  simp only [W_block, norm_mul, norm_prod]
  have hprod_le_aux : ∀ s : Finset (Fin (m - 1)),
      ∏ k ∈ s, ‖blockFactor m q a k (x.2 k) (y.2 k)‖ ≤
      ∏ k ∈ s, (if k.val < a.val then 1 / (q : ℝ) ^ 3 else 1 / (q : ℝ) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk]
      refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (by split_ifs <;> positivity)
      dsimp [blockFactor]
      split_ifs
      · exact (norm_F q (x.2 k) (y.2 k)).le
      · exact norm_A_le q (x.2 k) (y.2 k)
  have hprod_le := hprod_le_aux Finset.univ
  have hprod_eval :
      ∏ k : Fin (m - 1), (if k.val < a.val then 1 / (q : ℝ) ^ 3 else 1 / (q : ℝ) ^ 2) =
      (1 / (q : ℝ) ^ 3) ^ a.val * (1 / (q : ℝ) ^ 2) ^ ((m - 1) - a.val) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_fin_lt, card_fin_ge]
  calc ‖A0 q x.1 y.1‖ * ∏ k : Fin (m - 1), ‖blockFactor m q a k (x.2 k) (y.2 k)‖
      ≤ (1 / (q : ℝ)) *
          ((1 / (q : ℝ) ^ 3) ^ a.val * (1 / (q : ℝ) ^ 2) ^ ((m - 1) - a.val)) := by
        rw [← hprod_eval]
        exact mul_le_mul (norm_A0_le q x.1 y.1) hprod_le
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 1 / (q : ℝ) ^ (2 * m - 1 + a.val) := by
        simp only [one_div, inv_pow, ← pow_mul, ← mul_inv, ← pow_add]
        rw [← pow_succ']
        congr 2
        have ha : a.val < m := a.isLt
        omega

lemma sum_norm_row_W_block (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (a : Fin m) (x : BlockIdx m q) :
    ∑ y : BlockIdx m q, ‖W_block m q a x y‖ = (q : ℝ) ^ (2 * m - 1 + a.val) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ y0 : Idx q,
      ∑ y : Fin (m - 1) → Idx2 q, ‖W_block m q a x (y0, y)‖ =
      ‖A0 q x.1 y0‖ * ∏ k : Fin (m - 1),
        ∑ yk : Idx2 q, ‖blockFactor m q a k (x.2 k) yk‖ := by
    intro y0
    simp_rw [W_block, norm_mul, norm_prod, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun k yk => ‖blockFactor m q a k (x.2 k) yk‖)]
  simp_rw [hinner, ← Finset.sum_mul, sum_norm_row_A0]
  have hfactor : ∀ k : Fin (m - 1),
      ∑ yk : Idx2 q, ‖blockFactor m q a k (x.2 k) yk‖ =
      if k.val < a.val then (q : ℝ) ^ 3 else (q : ℝ) ^ 2 := by
    intro k; dsimp [blockFactor]; split_ifs
    · exact sum_norm_row_F q (x.2 k)
    · exact sum_norm_row_A q (x.2 k)
  simp_rw [hfactor, Finset.prod_ite, Finset.prod_const, card_fin_lt, card_fin_ge, ← pow_mul,
    ← pow_add]
  rw [← pow_succ']
  congr 1
  have ha : a.val < m := a.isLt
  omega

lemma sum_norm_col_W_block (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (a : Fin m) (y : BlockIdx m q) :
    ∑ x : BlockIdx m q, ‖W_block m q a x y‖ = (q : ℝ) ^ (2 * m - 1 + a.val) := by
  have h := sum_norm_row_W_block m q hm a y
  refine (Finset.sum_congr rfl fun x _ => ?_).trans h
  have hconj := congrFun (congrFun (W_block_conjTranspose m q a) y) x
  simp only [Matrix.conjTranspose_apply] at hconj
  rw [← hconj, norm_star]

lemma P_block_symm (m q : ℕ) (a : Fin m) (x y : BlockIdx m q) :
    P_block m q a x y = P_block m q a y x := by
  dsimp [P_block]
  congr 1
  · have h := congrFun (congrFun (P0_transpose q) x.1) y.1
    simpa [Matrix.transpose_apply] using h.symm
  · refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs
    · exact E2_symm q _ _
    · exact MA_symm q _ _

theorem quad_P_block_centered_sq_le (m q : ℕ) [Fact q.Prime] (a : Fin m)
    (v : BlockIdx m q → ℝ) :
    ∑ x : BlockIdx m q,
        (∑ y : BlockIdx m q,
          (P_block m q a x y - 1 / (Fintype.card (BlockIdx m q) : ℝ)) * v y) ^ 2 ≤
      (1 / (q : ℝ)) * ∑ y : BlockIdx m q, v y ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  let M : Fin (m - 1) → Matrix (Idx2 q) (Idx2 q) ℝ :=
    fun k => if k.val < a.val then E2 q else MA q
  let Y : Matrix (Fin (m - 1) → Idx2 q) (Fin (m - 1) → Idx2 q) ℝ :=
    fun x y => ∏ k : Fin (m - 1), M k (x k) (y k)
  have hM_symm : ∀ k u w, M k u w = M k w u := fun k u w => by
    dsimp [M]; split_ifs
    · exact E2_symm q u w
    · exact MA_symm q u w
  have hM_row : ∀ k u, ∑ w : Idx2 q, M k u w = 1 := fun k u => by
    dsimp [M]; split_ifs
    · exact sum_E2_row q u
    · exact sum_MA_row q u
  have hM_mix : ∀ (k : Fin (m - 1)) (w : Idx2 q → ℝ),
      ∑ u : Idx2 q, (∑ u' : Idx2 q, (M k u u' - 1 / (Fintype.card (Idx2 q) : ℝ)) * w u') ^ 2 ≤
        (1 / (q : ℝ)) * ∑ u' : Idx2 q, w u' ^ 2 := fun k w => by
    dsimp [M]; split_ifs
    · exact quad_E2_centered_sq_le q w
    · exact quad_MA_centered_sq_le q w
  have hY_symm : ∀ x y, Y x y = Y y x := fun x y =>
    Finset.prod_congr rfl fun k _ => hM_symm k (x k) (y k)
  have hY_row : ∀ x, ∑ y : Fin (m - 1) → Idx2 q, Y x y = 1 := fun x => by
    dsimp [Y]
    rw [← Fintype.prod_sum (fun k b => M k (x k) b)]
    exact Finset.prod_eq_one fun k _ => hM_row k (x k)
  have hY_mix := centered_mixing_pi_idx2 q (m - 1) M hM_symm hM_row hM_mix
  have hten := centered_mixing_tensor (P0 q) Y (by positivity)
    (div_le_one_of_le₀ hq_ge1 hq_pos.le)
    (fun u w => by
      have h := congrFun (congrFun (P0_transpose q) u) w
      simpa [Matrix.transpose_apply] using h.symm)
    (sum_P0_row q) hY_symm hY_row (quad_P0_centered_sq_le q) hY_mix v
  have hP_eq : ∀ x y : BlockIdx m q, P_block m q a x y = P0 q x.1 y.1 * Y x.2 y.2 := by
    intro x y; dsimp [P_block, Y, M]; congr 1
    refine Finset.prod_congr rfl fun k _ => by split_ifs <;> rfl
  simpa [hP_eq] using hten

theorem quad_P_block_ge (m q : ℕ) [Fact q.Prime] (a : Fin m) (v : BlockIdx m q → ℝ) :
    -(1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, v x ^ 2 ≤
      ∑ x : BlockIdx m q, v x * ((P_block m q a).mulVec v x) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hN_pos : (0 : ℝ) < (Fintype.card (BlockIdx m q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u : BlockIdx m q → ℝ :=
    fun x => ∑ y : BlockIdx m q, (P_block m q a x y - 1 / (Fintype.card (BlockIdx m q) : ℝ)) * v y
  have hsplit : ∑ x : BlockIdx m q, v x * ((P_block m q a).mulVec v x) =
      (1 / (Fintype.card (BlockIdx m q) : ℝ)) * (∑ x : BlockIdx m q, v x) ^ 2 +
      ∑ x : BlockIdx m q, v x * u x := by
    have h1 : ∀ x : BlockIdx m q,
        v x * ((P_block m q a).mulVec v x) =
        (1 / (Fintype.card (BlockIdx m q) : ℝ)) * (v x * ∑ y : BlockIdx m q, v y) +
        v x * u x := by
      intro x
      simp only [Matrix.mulVec, dotProduct]
      dsimp only [u]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hE_nn : 0 ≤ (1 / (Fintype.card (BlockIdx m q) : ℝ)) * (∑ x : BlockIdx m q, v x) ^ 2 := by
    positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
  have hmix := quad_P_block_centered_sq_le m q a v
  have hsq : (∑ x : BlockIdx m q, v x * u x) ^ 2 ≤
      ((1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, v x ^ 2) ^ 2 := by
    calc (∑ x : BlockIdx m q, v x * u x) ^ 2
        ≤ (∑ x : BlockIdx m q, v x ^ 2) * (∑ x : BlockIdx m q, u x ^ 2) := hcs
      _ ≤ (∑ x : BlockIdx m q, v x ^ 2) * ((1 / (q : ℝ)) * ∑ x : BlockIdx m q, v x ^ 2) :=
          mul_le_mul_of_nonneg_left hmix (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ((1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, v x ^ 2) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]; ring
  have hRHS_nn : 0 ≤ (1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, v x ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hvu : -((1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, v x ^ 2) ≤
      ∑ x : BlockIdx m q, v x * u x := by
    nlinarith
  linarith

/-! ### Section 6: Block-Diagonal `W`, Normalized Fourier `H`, and `U, B, C` -/

/-- Block-diagonal Hermitian involution `W = ⊕_{0 ≤ a < m} W_a`. -/
noncomputable def W (m q : ℕ) [Fact q.Prime] :
    Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ :=
  fun i j => if i.1 = j.1 then W_block m q i.1 i.2 j.2 else 0

/-- Primitive `m`-th root of unity `ω_m(k) = exp(2πi k / m)`. -/
noncomputable def fourierPhase (m : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))

/-- Normalized `m × m` discrete Fourier matrix entry `(F_m)_{a, b} = ω_m(a * b) / √m`. -/
noncomputable def fourierEntry (m : ℕ) (a b : Fin m) : ℂ :=
  fourierPhase m ((a.val : ℤ) * (b.val : ℤ)) / (Real.sqrt (m : ℝ) : ℂ)

/-- `H = F_m ⊗ I_{q^(6m-3)}`. -/
noncomputable def H (m q : ℕ) :
    Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ :=
  fun i j => if i.2 = j.2 then fourierEntry m i.1 j.1 else 0

/-- Explicit multiscale unitary `U = W * H`. -/
noncomputable def U (m q : ℕ) [Fact q.Prime] :
    Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ :=
  W m q * H m q

/-- Explicit commuting repair left basis `B = (1 + i W) / √2`. -/
noncomputable def B (m q : ℕ) [Fact q.Prime] :
    Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) • ((1 : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ) +
    Complex.I • W m q)

/-- Explicit commuting repair right basis `C = B * H`. -/
noncomputable def C (m q : ℕ) [Fact q.Prime] :
    Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ :=
  B m q * H m q

lemma fourierPhase_add (m : ℕ) (k l : ℤ) :
    fourierPhase m (k + l) = fourierPhase m k * fourierPhase m l := by
  dsimp [fourierPhase]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma fourierPhase_zero (m : ℕ) : fourierPhase m 0 = 1 := by
  simp [fourierPhase]

lemma star_fourierPhase (m : ℕ) (k : ℤ) :
    star (fourierPhase m k) = fourierPhase m (-k) := by
  rw [Complex.star_def]
  dsimp [fourierPhase]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast,
    map_ofNat, Int.cast_neg]
  ring

lemma norm_fourierPhase (m : ℕ) (k : ℤ) : ‖fourierPhase m k‖ = 1 := by
  dsimp [fourierPhase]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (m : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma norm_fourierEntry (m : ℕ) (a b : Fin m) :
    ‖fourierEntry m a b‖ = 1 / Real.sqrt (m : ℝ) := by
  simp only [fourierEntry, norm_div, norm_fourierPhase, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma fourierPhase_ne_one_of_int_lt {m : ℕ} (hm : 1 ≤ m) {d : ℤ}
    (hd0 : d ≠ 0) (hdlt : |d| < (m : ℤ)) :
    fourierPhase m d ≠ 1 := by
  intro h
  dsimp [fourierPhase] at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (d : ℂ) = (n : ℂ) * (m : ℂ) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
      have := congrArg (· * (m : ℂ)) hn
      rw [div_mul_cancel₀ _ hm_ne] at this
      exact this
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (m : ℂ)) := by linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) h2
  have hmul_int : d = n * (m : ℤ) := by
    have hcast : ((d : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) := by push_cast; exact hmul
    exact Int.cast_injective hcast
  have hn_ne : n ≠ 0 := by
    intro h0; subst h0; simp at hmul_int; exact hd0 hmul_int
  have habs_n : 1 ≤ |n| := Int.one_le_abs hn_ne
  have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  have hge : (m : ℤ) ≤ |d| := by
    rw [hmul_int, abs_mul, abs_of_nonneg hm_nn]
    nlinarith
  omega

lemma sum_fourierPhase_fin {m : ℕ} (hm : 1 ≤ m) {d : ℤ} (hdlt : |d| < (m : ℤ)) :
    ∑ c : Fin m, fourierPhase m ((c.val : ℤ) * d) = if d = 0 then (m : ℂ) else 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [fourierPhase_zero]
  · simp only [hd0, ↓reduceIte]
    let ω : ℂ := fourierPhase m d
    have hω_ne : ω ≠ 1 := fourierPhase_ne_one_of_int_lt hm hd0 hdlt
    have hpow : ∀ c : Fin m, fourierPhase m ((c.val : ℤ) * d) = ω ^ c.val := by
      intro c
      induction c.val with
      | zero => simp [fourierPhase_zero]
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, fourierPhase_add, pow_succ, ← ih]
    have hsum_eq : ∑ c : Fin m, fourierPhase m ((c.val : ℤ) * d) = ∑ k ∈ Finset.range m, ω ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun c _ => hpow c
    rw [hsum_eq, geom_sum_eq hω_ne]
    have hωm : ω ^ m = 1 := by
      dsimp [ω, fourierPhase]
      rw [← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨d, ?_⟩
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne]
    rw [hωm, sub_self, zero_div]

lemma fourierPhase_period (m : ℕ) (k : ℤ) :
    fourierPhase m (k + m) = fourierPhase m k := by
  rw [fourierPhase_add]
  have hm1 : fourierPhase m (m : ℤ) = 1 := by
    by_cases hm0 : m = 0
    · subst hm0; simp [fourierPhase]
    · dsimp [fourierPhase]
      rw [Complex.exp_eq_one_iff]
      refine ⟨1, ?_⟩
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      push_cast; field_simp [hm_ne]
  rw [hm1, mul_one]

lemma fourierPhase_mod (m : ℕ) (k l : ℤ) (h : k % (m : ℤ) = l % (m : ℤ)) :
    fourierPhase m k = fourierPhase m l := by
  have hdvd : (m : ℤ) ∣ (k - l) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, sub_self, Int.zero_emod]
  rcases hdvd with ⟨t, ht⟩
  have hkl : k = l + t * m := by linarith
  rw [hkl, fourierPhase_add]
  have htm : fourierPhase m (t * m) = 1 := by
    by_cases hm0 : m = 0
    · subst hm0; simp [fourierPhase]
    · dsimp [fourierPhase]
      rw [Complex.exp_eq_one_iff]
      refine ⟨t, ?_⟩
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      push_cast; field_simp [hm_ne]
  rw [htm, mul_one]

theorem W_conjTranspose (m q : ℕ) [Fact q.Prime] : (W m q)ᴴ = W m q := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.conjTranspose_apply, W]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have h := congrFun (congrFun (W_block_conjTranspose m q a) x) y
    simpa [Matrix.conjTranspose_apply] using h
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

theorem W_unitary (m q : ℕ) [Fact q.Prime] : (W m q)ᴴ * W m q = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      have h1 : ∑ z : BlockIdx m q, (W m q)ᴴ (a, x) (a, z) * W m q (a, z) (a, y) =
          ((W_block m q a)ᴴ * W_block m q a) x y := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => by simp [Matrix.conjTranspose_apply, W]
      rw [h1, W_block_unitary m q a]
      by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
    · simp only [W, Matrix.conjTranspose_apply, hab, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      have hne : (a, x) ≠ (b, y) := fun h => hab (congrArg Prod.fst h)
      rw [Matrix.one_apply_ne hne]
  · intro c _ hca
    refine Finset.sum_eq_zero fun z _ => by simp [Matrix.conjTranspose_apply, W, hca]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

theorem W_mul_W (m q : ℕ) [Fact q.Prime] : W m q * W m q = 1 := by
  have h := W_unitary m q
  rwa [W_conjTranspose] at h

theorem H_unitary (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) : (H m q)ᴴ * H m q = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_sq : (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le, Complex.ofReal_natCast]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ c : Fin m,
      ∑ z : BlockIdx m q, (H m q)ᴴ (a, x) (c, z) * H m q (c, z) (b, y) =
      if x = y then star (fourierEntry m c a) * fourierEntry m c b else 0 := by
    intro c
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp [Matrix.conjTranspose_apply, H]
      · simp [Matrix.conjTranspose_apply, H, hxy]
    · intro z _ hzx; simp [Matrix.conjTranspose_apply, H, hzx]
    · intro hmem; exact absurd (Finset.mem_univ x) hmem
  simp_rw [hinner]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hterm : ∀ c : Fin m,
        star (fourierEntry m c a) * fourierEntry m c b =
        (1 / (m : ℂ)) * fourierPhase m ((c.val : ℤ) * ((b.val : ℤ) - (a.val : ℤ))) := by
      intro c
      simp only [fourierEntry, star_div₀, star_fourierPhase, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, hsqrt_sq, ← fourierPhase_add]
      have harg : -((c.val : ℤ) * (a.val : ℤ)) + (c.val : ℤ) * (b.val : ℤ) =
          (c.val : ℤ) * ((b.val : ℤ) - (a.val : ℤ)) := by ring
      rw [harg]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hdlt : |(b.val : ℤ) - (a.val : ℤ)| < (m : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    rw [sum_fourierPhase_fin hm hdlt]
    by_cases hab : a = b
    · subst hab
      simp only [sub_self, ↓reduceIte, Matrix.one_apply_eq]
      field_simp [hm_ne]
    · have hsub : (b.val : ℤ) - (a.val : ℤ) ≠ 0 := by
        intro h; apply hab; apply Fin.ext; omega
      simp only [hsub, ↓reduceIte, mul_zero]
      have hne : (a, x) ≠ (b, x) := fun h => hab (congrArg Prod.fst h)
      rw [Matrix.one_apply_ne hne]
  · simp only [hxy, ↓reduceIte, Finset.sum_const_zero]
    have hne : (a, x) ≠ (b, y) := fun h => hxy (congrArg Prod.snd h)
    rw [Matrix.one_apply_ne hne]

theorem U_unitary (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    (U m q)ᴴ * U m q = 1 := by
  calc (U m q)ᴴ * U m q
      = (H m q)ᴴ * ((W m q)ᴴ * W m q) * H m q := by
        simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [W_unitary m q, Matrix.mul_one, H_unitary m q hm]

theorem B_unitary (m q : ℕ) [Fact q.Prime] :
    (B m q)ᴴ * B m q = 1 := by
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hB_adj : (B m q)ᴴ = (1 / (Real.sqrt 2 : ℂ)) •
      ((1 : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ) - Complex.I • W m q) := by
    dsimp [B]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, W_conjTranspose]
    simp [Complex.star_def, sub_eq_add_neg]
  rw [hB_adj]
  dsimp [B]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, W_mul_W]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [hI2]
  have hsimp : (1 : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ) + Complex.I • W m q -
      (Complex.I • W m q + (-1 : ℂ) • (1 : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ)) =
      (2 : ℂ) • (1 : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ) := by
    ext i j; simp; ring
  rw [hsimp, smul_smul]
  have hcoeff : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * (2 : ℂ) = 1 := by
    rw [div_mul_div_comm, one_mul, hsqrt2_sq]
    norm_num
  rw [hcoeff, one_smul]

theorem C_unitary (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    (C m q)ᴴ * C m q = 1 := by
  calc (C m q)ᴴ * C m q
      = (H m q)ᴴ * ((B m q)ᴴ * B m q) * H m q := by
        simp [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [B_unitary m q, Matrix.mul_one, H_unitary m q hm]

theorem B_conjTranspose_mul_C (m q : ℕ) [Fact q.Prime] :
    (B m q)ᴴ * C m q = H m q := by
  calc (B m q)ᴴ * C m q = ((B m q)ᴴ * B m q) * H m q := by simp [C, Matrix.mul_assoc]
    _ = H m q := by rw [B_unitary m q, Matrix.one_mul]

lemma row_support_H (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (i : MultiscaleIdx m q) :
    (Finset.univ.filter fun j : MultiscaleIdx m q => H m q i j ≠ 0).card = m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : ∀ a b : Fin m, fourierEntry m a b ≠ 0 := by
    intro a b h
    have hn := norm_fourierEntry m a b
    rw [h, norm_zero] at hn
    have hpos : 0 < 1 / Real.sqrt (m : ℝ) := by positivity
    linarith
  have heq : (Finset.univ.filter fun j : MultiscaleIdx m q => H m q i j ≠ 0) =
      Finset.univ.image (fun b : Fin m => (b, i.2)) := by
    ext ⟨b, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      exists_eq_left']
    dsimp [H]
    by_cases h : i.2 = y
    · subst h; simp [hne]
    · simp [h, Ne.symm h]
  rw [heq, Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

lemma maxRowSupport_H (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    maxRowSupport (H m q) = m := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  dsimp [maxRowSupport]
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (row_support_H m q hm i).le
  · have i0 : MultiscaleIdx m q := Classical.arbitrary _
    exact (row_support_H m q hm i0).ge.trans
      (Finset.le_sup (f := fun i : MultiscaleIdx m q =>
        (Finset.univ.filter fun j : MultiscaleIdx m q => H m q i j ≠ 0).card)
        (Finset.mem_univ i0))

lemma pinchOp_comm_of_fiber_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A B : Matrix (α × β) (α × β) ℂ) (c : ℝ)
    (hsum : ∀ x : β, ∑ b : α, atom B (b, x) = ∑ a : α, atom A (a, x))
    (hnorm : ∀ (a b : α) (x y : β),
      ‖(Aᴴ * B) (a, x) (b, y)‖ ^ 2 = if x = y then c else 0) :
    pinchOp A * pinchOp B = pinchOp B * pinchOp A := by
  have hAB_inner : ∀ (a b : α) (x y : β),
      ⟪atom A (a, x), atom B (b, y)⟫_ℂ = if x = y then (c : ℂ) else 0 := by
    intro a b x y
    rw [inner_atom_atom, hnorm a b x y]
    split_ifs <;> simp
  have hBA_inner : ∀ (b a : α) (y x : β),
      ⟪atom B (b, y), atom A (a, x)⟫_ℂ = if x = y then (c : ℂ) else 0 := by
    intro b a y x
    rw [← inner_conj_symm, hAB_inner a b x y]
    split_ifs <;> simp
  ext v : 1
  change pinchOp A (pinchOp B v) = pinchOp B (pinchOp A v)
  rw [pinchOp_apply, pinchOp_apply, pinchOp_apply, pinchOp_apply]
  simp only [inner_sum, inner_smul_right, Fintype.sum_prod_type]
  have hLHS :
      ∑ a : α, ∑ x : β,
        (∑ b : α, ∑ y : β,
          ⟪atom B (b, y), v⟫_ℂ * ⟪atom A (a, x), atom B (b, y)⟫_ℂ) • atom A (a, x) =
      ∑ x : β, ((c : ℂ) * ⟪∑ b : α, atom B (b, x), v⟫_ℂ) • (∑ a : α, atom A (a, x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcoeff : ∀ a : α,
        ∑ b : α, ∑ y : β, ⟪atom B (b, y), v⟫_ℂ * ⟪atom A (a, x), atom B (b, y)⟫_ℂ =
        (c : ℂ) * ⟪∑ b : α, atom B (b, x), v⟫_ℂ := by
      intro a
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [hAB_inner a b x x]; simp [mul_comm]
      · intro y _ hyx; rw [hAB_inner a b x y]; simp [Ne.symm hyx]
      · intro hmem; exact absurd (Finset.mem_univ x) hmem
    simp_rw [hcoeff, ← Finset.smul_sum]
  have hRHS :
      ∑ b : α, ∑ y : β,
        (∑ a : α, ∑ x : β,
          ⟪atom A (a, x), v⟫_ℂ * ⟪atom B (b, y), atom A (a, x)⟫_ℂ) • atom B (b, y) =
      ∑ x : β, ((c : ℂ) * ⟪∑ a : α, atom A (a, x), v⟫_ℂ) • (∑ b : α, atom B (b, x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcoeff : ∀ b : α,
        ∑ a : α, ∑ x : β, ⟪atom A (a, x), v⟫_ℂ * ⟪atom B (b, y), atom A (a, x)⟫_ℂ =
        (c : ℂ) * ⟪∑ a : α, atom A (a, y), v⟫_ℂ := by
      intro b
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single y]
      · rw [hBA_inner b a y y]; simp [mul_comm]
      · intro x _ hxy; rw [hBA_inner b a y x]; simp [hxy]
      · intro hmem; exact absurd (Finset.mem_univ y) hmem
    simp_rw [hcoeff, ← Finset.smul_sum]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun x _ => by rw [hsum x]

theorem pinchOp_B_comm_C (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    pinchOp (B m q) * pinchOp (C m q) = pinchOp (C m q) * pinchOp (B m q) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_unit : (H m q)ᴴ * H m q = 1 := H_unitary m q hm
  have hH_right : H m q * (H m q)ᴴ = 1 := unitary_mul_conjTranspose (H m q) hH_unit
  have hsum_apply : ∀ (s : Finset (Fin m))
      (f : Fin m → EuclideanSpace ℂ (MultiscaleIdx m q × MultiscaleIdx m q))
      (p : MultiscaleIdx m q × MultiscaleIdx m q),
      (∑ i ∈ s, f i).ofLp p = ∑ i ∈ s, (f i).ofLp p := by
    intro s f p
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  refine pinchOp_comm_of_fiber_eq (B m q) (C m q) (1 / (m : ℝ)) ?_ ?_
  · intro x
    apply PiLp.ext
    rintro ⟨k, l⟩
    rw [hsum_apply, hsum_apply]
    simp only [atom_apply]
    have hC_ent : ∀ (p : MultiscaleIdx m q) (b : Fin m),
        C m q p (b, x) = ∑ a : Fin m, B m q p (a, x) * fourierEntry m a b := by
      intro p b
      dsimp [C]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [H]
      · intro z _ hzx; simp [H, hzx]
      · intro hmem; exact absurd (Finset.mem_univ x) hmem
    have hinner : ∀ b : Fin m,
        C m q k (b, x) * star (C m q l (b, x)) =
        ∑ a : Fin m, ∑ a' : Fin m,
          (B m q k (a, x) * star (B m q l (a', x))) *
          (fourierEntry m a b * star (fourierEntry m a' b)) := by
      intro b
      rw [hC_ent k b, hC_ent l b, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [star_mul]; ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hrow : ∀ a' : Fin m,
        ∑ b : Fin m, fourierEntry m a b * star (fourierEntry m a' b) =
        if a = a' then 1 else 0 := by
      intro a'
      have h1 : (H m q * (H m q)ᴴ) (a, x) (a', x) =
          ∑ b : Fin m, fourierEntry m a b * star (fourierEntry m a' b) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single x]
        · simp [H, Matrix.conjTranspose_apply]
        · intro z _ hzx; simp [H, Ne.symm hzx]
        · intro hmem; exact absurd (Finset.mem_univ x) hmem
      rw [← h1, hH_right, Matrix.one_apply]
      by_cases ha : a = a' <;> simp [ha]
    have hcollapse : ∀ a' : Fin m,
        ∑ b : Fin m, (B m q k (a, x) * star (B m q l (a', x))) *
          (fourierEntry m a b * star (fourierEntry m a' b)) =
        if a' = a then B m q k (a, x) * star (B m q l (a, x)) else 0 := by
      intro a'
      rw [← Finset.mul_sum, hrow a']
      by_cases ha : a' = a
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    simp_rw [hcollapse]
    simp
  · intro a b x y
    rw [B_conjTranspose_mul_C]
    dsimp [H]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, norm_fourierEntry, div_pow, one_pow, Real.sq_sqrt hm_pos.le]
    · simp [hxy]

/-! ### Section 7: Structural Properties of `U m q` -/

lemma U_apply (m q : ℕ) [Fact q.Prime] (a b : Fin m) (x y : BlockIdx m q) :
    U m q (a, x) (b, y) = W_block m q a x y * fourierEntry m a b := by
  dsimp [U]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single y]
    · simp [W, H]
    · intro z _ hzy; simp [W, H, hzy]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  · intro c _ hca
    refine Finset.sum_eq_zero fun z _ => by simp [W, Ne.symm hca]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

lemma norm_U_apply (m q : ℕ) [Fact q.Prime] (a b : Fin m) (x y : BlockIdx m q) :
    ‖U m q (a, x) (b, y)‖ = ‖W_block m q a x y‖ / Real.sqrt (m : ℝ) := by
  rw [U_apply, norm_mul, norm_fourierEntry]
  ring

lemma norm_sq_U_apply (m q : ℕ) [Fact q.Prime] (a b : Fin m) (x y : BlockIdx m q) :
    ‖U m q (a, x) (b, y)‖ ^ 2 = P_block m q a x y / (m : ℝ) := by
  rw [norm_U_apply, div_pow, Real.sq_sqrt (Nat.cast_nonneg m), norm_sq_W_block_eq_P_block]

/-- Color-balanced columns: every column of `U` has squared mass `1 / m` in each color `a`. -/
theorem color_balanced_U (m q : ℕ) [Fact q.Prime] (a : Fin m) (j : MultiscaleIdx m q) :
    ∑ i ∈ Finset.univ.filter (fun i : MultiscaleIdx m q => i.1 = a), ‖U m q i j‖ ^ 2 =
      1 / (m : ℝ) := by
  rcases j with ⟨b, y⟩
  have hfilt : (Finset.univ.filter fun i : MultiscaleIdx m q => i.1 = a) =
      Finset.univ.image (fun x : BlockIdx m q => (a, x)) := by
    ext ⟨c, x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨x, rfl, rfl⟩
    · rintro ⟨_, rfl, _⟩; rfl
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  simp_rw [norm_sq_U_apply, ← Finset.sum_div]
  have hcol : ∑ x : BlockIdx m q, P_block m q a x y = 1 := by
    have hunit := W_block_unitary m q a
    have h1 : ∑ x : BlockIdx m q, ‖W_block m q a x y‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum]
      have h2 : ∀ x : BlockIdx m q,
          ((‖W_block m q a x y‖ ^ 2 : ℝ) : ℂ) = star (W_block m q a x y) * W_block m q a x y :=
        fun x => (star_mul_eq_norm_sq _).symm
      simp_rw [h2]
      have hyy : ((W_block m q a)ᴴ * W_block m q a) y y = 1 := by rw [hunit]; simp
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hyy
    simpa [norm_sq_W_block_eq_P_block] using h1
  rw [hcol]

/-- Directed scale separation `δ = 1 / q`, uniform in `m ≥ 2`. -/
theorem directed_separation_U (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m)
    (i k j : MultiscaleIdx m q) (hik : i.1 < k.1) :
    (∑ l : MultiscaleIdx m q, ‖U m q i l‖) * ‖U m q k j‖ ≤ 1 / (q : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  rcases i with ⟨a, x⟩
  rcases k with ⟨c, z⟩
  rcases j with ⟨b, y⟩
  have hrow : ∑ l : MultiscaleIdx m q, ‖U m q (a, x) l‖ =
      Real.sqrt (m : ℝ) * (q : ℝ) ^ (2 * m - 1 + a.val) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ b' : Fin m,
        ∑ y' : BlockIdx m q, ‖U m q (a, x) (b', y')‖ =
        (q : ℝ) ^ (2 * m - 1 + a.val) / Real.sqrt (m : ℝ) := by
      intro b'
      simp_rw [norm_U_apply, ← Finset.sum_div, sum_norm_row_W_block m q hm a x]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    field_simp [hsqrt_pos.ne']
    rw [Real.sq_sqrt hm_pos.le]
  have hentry : ‖U m q (c, z) (b, y)‖ ≤
      (1 / (q : ℝ) ^ (2 * m - 1 + c.val)) / Real.sqrt (m : ℝ) := by
    rw [norm_U_apply]
    exact div_le_div_of_nonneg_right (norm_W_block_le m q hm c z y) (Real.sqrt_nonneg _)
  rw [hrow]
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  calc Real.sqrt (m : ℝ) * (q : ℝ) ^ (2 * m - 1 + a.val) * ‖U m q (c, z) (b, y)‖
      ≤ Real.sqrt (m : ℝ) * (q : ℝ) ^ (2 * m - 1 + a.val) *
          ((1 / (q : ℝ) ^ (2 * m - 1 + c.val)) / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hentry (by positivity)
    _ = (q : ℝ) ^ (2 * m - 1 + a.val) / (q : ℝ) ^ (2 * m - 1 + c.val) := by
        field_simp [hsqrt_pos.ne']
    _ ≤ 1 / (q : ℝ) := by
        have hlt : a.val + 1 ≤ c.val := hik
        rw [div_le_div_iff₀ (by positivity) hq_pos, one_mul]
        calc (q : ℝ) ^ (2 * m - 1 + a.val) * (q : ℝ)
            = (q : ℝ) ^ (2 * m - 1 + a.val + 1) := by rw [pow_succ]
          _ ≤ (q : ℝ) ^ (2 * m - 1 + c.val) :=
              pow_le_pow_right₀ hq_ge1 (by omega)

/-- Centered mixing of `U m q`: operator norm of `(|U|² - 1/n)` is `≤ q^(-1/2)`. -/
theorem centered_mixing_U (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m)
    (v : MultiscaleIdx m q → ℝ) :
    ∑ i : MultiscaleIdx m q,
        (∑ j : MultiscaleIdx m q,
          (‖U m q i j‖ ^ 2 - 1 / (Fintype.card (MultiscaleIdx m q) : ℝ)) * v j) ^ 2 ≤
      (1 / Real.sqrt (q : ℝ)) ^ 2 * ∑ j : MultiscaleIdx m q, v j ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  let w : BlockIdx m q → ℝ := fun y => (1 / (m : ℝ)) * ∑ b : Fin m, v (b, y)
  have hcard : (1 : ℝ) / (Fintype.card (MultiscaleIdx m q) : ℝ) =
      (1 / (Fintype.card (BlockIdx m q) : ℝ)) / (m : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp [hm_pos.ne']
  have hrow_eq : ∀ (a : Fin m) (x : BlockIdx m q),
      ∑ j : MultiscaleIdx m q,
        (‖U m q (a, x) j‖ ^ 2 - 1 / (Fintype.card (MultiscaleIdx m q) : ℝ)) * v j =
      ∑ y : BlockIdx m q,
        (P_block m q a x y - 1 / (Fintype.card (BlockIdx m q) : ℝ)) * w y := by
    intro a x
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [norm_sq_U_apply, hcard]
    dsimp [w]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [Fintype.sum_prod_type]
  simp_rw [hrow_eq]
  have hsum_a :
      ∑ a : Fin m, ∑ x : BlockIdx m q,
        (∑ y : BlockIdx m q,
          (P_block m q a x y - 1 / (Fintype.card (BlockIdx m q) : ℝ)) * w y) ^ 2 ≤
      (m : ℝ) * ((1 / (q : ℝ)) * ∑ y : BlockIdx m q, w y ^ 2) := by
    calc ∑ a : Fin m, ∑ x : BlockIdx m q,
            (∑ y : BlockIdx m q,
              (P_block m q a x y - 1 / (Fintype.card (BlockIdx m q) : ℝ)) * w y) ^ 2
        ≤ ∑ _a : Fin m, ((1 / (q : ℝ)) * ∑ y : BlockIdx m q, w y ^ 2) :=
          Finset.sum_le_sum fun a _ => quad_P_block_centered_sq_le m q a w
      _ = (m : ℝ) * ((1 / (q : ℝ)) * ∑ y : BlockIdx m q, w y ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hw_le : (m : ℝ) * ∑ y : BlockIdx m q, w y ^ 2 ≤ ∑ j : MultiscaleIdx m q, v j ^ 2 := by
    rw [Fintype.sum_prod_type (f := fun j : MultiscaleIdx m q => v j ^ 2), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    dsimp [w]
    have hcs : (∑ b : Fin m, v (b, y)) ^ 2 ≤ (m : ℝ) * ∑ b : Fin m, v (b, y) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin m))
        (fun _ => (1 : ℝ)) (fun b => v (b, y))
      simpa [Finset.card_univ, Fintype.card_fin] using h
    rw [mul_pow, div_pow, one_pow]
    have h1 : (m : ℝ) * (1 / (m : ℝ) ^ 2 * (∑ b : Fin m, v (b, y)) ^ 2) =
        (∑ b : Fin m, v (b, y)) ^ 2 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    rw [h1, div_le_iff₀ hm_pos]
    linarith
  rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  calc ∑ a : Fin m, ∑ x : BlockIdx m q,
          (∑ y : BlockIdx m q,
            (P_block m q a x y - 1 / (Fintype.card (BlockIdx m q) : ℝ)) * w y) ^ 2
      ≤ (m : ℝ) * ((1 / (q : ℝ)) * ∑ y : BlockIdx m q, w y ^ 2) := hsum_a
    _ = (1 / (q : ℝ)) * ((m : ℝ) * ∑ y : BlockIdx m q, w y ^ 2) := by ring
    _ ≤ (1 / (q : ℝ)) * ∑ j : MultiscaleIdx m q, v j ^ 2 :=
        mul_le_mul_of_nonneg_left hw_le (by positivity)

/-- Maximum column `ℓ¹ / √n` bound: `∑ i, ‖U i j‖ ≤ √n * q^(-1/2)`. -/
theorem sum_norm_col_U_le (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (j : MultiscaleIdx m q) :
    ∑ i : MultiscaleIdx m q, ‖U m q i j‖ ≤
      Real.sqrt (Fintype.card (MultiscaleIdx m q) : ℝ) * (1 / Real.sqrt (q : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  rcases j with ⟨b, y⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin m,
      ∑ x : BlockIdx m q, ‖U m q (a, x) (b, y)‖ =
      (q : ℝ) ^ (2 * m - 1 + a.val) / Real.sqrt (m : ℝ) := by
    intro a
    simp_rw [norm_U_apply, ← Finset.sum_div, sum_norm_col_W_block m q hm a y]
  simp_rw [hinner]
  have hterm_le : ∀ a : Fin m,
      (q : ℝ) ^ (2 * m - 1 + a.val) / Real.sqrt (m : ℝ) ≤
      (q : ℝ) ^ (3 * m - 2) / Real.sqrt (m : ℝ) := by
    intro a
    refine div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hq_ge1 (show 2 * m - 1 + a.val ≤ 3 * m - 2 by have := a.isLt; omega))
      (Real.sqrt_nonneg _)
  have hsum_le :
      ∑ a : Fin m, (q : ℝ) ^ (2 * m - 1 + a.val) / Real.sqrt (m : ℝ) ≤
      Real.sqrt (m : ℝ) * (q : ℝ) ^ (3 * m - 2) := by
    calc ∑ a : Fin m, (q : ℝ) ^ (2 * m - 1 + a.val) / Real.sqrt (m : ℝ)
        ≤ ∑ _a : Fin m, ((q : ℝ) ^ (3 * m - 2) / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum fun a _ => hterm_le a
      _ = (m : ℝ) * ((q : ℝ) ^ (3 * m - 2) / Real.sqrt (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.sqrt (m : ℝ) * (q : ℝ) ^ (3 * m - 2) := by
          have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
          field_simp [hsqrt_pos.ne']
          rw [Real.sq_sqrt hm_pos.le]
  have hRHS_eq :
      Real.sqrt (Fintype.card (MultiscaleIdx m q) : ℝ) * (1 / Real.sqrt (q : ℝ)) =
      Real.sqrt (m : ℝ) * (q : ℝ) ^ (3 * m - 2) := by
    rw [card_multiscaleIdx m q hm, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg m)]
    have hpow : (q : ℝ) ^ (6 * m - 3) = ((q : ℝ) ^ (3 * m - 2)) ^ 2 * (q : ℝ) := by
      rw [← pow_mul, ← pow_succ]
      congr 1; omega
    rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsqrtq_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    field_simp [hsqrtq_ne]
  rw [hRHS_eq]
  exact hsum_le

/-!
### Section 7: Mixed-Rank Two-Color Fourier Repair (`K_mix`, `Z_mix`, `D_mix`, `G_mix`)
-/

/-- General commutation criterion for `pinchOp D` and `pinchOp (D * K)` when `K` is block-flat
with respect to row and column partition maps `rowClass, colClass : ι → κ`. -/
lemma pinchOp_comm_of_block_flat {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (D K : Matrix ι ι ℂ) (hD : Dᴴ * D = 1) (hK : Kᴴ * K = 1)
    (rowClass colClass : ι → κ) (c : κ → ℝ)
    (hflat : ∀ i j : ι, ‖K i j‖ ^ 2 = if rowClass i = colClass j then c (rowClass i) else 0) :
    pinchOp D * pinchOp (D * K) = pinchOp (D * K) * pinchOp D := by
  have hKKH : K * Kᴴ = 1 := mul_eq_one_comm.mp hK
  have hDK_mul : Dᴴ * (D * K) = K := by rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
  have hinner_DG : ∀ i j : ι,
      ⟪atom D i, atom (D * K) j⟫_ℂ =
        if rowClass i = colClass j then (c (rowClass i) : ℂ) else 0 := by
    intro i j
    rw [inner_atom_atom, hDK_mul, hflat i j]
    split_ifs <;> simp
  have hinner_GD : ∀ j i : ι,
      ⟪atom (D * K) j, atom D i⟫_ℂ =
        if rowClass i = colClass j then (c (rowClass i) : ℂ) else 0 := by
    intro j i
    rw [← inner_conj_symm, hinner_DG i j]
    split_ifs <;> simp
  have hK_zero : ∀ i j : ι, rowClass i ≠ colClass j → K i j = 0 := by
    intro i j hne
    have hsq : ‖K i j‖ ^ 2 = 0 := by rw [hflat i j, if_neg hne]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hfiber_sum : ∀ k : κ,
      ∑ j ∈ Finset.univ.filter (fun j => colClass j = k), atom (D * K) j =
      ∑ i ∈ Finset.univ.filter (fun i => rowClass i = k), atom D i := by
    intro k
    ext ⟨r, s⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, atom_apply]
    change ∑ j ∈ Finset.univ.filter (fun j => colClass j = k),
        (D * K) r j * star ((D * K) s j) =
      ∑ i ∈ Finset.univ.filter (fun i => rowClass i = k),
        D r i * star (D s i)
    have hstep :
        ∑ j ∈ Finset.univ.filter (fun j => colClass j = k),
          (D * K) r j * star ((D * K) s j) =
        ∑ i₁ : ι, ∑ i₂ : ι, D r i₁ * star (D s i₂) *
          (∑ j ∈ Finset.univ.filter (fun j => colClass j = k), K i₁ j * star (K i₂ j)) := by
      simp_rw [Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep]
    have hinner_K : ∀ i₁ i₂ : ι,
        ∑ j ∈ Finset.univ.filter (fun j => colClass j = k), K i₁ j * star (K i₂ j) =
        if rowClass i₁ = k ∧ i₁ = i₂ then 1 else 0 := by
      intro i₁ i₂
      by_cases hi1 : rowClass i₁ = k
      · have hfilt :
            ∑ j ∈ Finset.univ.filter (fun j => colClass j = k), K i₁ j * star (K i₂ j) =
            ∑ j : ι, K i₁ j * star (K i₂ j) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
          have hne : colClass j ≠ k := by simpa [Finset.mem_filter] using hnot
          have h0 : K i₁ j = 0 := hK_zero i₁ j (by rw [hi1]; exact Ne.symm hne)
          simp [h0]
        rw [hfilt]
        have hmul : ∑ j : ι, K i₁ j * star (K i₂ j) = (K * Kᴴ) i₁ i₂ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_apply]
        rw [hmul, hKKH]
        by_cases heq : i₁ = i₂
        · subst heq; simp [hi1]
        · simp [hi1, heq, Matrix.one_apply_ne heq]
      · have h0 : ∀ j ∈ Finset.univ.filter (fun j => colClass j = k),
            K i₁ j * star (K i₂ j) = 0 := by
          intro j hj
          have hcj : colClass j = k := (Finset.mem_filter.mp hj).2
          have hne : rowClass i₁ ≠ colClass j := by rw [hcj]; exact hi1
          simp [hK_zero i₁ j hne]
        rw [Finset.sum_eq_zero h0, if_neg (by tauto)]
    simp_rw [hinner_K]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    by_cases hi1 : rowClass i₁ = k
    · simp only [hi1, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i₂ _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
    · simp [hi1]
  ext v : 1
  change pinchOp D (pinchOp (D * K) v) = pinchOp (D * K) (pinchOp D v)
  rw [pinchOp_apply, pinchOp_apply, pinchOp_apply, pinchOp_apply]
  simp only [inner_sum, inner_smul_right]
  have hLHS :
      ∑ i : ι, (∑ j : ι, ⟪atom (D * K) j, v⟫_ℂ * ⟪atom D i, atom (D * K) j⟫_ℂ) • atom D i =
      ∑ k ∈ Finset.univ.image rowClass,
        ((c k : ℂ) * ⟪∑ j ∈ Finset.univ.filter (fun j => colClass j = k), atom (D * K) j, v⟫_ℂ) •
          (∑ i ∈ Finset.univ.filter (fun i => rowClass i = k), atom D i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := rowClass)
      (fun i _ => Finset.mem_image_of_mem rowClass (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcoeff : ∀ i ∈ Finset.univ.filter (fun i => rowClass i = k),
        ∑ j : ι, ⟪atom (D * K) j, v⟫_ℂ * ⟪atom D i, atom (D * K) j⟫_ℂ =
        (c k : ℂ) * ⟪∑ j ∈ Finset.univ.filter (fun j => colClass j = k), atom (D * K) j, v⟫_ℂ := by
      intro i hi
      have hri : rowClass i = k := (Finset.mem_filter.mp hi).2
      rw [sum_inner, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.filter_subset (fun j => colClass j = k) Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hcj : colClass j = k := (Finset.mem_filter.mp hj).2
        rw [hinner_DG i j, hri, hcj, if_pos rfl, mul_comm]
      · intro j _ hnot
        have hne : colClass j ≠ k := by simpa [Finset.mem_filter] using hnot
        rw [hinner_DG i j, hri, if_neg (Ne.symm hne), mul_zero]
    rw [Finset.sum_congr rfl fun i hi => by rw [hcoeff i hi], ← Finset.smul_sum]
  have hRHS :
      ∑ j : ι, (∑ i : ι, ⟪atom D i, v⟫_ℂ * ⟪atom (D * K) j, atom D i⟫_ℂ) • atom (D * K) j =
      ∑ k ∈ Finset.univ.image colClass,
        ((c k : ℂ) * ⟪∑ i ∈ Finset.univ.filter (fun i => rowClass i = k), atom D i, v⟫_ℂ) •
          (∑ j ∈ Finset.univ.filter (fun j => colClass j = k), atom (D * K) j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := colClass)
      (fun j _ => Finset.mem_image_of_mem colClass (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcoeff : ∀ j ∈ Finset.univ.filter (fun j => colClass j = k),
        ∑ i : ι, ⟪atom D i, v⟫_ℂ * ⟪atom (D * K) j, atom D i⟫_ℂ =
        (c k : ℂ) * ⟪∑ i ∈ Finset.univ.filter (fun i => rowClass i = k), atom D i, v⟫_ℂ := by
      intro j hj
      have hcj : colClass j = k := (Finset.mem_filter.mp hj).2
      rw [sum_inner, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.filter_subset (fun i => rowClass i = k) Finset.univ)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hri : rowClass i = k := (Finset.mem_filter.mp hi).2
        rw [hinner_GD j i, hri, hcj, if_pos rfl, mul_comm]
      · intro i _ hnot
        have hne : rowClass i ≠ k := by simpa [Finset.mem_filter] using hnot
        rw [hinner_GD j i, hcj, if_neg hne, mul_zero]
    rw [Finset.sum_congr rfl fun j hj => by rw [hcoeff j hj], ← Finset.smul_sum]
  rw [hLHS, hRHS]
  -- Both sums agree termwise on `image rowClass ∪ image colClass` because missing classes have empty fiber sums
  have hL_ext :
      ∑ k ∈ Finset.univ.image rowClass,
        ((c k : ℂ) * ⟪∑ j ∈ Finset.univ.filter (fun j => colClass j = k), atom (D * K) j, v⟫_ℂ) •
          (∑ i ∈ Finset.univ.filter (fun i => rowClass i = k), atom D i) =
      ∑ k ∈ Finset.univ.image rowClass ∪ Finset.univ.image colClass,
        ((c k : ℂ) * ⟪∑ j ∈ Finset.univ.filter (fun j => colClass j = k), atom (D * K) j, v⟫_ℂ) •
          (∑ i ∈ Finset.univ.filter (fun i => rowClass i = k), atom D i) := by
    refine Finset.sum_subset Finset.subset_union_left fun k _ hnot => ?_
    have hemp : Finset.univ.filter (fun i : ι => rowClass i = k) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    simp [hemp]
  have hR_ext :
      ∑ k ∈ Finset.univ.image colClass,
        ((c k : ℂ) * ⟪∑ i ∈ Finset.univ.filter (fun i => rowClass i = k), atom D i, v⟫_ℂ) •
          (∑ j ∈ Finset.univ.filter (fun j => colClass j = k), atom (D * K) j) =
      ∑ k ∈ Finset.univ.image rowClass ∪ Finset.univ.image colClass,
        ((c k : ℂ) * ⟪∑ i ∈ Finset.univ.filter (fun i => rowClass i = k), atom D i, v⟫_ℂ) •
          (∑ j ∈ Finset.univ.filter (fun j => colClass j = k), atom (D * K) j) := by
    refine Finset.sum_subset Finset.subset_union_right fun k _ hnot => ?_
    have hemp : Finset.univ.filter (fun j : ι => colClass j = k) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
    simp [hemp]
  rw [hL_ext, hR_ext]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hfiber_sum k]

/-- One-dimensional character orthogonality on `ZMod q`. -/
private lemma sum_stdAddChar_zmod (q : ℕ) [Fact q.Prime] (a : ZMod q) :
    ∑ z : ZMod q, ZMod.stdAddChar (N := q) (z * a) = if a = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar q)
  simpa [ZMod.card, mul_comm] using h

/-- Exact evaluation of `∑ z, A0 q x z * χ(z · v)`. -/
private lemma sum_A0_mul_char_pos (q : ℕ) [Fact q.Prime] (x v : Idx q) :
    ∑ z : Idx q, A0 q x z * ZMod.stdAddChar (N := q) (sympDot z v) =
      if x.1 = v.2.2 ∧ x.2.2 = -v.1 - v.2.1 * v.2.2 then
        (q : ℂ) * ZMod.stdAddChar (N := q) (-(x.2.1 * v.2.1))
      else 0 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases x with ⟨x1, x2, x3⟩
  rcases v with ⟨v1, v2, v3⟩
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ z1 : ZMod q,
      ∑ z2 : ZMod q, ∑ z3 : ZMod q,
        A0 q (x1, x2, x3) (z1, z2, z3) * ZMod.stdAddChar (N := q) (sympDot (z1, z2, z3) (v1, v2, v3)) =
      (1 / (q : ℂ)) * ZMod.stdAddChar (N := q) (-(x2 * v2)) *
        ZMod.stdAddChar (N := q) (z1 * (x3 + v1 + x1 * v2)) *
        (∑ z3 : ZMod q, ZMod.stdAddChar (N := q) (z3 * (v3 - x1))) := by
    intro z1
    rw [Finset.sum_eq_single (x1 * z1 - x2)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z3 _ => ?_
      have hcond : x2 + (x1 * z1 - x2) = x1 * z1 := by ring
      simp only [A0, hcond, ↓reduceIte, sympDot]
      rw [div_eq_mul_inv, one_div]
      have hphase :
          ZMod.stdAddChar (N := q) (x3 * z1 - z3 * x1) *
            ZMod.stdAddChar (N := q) (z1 * v1 + (x1 * z1 - x2) * v2 + z3 * v3) =
          ZMod.stdAddChar (N := q) (-(x2 * v2)) *
            ZMod.stdAddChar (N := q) (z1 * (x3 + v1 + x1 * v2)) *
            ZMod.stdAddChar (N := q) (z3 * (v3 - x1)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1; ring
      calc ZMod.stdAddChar (N := q) (x3 * z1 - z3 * x1) * (q : ℂ)⁻¹ *
              ZMod.stdAddChar (N := q) (z1 * v1 + (x1 * z1 - x2) * v2 + z3 * v3)
          = (q : ℂ)⁻¹ * (ZMod.stdAddChar (N := q) (x3 * z1 - z3 * x1) *
              ZMod.stdAddChar (N := q) (z1 * v1 + (x1 * z1 - x2) * v2 + z3 * v3)) := by ring
        _ = (q : ℂ)⁻¹ * (ZMod.stdAddChar (N := q) (-(x2 * v2)) *
              ZMod.stdAddChar (N := q) (z1 * (x3 + v1 + x1 * v2)) *
              ZMod.stdAddChar (N := q) (z3 * (v3 - x1))) := by rw [hphase]
        _ = (q : ℂ)⁻¹ * ZMod.stdAddChar (N := q) (-(x2 * v2)) *
              ZMod.stdAddChar (N := q) (z1 * (x3 + v1 + x1 * v2)) *
              ZMod.stdAddChar (N := q) (z3 * (v3 - x1)) := by ring
    · intro z2 _ hne
      refine Finset.sum_eq_zero fun z3 _ => ?_
      have hcond : ¬ (x2 + z2 = x1 * z1) := by
        intro h; apply hne; linear_combination h
      simp [A0, hcond]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner, sum_stdAddChar_zmod]
  by_cases h1 : x1 = v3
  · have hsub : v3 - x1 = 0 := sub_eq_zero.mpr h1.symm
    simp only [hsub, ↓reduceIte]
    have hfactor :
        ∑ z1 : ZMod q,
          (1 / (q : ℂ)) * ZMod.stdAddChar (N := q) (-(x2 * v2)) *
            ZMod.stdAddChar (N := q) (z1 * (x3 + v1 + x1 * v2)) * (q : ℂ) =
        ZMod.stdAddChar (N := q) (-(x2 * v2)) *
          ∑ z1 : ZMod q, ZMod.stdAddChar (N := q) (z1 * (x3 + v1 + x1 * v2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z1 _ => ?_
      field_simp [hq_ne]
    rw [hfactor, sum_stdAddChar_zmod]
    have h2iff : x3 + v1 + x1 * v2 = 0 ↔ x3 = -v1 - v2 * v3 := by
      rw [h1]; constructor <;> intro h <;> linear_combination h
    by_cases h2 : x3 = -v1 - v2 * v3
    · have h2' : x3 + v1 + x1 * v2 = 0 := h2iff.mpr h2
      rw [if_pos h2', if_pos ⟨h1, h2⟩]; ring
    · have h2' : x3 + v1 + x1 * v2 ≠ 0 := fun h => h2 (h2iff.mp h)
      rw [if_neg h2', if_neg (fun h => h2 h.2), mul_zero]
  · have hsub : v3 - x1 ≠ 0 := fun h => h1 (sub_eq_zero.mp h).symm
    simp [h1, hsub]

/-- Exact evaluation of `∑ z, A0 q y z * χ(-(z · u))`. -/
private lemma sum_A0_mul_char_neg (q : ℕ) [Fact q.Prime] (y u : Idx q) :
    ∑ z : Idx q, A0 q y z * ZMod.stdAddChar (N := q) (-(sympDot z u)) =
      if y.1 = -u.2.2 ∧ y.2.2 = u.1 - u.2.1 * u.2.2 then
        (q : ℂ) * ZMod.stdAddChar (N := q) (y.2.1 * u.2.1)
      else 0 := by
  have hneg : ∀ z : Idx q, -(sympDot z u) = sympDot z (-u.1, -u.2.1, -u.2.2) := by
    intro z; simp [sympDot]; ring
  simp_rw [hneg]
  rw [sum_A0_mul_char_pos q y (-u.1, -u.2.1, -u.2.2)]
  have hiff :
      (y.1 = -u.2.2 ∧ y.2.2 = -(-u.1) - (-u.2.1) * (-u.2.2)) ↔
      (y.1 = -u.2.2 ∧ y.2.2 = u.1 - u.2.1 * u.2.2) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩
  by_cases hA : y.1 = -u.2.2 ∧ y.2.2 = -(-u.1) - (-u.2.1) * (-u.2.2)
  · rw [if_pos hA, if_pos (hiff.mp hA)]; congr 2; ring
  · rw [if_neg hA, if_neg (fun h => hA (hiff.mpr h))]

/-- Exact entrywise formula for `(A q * F q) (x, y) (u, v)`. -/
lemma AF_apply (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    (A q * F q) a b =
      if a.1.1 = b.2.2.2 ∧ a.1.2.2 = -b.2.1 - b.2.2.1 * b.2.2.2 ∧
         a.2.1 = -b.1.2.2 ∧ a.2.2.2 = b.1.1 - b.1.2.1 * b.1.2.2 then
        ZMod.stdAddChar (N := q) (a.2.2.1 * b.1.2.1 - a.1.2.1 * b.2.2.1) / (q : ℂ)
      else 0 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfact :
      ∑ z1 : Idx q, ∑ z2 : Idx q, A q (x, y) (z1, z2) * F q (z1, z2) (u, v) =
      (1 / (q : ℂ) ^ 3) *
        (∑ z1 : Idx q, A0 q x z1 * ZMod.stdAddChar (N := q) (sympDot z1 v)) *
        (∑ z2 : Idx q, A0 q y z2 * ZMod.stdAddChar (N := q) (-(sympDot z2 u))) := by
    symm
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun z2 _ => ?_
    simp only [A, F]
    have hch :
        ZMod.stdAddChar (N := q) (sympDot z1 v - sympDot z2 u) =
        ZMod.stdAddChar (N := q) (sympDot z1 v) *
          ZMod.stdAddChar (N := q) (-(sympDot z2 u)) := by
      rw [← AddChar.map_add_eq_mul, sub_eq_add_neg]
    rw [hch]
    ring
  rw [hfact, sum_A0_mul_char_pos, sum_A0_mul_char_neg]
  by_cases h1 : x.1 = v.2.2 ∧ x.2.2 = -v.1 - v.2.1 * v.2.2
  · by_cases h2 : y.1 = -u.2.2 ∧ y.2.2 = u.1 - u.2.1 * u.2.2
    · have hcond :
          x.1 = v.2.2 ∧ x.2.2 = -v.1 - v.2.1 * v.2.2 ∧
          y.1 = -u.2.2 ∧ y.2.2 = u.1 - u.2.1 * u.2.2 := ⟨h1.1, h1.2, h2.1, h2.2⟩
      rw [if_pos h1, if_pos h2, if_pos hcond]
      have hch :
          ZMod.stdAddChar (N := q) (-(x.2.1 * v.2.1)) *
            ZMod.stdAddChar (N := q) (y.2.1 * u.2.1) =
          ZMod.stdAddChar (N := q) (y.2.1 * u.2.1 - x.2.1 * v.2.1) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc (1 / (q : ℂ) ^ 3) * ((q : ℂ) * ZMod.stdAddChar (N := q) (-(x.2.1 * v.2.1))) *
              ((q : ℂ) * ZMod.stdAddChar (N := q) (y.2.1 * u.2.1))
          = ((q : ℂ) ^ 2 / (q : ℂ) ^ 3) *
              (ZMod.stdAddChar (N := q) (-(x.2.1 * v.2.1)) *
                ZMod.stdAddChar (N := q) (y.2.1 * u.2.1)) := by ring
        _ = ZMod.stdAddChar (N := q) (y.2.1 * u.2.1 - x.2.1 * v.2.1) / (q : ℂ) := by
            rw [hch]; field_simp [hq_ne]
    · simp only [h1, h2, ↓reduceIte, mul_zero]
      rw [if_neg (by tauto)]
  · simp only [h1, ↓reduceIte, mul_zero, zero_mul]
    rw [if_neg (by tauto)]

/-- Row/column fiber coordinates for `A q * F q`. -/
def afRowClass {q : ℕ} (a : Idx2 q) : ZMod q × ZMod q × ZMod q × ZMod q :=
  (a.1.1, a.1.2.2, a.2.1, a.2.2.2)

def afColClass {q : ℕ} (b : Idx2 q) : ZMod q × ZMod q × ZMod q × ZMod q :=
  (b.2.2.2, -b.2.1 - b.2.2.1 * b.2.2.2, -b.1.2.2, b.1.1 - b.1.2.1 * b.1.2.2)

lemma norm_sq_AF_apply (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    ‖(A q * F q) a b‖ ^ 2 = if afRowClass a = afColClass b then 1 / (q : ℝ) ^ 2 else 0 := by
  rw [AF_apply]
  have hiff :
      (a.1.1 = b.2.2.2 ∧ a.1.2.2 = -b.2.1 - b.2.2.1 * b.2.2.2 ∧
       a.2.1 = -b.1.2.2 ∧ a.2.2.2 = b.1.1 - b.1.2.1 * b.1.2.2) ↔
      afRowClass a = afColClass b := by
    simp [afRowClass, afColClass, Prod.ext_iff, and_assoc]
  by_cases h : afRowClass a = afColClass b
  · rw [if_pos (hiff.mpr h), if_pos h, norm_div, norm_stdAddChar, Complex.norm_natCast]
    ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    simp

/-- Each column fiber of `afColClass` has cardinality `q ^ 2`. -/
lemma card_afColClass_fiber (q : ℕ) [Fact q.Prime] (k : ZMod q × ZMod q × ZMod q × ZMod q) :
    (Finset.univ.filter (fun b : Idx2 q => afColClass b = k)).card = q ^ 2 := by
  rcases k with ⟨k1, k2, k3, k4⟩
  let e : ZMod q × ZMod q → Idx2 q :=
    fun p => ((k4 - p.1 * k3, p.1, -k3), (-k2 - p.2 * k1, p.2, k1))
  have hinj : Function.Injective e := by
    intro p1 p2 hp
    have h1 : p1.1 = p2.1 := congrArg (fun b : Idx2 q => b.1.2.1) hp
    have h2 : p1.2 = p2.2 := congrArg (fun b : Idx2 q => b.2.2.1) hp
    exact Prod.ext h1 h2
  have himg :
      Finset.univ.image e = Finset.univ.filter (fun b : Idx2 q => afColClass b = (k1, k2, k3, k4)) := by
    ext ⟨⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, afColClass,
      Prod.mk.injEq, e]
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
      refine ⟨rfl, by ring, by ring, by ring⟩
    · rintro ⟨hv3, hv1, hu3, hu1⟩
      refine ⟨(u2, v2), ⟨⟨?_, rfl, ?_⟩, ⟨?_, rfl, hv3.symm⟩⟩⟩
      · rw [← hu1, ← hu3]; ring
      · rw [← hu3]; ring
      · rw [← hv1, ← hv3]; ring
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    ZMod.card, sq]

/-- Exact evaluation of `S_pos q x v = ∑ z, (∑ w, A0 x w χ(w·z)) * A0 z v`. -/
private noncomputable def S_pos (q : ℕ) [Fact q.Prime] (x v : Idx q) : ℂ :=
  ∑ z : Idx q, (∑ w : Idx q, A0 q x w * ZMod.stdAddChar (N := q) (sympDot w z)) * A0 q z v

private noncomputable def S_neg (q : ℕ) [Fact q.Prime] (y u : Idx q) : ℂ :=
  ∑ z : Idx q, (∑ w : Idx q, A0 q y w * ZMod.stdAddChar (N := q) (-(sympDot w z))) * A0 q z u

private lemma S_neg_eq_star_S_pos (q : ℕ) [Fact q.Prime] (y u : Idx q) :
    S_neg q y u = star (S_pos q u y) := by
  simp only [S_neg, S_pos, star_sum, star_mul', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : star (A0 q u z) = A0 q z u := by
    have := congrFun (congrFun (A0_conjTranspose q) z) u
    simpa [Matrix.conjTranspose_apply] using this
  have h2 : star (A0 q w y) = A0 q y w := by
    have := congrFun (congrFun (A0_conjTranspose q) y) w
    simpa [Matrix.conjTranspose_apply] using this
  have h3 : star (ZMod.stdAddChar (N := q) (sympDot z w)) =
      ZMod.stdAddChar (N := q) (-(sympDot w z)) := by
    rw [Complex.star_def, conj_stdAddChar]
    congr 2; simp [sympDot]; ring
  rw [h1, h2, h3]; ring

private lemma AFA_apply (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    (A q * F q * A q) a b = S_pos q a.1 b.2 * S_neg q a.2 b.1 / (q : ℂ) ^ 3 := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hAF : ∀ z1 z2 : Idx q,
      (A q * F q) (x, y) (z1, z2) =
      (1 / (q : ℂ) ^ 3) *
        (∑ w1 : Idx q, A0 q x w1 * ZMod.stdAddChar (N := q) (sympDot w1 z2)) *
        (∑ w2 : Idx q, A0 q y w2 * ZMod.stdAddChar (N := q) (-(sympDot w2 z1))) := by
    intro z1 z2
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    symm
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
    simp only [A, F]
    have hch :
        ZMod.stdAddChar (N := q) (sympDot w1 z2 - sympDot w2 z1) =
        ZMod.stdAddChar (N := q) (sympDot w1 z2) *
          ZMod.stdAddChar (N := q) (-(sympDot w2 z1)) := by
      rw [← AddChar.map_add_eq_mul, sub_eq_add_neg]
    rw [hch]; ring
  simp_rw [hAF, A]
  dsimp only [S_pos, S_neg]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun z2 _ => ?_
  conv_rhs => rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z1 _ => by ring

/-- Exact squared modulus of `S_pos q x v`. -/
private lemma norm_sq_S_pos (q : ℕ) [Fact q.Prime] (x v : Idx q) :
    ‖S_pos q x v‖ ^ 2 =
      if 1 + x.1 * v.1 ≠ 0 then 1
      else if x.2.2 = x.1 * v.2.1 ∧ v.2.2 = -(x.2.1 * v.1) then (q : ℝ) ^ 2 else 0 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases x with ⟨x1, x2, x3⟩
  rcases v with ⟨v1, v2, v3⟩
  rw [S_pos]
  simp_rw [sum_A0_mul_char_pos]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Collapse sum over z1 and z3 using the indicator `x1 = z3 ∧ x3 = -z1 - z2 * z3`
  have hcollapse :
      ∑ z1 : ZMod q, ∑ z2 : ZMod q, ∑ z3 : ZMod q,
        (if x1 = z3 ∧ x3 = -z1 - z2 * z3 then
          (q : ℂ) * ZMod.stdAddChar (N := q) (-(x2 * z2)) else 0) *
        A0 q (z1, z2, z3) (v1, v2, v3) =
      ∑ z2 : ZMod q,
        if z2 * (1 + x1 * v1) = -v2 - x3 * v1 then
          ZMod.stdAddChar (N := q) (x1 * v1 + v3 * x3) *
            ZMod.stdAddChar (N := q) (z2 * (v3 * x1 - x2))
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z2 _ => ?_
    rw [Finset.sum_eq_single (-x3 - z2 * x1)]
    · rw [Finset.sum_eq_single x1]
      · have hcond1 : x1 = x1 ∧ x3 = -(-x3 - z2 * x1) - z2 * x1 := ⟨rfl, by ring⟩
        rw [if_pos hcond1]
        simp only [A0]
        have hcond2 : (z2 + v2 = (-x3 - z2 * x1) * v1) ↔ (z2 * (1 + x1 * v1) = -v2 - x3 * v1) := by
          constructor <;> intro h <;> linear_combination h
        by_cases hc : z2 * (1 + x1 * v1) = -v2 - x3 * v1
        · rw [if_pos (hcond2.mpr hc), if_pos hc]
          have hch :
              ZMod.stdAddChar (N := q) (-(x2 * z2)) *
                ZMod.stdAddChar (N := q) (x1 * v1 - v3 * (-x3 - z2 * x1)) =
              ZMod.stdAddChar (N := q) (x1 * v1 + v3 * x3) *
                ZMod.stdAddChar (N := q) (z2 * (v3 * x1 - x2)) := by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
            congr 1; ring
          calc (q : ℂ) * ZMod.stdAddChar (N := q) (-(x2 * z2)) *
                (ZMod.stdAddChar (N := q) (x1 * v1 - v3 * (-x3 - z2 * x1)) / (q : ℂ))
              = ((q : ℂ) / (q : ℂ)) *
                (ZMod.stdAddChar (N := q) (-(x2 * z2)) *
                  ZMod.stdAddChar (N := q) (x1 * v1 - v3 * (-x3 - z2 * x1))) := by ring
            _ = ZMod.stdAddChar (N := q) (x1 * v1 + v3 * x3) *
                  ZMod.stdAddChar (N := q) (z2 * (v3 * x1 - x2)) := by
                rw [div_self hq_ne, one_mul, hch]
        · rw [if_neg (fun h => hc (hcond2.mp h)), if_neg hc, mul_zero]
      · intro z3 _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ x1) hmem
    · intro z1 _ hne
      refine Finset.sum_eq_zero fun z3 _ => ?_
      have hf : ¬ (x1 = z3 ∧ x3 = -z1 - z2 * z3) := by
        rintro ⟨rfl, h⟩; apply hne; linear_combination h
      simp [hf]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hcollapse]
  by_cases hdenom : 1 + x1 * v1 ≠ 0
  · rw [if_pos hdenom]
    let z0 : ZMod q := (-v2 - x3 * v1) * (1 + x1 * v1)⁻¹
    rw [Finset.sum_eq_single z0]
    · have hz0 : z0 * (1 + x1 * v1) = -v2 - x3 * v1 := by
        dsimp [z0]; rw [mul_assoc, inv_mul_cancel₀ hdenom, mul_one]
      rw [if_pos hz0, norm_mul, norm_stdAddChar, norm_stdAddChar]; norm_num
    · intro z2 _ hne
      have hne' : z2 * (1 + x1 * v1) ≠ -v2 - x3 * v1 := by
        intro h; apply hne
        dsimp [z0]
        calc z2 = z2 * (1 + x1 * v1) * (1 + x1 * v1)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hdenom, mul_one]
          _ = (-v2 - x3 * v1) * (1 + x1 * v1)⁻¹ := by rw [h]
      rw [if_neg hne']
    · intro hmem; exact absurd (Finset.mem_univ z0) hmem
  · rw [if_neg hdenom]
    push_neg at hdenom
    simp only [hdenom, mul_zero]
    have hx1v1 : x1 * v1 = -1 := by linear_combination hdenom
    have hcond_v2 : (0 = -v2 - x3 * v1) ↔ (x3 = x1 * v2) := by
      constructor
      · intro h
        have hv2 : v2 = -x3 * v1 := by linear_combination h
        calc x3 = x3 * (-(x1 * v1)) := by rw [hx1v1]; ring
          _ = x1 * (-x3 * v1) := by ring
          _ = x1 * v2 := by rw [hv2]
      · intro h
        calc (0 : ZMod q) = -(v2 * (1 + x1 * v1)) := by rw [hdenom]; ring
          _ = -v2 - (x1 * v2) * v1 := by ring
          _ = -v2 - x3 * v1 := by rw [← h]
    by_cases hcond : x3 = x1 * v2
    · have h0 : (-v2 - x3 * v1 : ZMod q) = 0 := (hcond_v2.mpr hcond).symm
      simp only [h0, ↓reduceIte, ← Finset.mul_sum, sum_stdAddChar_zmod]
      have hcond_v3 : (v3 * x1 - x2 = 0) ↔ (v3 = -(x2 * v1)) := by
        constructor
        · intro h
          have hv : v3 * x1 = x2 := sub_eq_zero.mp h
          calc v3 = -(v3 * (x1 * v1)) := by rw [hx1v1]; ring
            _ = -((v3 * x1) * v1) := by ring
            _ = -(x2 * v1) := by rw [hv]
        · intro h
          calc v3 * x1 - x2 = -(x2 * v1) * x1 - x2 := by rw [h]
            _ = -x2 * (x1 * v1) - x2 := by ring
            _ = 0 := by rw [hx1v1]; ring
      by_cases hv3 : v3 = -(x2 * v1)
      · rw [if_pos (hcond_v3.mpr hv3), if_pos ⟨hcond, hv3⟩, norm_mul, norm_stdAddChar,
          Complex.norm_natCast, one_mul]
      · rw [if_neg (fun h => hv3 (hcond_v3.mp h)), if_neg (fun h => hv3 h.2), mul_zero,
          norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    · have h0 : (0 : ZMod q) ≠ -v2 - x3 * v1 := fun h => hcond (hcond_v2.mp h)
      simp [h0, hcond]

/-- `M1 q x v = ‖S_pos q x v‖^2 / q^3`. -/
private noncomputable def M1 (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℝ :=
  Matrix.of fun x v => ‖S_pos q x v‖ ^ 2 / (q : ℝ) ^ 3

/-- `MAFA q a b = ‖(A q * F q * A q) a b‖^2`. -/
noncomputable def MAFA (q : ℕ) [Fact q.Prime] : Matrix (Idx2 q) (Idx2 q) ℝ :=
  Matrix.of fun a b => ‖(A q * F q * A q) a b‖ ^ 2

private lemma MAFA_eq_M1_mul_M1T (q : ℕ) [Fact q.Prime] (a b : Idx2 q) :
    MAFA q a b = M1 q a.1 b.2 * M1 q b.1 a.2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  simp only [MAFA, M1, Matrix.of_apply, AFA_apply, S_neg_eq_star_S_pos, norm_div, norm_mul,
    norm_pow, Complex.norm_natCast, norm_star]
  ring

private lemma M1_nonneg (q : ℕ) [Fact q.Prime] (x v : Idx q) : 0 ≤ M1 q x v := by
  simp only [M1, Matrix.of_apply]; positivity

private lemma M1_row_sum (q : ℕ) [Fact q.Prime] (x : Idx q) :
    ∑ v : Idx q, M1 q x v = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases x with ⟨x1, x2, x3⟩
  simp_rw [M1, Matrix.of_apply, norm_sq_S_pos]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  by_cases hx1 : x1 = 0
  · subst hx1
    simp only [zero_mul, add_zero, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; field_simp [hq_ne]
  · have hsum_v1 : ∀ v1 : ZMod q,
        ∑ v2 : ZMod q, ∑ v3 : ZMod q,
          (if 1 + x1 * v1 ≠ 0 then (1 : ℝ)
            else if x3 = x1 * v2 ∧ v3 = -(x2 * v1) then (q : ℝ) ^ 2 else 0) / (q : ℝ) ^ 3 =
        1 / (q : ℝ) := by
      intro v1
      by_cases hd : 1 + x1 * v1 ≠ 0
      · simp_rw [if_pos hd]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast; field_simp [hq_ne]
      · simp_rw [if_neg hd]
        rw [Finset.sum_eq_single (x1⁻¹ * x3)]
        · rw [Finset.sum_eq_single (-(x2 * v1))]
          · have hcond : x3 = x1 * (x1⁻¹ * x3) ∧ -(x2 * v1) = -(x2 * v1) :=
              ⟨by rw [← mul_assoc, mul_inv_cancel₀ hx1, one_mul], rfl⟩
            rw [if_pos hcond]; field_simp [hq_ne]
          · intro v3 _ hne; rw [if_neg (fun h => hne h.2), zero_div]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro v2 _ hne
          refine Finset.sum_eq_zero fun v3 _ => ?_
          have hf : ¬ (x3 = x1 * v2 ∧ v3 = -(x2 * v1)) := by
            rintro ⟨h, _⟩; apply hne
            calc v2 = x1⁻¹ * (x1 * v2) := by rw [← mul_assoc, inv_mul_cancel₀ hx1, one_mul]
              _ = x1⁻¹ * x3 := by rw [← h]
          rw [if_neg hf, zero_div]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsum_v1]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; field_simp [hq_ne]

private lemma M1_col_sum (q : ℕ) [Fact q.Prime] (v : Idx q) :
    ∑ x : Idx q, M1 q x v = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  rcases v with ⟨v1, v2, v3⟩
  simp_rw [M1, Matrix.of_apply, norm_sq_S_pos]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  by_cases hv1 : v1 = 0
  · subst hv1
    simp only [mul_zero, add_zero, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; field_simp [hq_ne]
  · have hsum_x1 : ∀ x1 : ZMod q,
        ∑ x2 : ZMod q, ∑ x3 : ZMod q,
          (if 1 + x1 * v1 ≠ 0 then (1 : ℝ)
            else if x3 = x1 * v2 ∧ v3 = -(x2 * v1) then (q : ℝ) ^ 2 else 0) / (q : ℝ) ^ 3 =
        1 / (q : ℝ) := by
      intro x1
      by_cases hd : 1 + x1 * v1 ≠ 0
      · simp_rw [if_pos hd]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast; field_simp [hq_ne]
      · simp_rw [if_neg hd]
        rw [Finset.sum_eq_single (-(v3 * v1⁻¹))]
        · rw [Finset.sum_eq_single (x1 * v2)]
          · have hcond : x1 * v2 = x1 * v2 ∧ v3 = -(-(v3 * v1⁻¹) * v1) :=
              ⟨rfl, by rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hv1, mul_one]⟩
            rw [if_pos hcond]; field_simp [hq_ne]
          · intro x3 _ hne; rw [if_neg (fun h => hne h.1), zero_div]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro x2 _ hne
          refine Finset.sum_eq_zero fun x3 _ => ?_
          have hf : ¬ (x3 = x1 * v2 ∧ v3 = -(x2 * v1)) := by
            rintro ⟨_, h⟩; apply hne
            calc x2 = (x2 * v1) * v1⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hv1, mul_one]
              _ = (-v3) * v1⁻¹ := by rw [show x2 * v1 = -v3 by linear_combination h]
              _ = -(v3 * v1⁻¹) := by ring
          rw [if_neg hf, zero_div]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsum_x1]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; field_simp [hq_ne]

/-- Centered `L^2` contraction of `M1`: `‖(M1 - E0) w‖_2^2 ≤ (1 / q^2) ‖w‖_2^2`. -/
private lemma quad_M1_centered_sq_le (q : ℕ) [Fact q.Prime] (w : Idx q → ℝ) :
    ∑ x : Idx q, (∑ v : Idx q, (M1 q x v - 1 / (Fintype.card (Idx q) : ℝ)) * w v) ^ 2 ≤
      (1 / (q : ℝ) ^ 2) * ∑ v : Idx q, w v ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hcard : (Fintype.card (Idx q) : ℝ) = (q : ℝ) ^ 3 := by
    rw [card_idx]; push_cast; rfl
  simp_rw [hcard]
  rw [Fintype.sum_prod_type]
  have hx1_term : ∀ x1 : ZMod q,
      ∑ x23 : ZMod q × ZMod q,
        (∑ v : Idx q, (M1 q (x1, x23) v - 1 / (q : ℝ) ^ 3) * w v) ^ 2 ≤
      if hx1 : x1 = 0 then 0
      else (1 / (q : ℝ) ^ 2) * ∑ v23 : ZMod q × ZMod q, w (-x1⁻¹, v23) ^ 2 := by
    intro x1
    by_cases hx1 : x1 = 0
    · subst hx1
      rw [dif_pos rfl]
      have hz : ∀ (x23 : ZMod q × ZMod q) (v : Idx q),
          M1 q (0, x23) v - 1 / (q : ℝ) ^ 3 = 0 := by
        intro x23 v
        rw [M1, Matrix.of_apply, norm_sq_S_pos, if_pos (by simp : (1 : ZMod q) + 0 * v.1 ≠ 0)]
        ring
      simp_rw [hz, zero_mul, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, le_rfl]
    · rw [dif_neg hx1]
      let v1 : ZMod q := -x1⁻¹
      have hv1_ne : v1 ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx1)
      have hv1_eq : ∀ u1 : ZMod q, 1 + x1 * u1 = 0 ↔ u1 = v1 := by
        intro u1; constructor
        · intro h
          calc u1 = x1⁻¹ * (x1 * u1) := by rw [← mul_assoc, inv_mul_cancel₀ hx1, one_mul]
            _ = x1⁻¹ * (-1) := by rw [show x1 * u1 = -1 by linear_combination h]
            _ = v1 := by dsimp [v1]; ring
        · rintro rfl; dsimp [v1]; rw [mul_neg, mul_inv_cancel₀ hx1]; ring
      let g : ZMod q × ZMod q → ℝ := fun p => w (v1, x1⁻¹ * p.2, -(p.1 * v1))
      have hinner : ∀ p : ZMod q × ZMod q,
          ∑ v : Idx q, (M1 q (x1, p) v - 1 / (q : ℝ) ^ 3) * w v =
          (1 / (q : ℝ)) * (g p - (1 / (q : ℝ) ^ 2) * ∑ p' : ZMod q × ZMod q, g p') := by
        intro p
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v1]
        · have hsub : ∀ v23 : ZMod q × ZMod q,
              (M1 q (x1, p) (v1, v23) - 1 / (q : ℝ) ^ 3) * w (v1, v23) =
              M1 q (x1, p) (v1, v23) * w (v1, v23) - (1 / (q : ℝ) ^ 3) * w (v1, v23) := fun _ => by ring
          simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hfirst :
              ∑ v23 : ZMod q × ZMod q, M1 q (x1, p) (v1, v23) * w (v1, v23) =
              (1 / (q : ℝ)) * g p := by
            rw [Finset.sum_eq_single (x1⁻¹ * p.2, -(p.1 * v1))]
            · have hd : ¬ (1 + x1 * v1 ≠ 0) := not_not.mpr ((hv1_eq v1).mpr rfl)
              have hc : p.2 = x1 * (x1⁻¹ * p.2) ∧ -(p.1 * v1) = -(p.1 * v1) :=
                ⟨by rw [← mul_assoc, mul_inv_cancel₀ hx1, one_mul], rfl⟩
              rw [M1, Matrix.of_apply, norm_sq_S_pos, if_neg hd, if_pos hc]
              dsimp only [g]; field_simp [hq_ne]
            · intro v23 _ hne
              have hd : ¬ (1 + x1 * v1 ≠ 0) := not_not.mpr ((hv1_eq v1).mpr rfl)
              have hf : ¬ (p.2 = x1 * v23.1 ∧ v23.2 = -(p.1 * v1)) := by
                rintro ⟨h1, h2⟩; apply hne
                have h1' : v23.1 = x1⁻¹ * p.2 := by
                  calc v23.1 = x1⁻¹ * (x1 * v23.1) := by rw [← mul_assoc, inv_mul_cancel₀ hx1, one_mul]
                    _ = x1⁻¹ * p.2 := by rw [← h1]
                exact Prod.ext h1' h2
              rw [M1, Matrix.of_apply, norm_sq_S_pos, if_neg hd, if_neg hf, zero_div, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          let e : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
            { toFun := fun p' => (x1⁻¹ * p'.2, -(p'.1 * v1))
              invFun := fun v23 => (-(v23.2 * v1⁻¹), x1 * v23.1)
              left_inv := fun ⟨a, b⟩ => Prod.ext
                (by dsimp only; rw [neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hv1_ne, mul_one])
                (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hx1, one_mul])
              right_inv := fun ⟨a, b⟩ => Prod.ext
                (by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hx1, one_mul])
                (by dsimp only; rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hv1_ne, mul_one]) }
          have hsecond : ∑ v23 : ZMod q × ZMod q, w (v1, v23) = ∑ p' : ZMod q × ZMod q, g p' := by
            symm
            exact Fintype.sum_equiv e g (fun v23 => w (v1, v23)) (fun _ => rfl)
          rw [hfirst, hsecond]
          field_simp [hq_ne]
        · intro u1 _ hne
          refine Finset.sum_eq_zero fun v23 _ => ?_
          have hd : 1 + x1 * u1 ≠ 0 := fun h => hne ((hv1_eq u1).mp h)
          simp [M1, norm_sq_S_pos, hd]
        · intro hmem; exact absurd (Finset.mem_univ v1) hmem
      simp_rw [hinner, mul_pow, ← Finset.mul_sum]
      have hvar :
          ∑ p : ZMod q × ZMod q,
            (g p - (1 / (q : ℝ) ^ 2) * ∑ p' : ZMod q × ZMod q, g p') ^ 2 ≤
          ∑ p : ZMod q × ZMod q, g p ^ 2 := by
        set S := ∑ p' : ZMod q × ZMod q, g p'
        have hexp :
            ∑ p : ZMod q × ZMod q, (g p - (1 / (q : ℝ) ^ 2) * S) ^ 2 =
            ∑ p : ZMod q × ZMod q, g p ^ 2 - (1 / (q : ℝ) ^ 2) * S ^ 2 := by
          have hcard2 : (Fintype.card (ZMod q × ZMod q) : ℝ) = (q : ℝ) ^ 2 := by
            rw [Fintype.card_prod, ZMod.card]; push_cast; ring
          have h1 : ∀ p : ZMod q × ZMod q,
              (g p - (1 / (q : ℝ) ^ 2) * S) ^ 2 =
              g p ^ 2 - 2 * ((1 / (q : ℝ) ^ 2) * S) * g p + ((1 / (q : ℝ) ^ 2) * S) ^ 2 := fun _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard2]
          field_simp [hq_ne]; ring
        rw [hexp]
        have hnn : 0 ≤ (1 / (q : ℝ) ^ 2) * S ^ 2 := by positivity
        linarith
      let e : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
        { toFun := fun p' => (x1⁻¹ * p'.2, -(p'.1 * v1))
          invFun := fun v23 => (-(v23.2 * v1⁻¹), x1 * v23.1)
          left_inv := fun ⟨a, b⟩ => Prod.ext
            (by dsimp only; rw [neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hv1_ne, mul_one])
            (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hx1, one_mul])
          right_inv := fun ⟨a, b⟩ => Prod.ext
            (by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hx1, one_mul])
            (by dsimp only; rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hv1_ne, mul_one]) }
      have hg_sq : ∑ p : ZMod q × ZMod q, g p ^ 2 = ∑ v23 : ZMod q × ZMod q, w (v1, v23) ^ 2 :=
        Fintype.sum_equiv e (fun p => g p ^ 2) (fun v23 => w (v1, v23) ^ 2) (fun _ => rfl)
      rw [one_div, inv_pow, ← one_div]
      calc (1 / (q : ℝ) ^ 2) *
              ∑ p : ZMod q × ZMod q,
                (g p - (1 / (q : ℝ) ^ 2) * ∑ p' : ZMod q × ZMod q, g p') ^ 2
          ≤ (1 / (q : ℝ) ^ 2) * ∑ p : ZMod q × ZMod q, g p ^ 2 :=
            mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = (1 / (q : ℝ) ^ 2) * ∑ v23 : ZMod q × ZMod q, w (v1, v23) ^ 2 := by rw [hg_sq]
  calc ∑ x1 : ZMod q, ∑ x23 : ZMod q × ZMod q,
          (∑ v : Idx q, (M1 q (x1, x23) v - 1 / (q : ℝ) ^ 3) * w v) ^ 2
      ≤ ∑ x1 : ZMod q,
          if hx1 : x1 = 0 then 0
          else (1 / (q : ℝ) ^ 2) * ∑ v23 : ZMod q × ZMod q, w (-x1⁻¹, v23) ^ 2 :=
        Finset.sum_le_sum fun x1 _ => hx1_term x1
    _ ≤ ∑ x1 : ZMod q,
          (1 / (q : ℝ) ^ 2) * ∑ v23 : ZMod q × ZMod q, w (if x1 = 0 then 0 else -x1⁻¹, v23) ^ 2 := by
        refine Finset.sum_le_sum fun x1 _ => ?_
        split_ifs with hx1
        · positivity
        · exact le_rfl
    _ = (1 / (q : ℝ) ^ 2) *
          ∑ x1 : ZMod q, ∑ v23 : ZMod q × ZMod q, w (if x1 = 0 then 0 else -x1⁻¹, v23) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (1 / (q : ℝ) ^ 2) * ∑ v : Idx q, w v ^ 2 := by
        congr 1
        rw [Fintype.sum_prod_type]
        let e1 : ZMod q ≃ ZMod q :=
          { toFun := fun x1 => if x1 = 0 then 0 else -x1⁻¹
            invFun := fun v1 => if v1 = 0 then 0 else -v1⁻¹
            left_inv := fun x1 => by
              by_cases h : x1 = 0
              · simp [h]
              · have h' : -x1⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h)
                simp [h, h']
            right_inv := fun v1 => by
              by_cases h : v1 = 0
              · simp [h]
              · have h' : -v1⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h)
                simp [h, h'] }
        exact Fintype.sum_equiv e1
          (fun x1 => ∑ v23 : ZMod q × ZMod q, w (e1 x1, v23) ^ 2)
          (fun v1 => ∑ v23 : ZMod q × ZMod q, w (v1, v23) ^ 2) (fun _ => rfl)

/-- Centered `L^2` contraction of `(M1 q)ᵀ`: `‖(M1ᵀ - E0) w‖_2^2 ≤ (1 / q^2) ‖w‖_2^2`. -/
private lemma quad_M1T_centered_sq_le (q : ℕ) [Fact q.Prime] (w : Idx q → ℝ) :
    ∑ v : Idx q, (∑ x : Idx q, (M1 q x v - 1 / (Fintype.card (Idx q) : ℝ)) * w x) ^ 2 ≤
      (1 / (q : ℝ) ^ 2) * ∑ x : Idx q, w x ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hcard : (Fintype.card (Idx q) : ℝ) = (q : ℝ) ^ 3 := by
    rw [card_idx]; push_cast; rfl
  simp_rw [hcard]
  rw [Fintype.sum_prod_type]
  have hv1_term : ∀ v1 : ZMod q,
      ∑ v23 : ZMod q × ZMod q,
        (∑ x : Idx q, (M1 q x (v1, v23) - 1 / (q : ℝ) ^ 3) * w x) ^ 2 ≤
      if hv1 : v1 = 0 then 0
      else (1 / (q : ℝ) ^ 2) * ∑ x23 : ZMod q × ZMod q, w (-v1⁻¹, x23) ^ 2 := by
    intro v1
    by_cases hv1 : v1 = 0
    · subst hv1
      rw [dif_pos rfl]
      have hz : ∀ (v23 : ZMod q × ZMod q) (x : Idx q),
          M1 q x (0, v23) - 1 / (q : ℝ) ^ 3 = 0 := by
        intro v23 x
        rw [M1, Matrix.of_apply, norm_sq_S_pos, if_pos (by simp : (1 : ZMod q) + x.1 * 0 ≠ 0)]
        ring
      simp_rw [hz, zero_mul, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, le_rfl]
    · rw [dif_neg hv1]
      let x1 : ZMod q := -v1⁻¹
      have hx1_ne : x1 ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hv1)
      have hx1_eq : ∀ u1 : ZMod q, 1 + u1 * v1 = 0 ↔ u1 = x1 := by
        intro u1; constructor
        · intro h
          calc u1 = (u1 * v1) * v1⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hv1, mul_one]
            _ = (-1) * v1⁻¹ := by rw [show u1 * v1 = -1 by linear_combination h]
            _ = x1 := by dsimp [x1]; ring
        · rintro rfl; dsimp [x1]; rw [neg_mul, inv_mul_cancel₀ hv1]; ring
      let g : ZMod q × ZMod q → ℝ := fun p => w (x1, -(p.2 * v1⁻¹), x1 * p.1)
      have hinner : ∀ p : ZMod q × ZMod q,
          ∑ x : Idx q, (M1 q x (v1, p) - 1 / (q : ℝ) ^ 3) * w x =
          (1 / (q : ℝ)) * (g p - (1 / (q : ℝ) ^ 2) * ∑ p' : ZMod q × ZMod q, g p') := by
        intro p
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x1]
        · have hsub : ∀ x23 : ZMod q × ZMod q,
              (M1 q (x1, x23) (v1, p) - 1 / (q : ℝ) ^ 3) * w (x1, x23) =
              M1 q (x1, x23) (v1, p) * w (x1, x23) - (1 / (q : ℝ) ^ 3) * w (x1, x23) := fun _ => by ring
          simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hfirst :
              ∑ x23 : ZMod q × ZMod q, M1 q (x1, x23) (v1, p) * w (x1, x23) =
              (1 / (q : ℝ)) * g p := by
            rw [Finset.sum_eq_single (-(p.2 * v1⁻¹), x1 * p.1)]
            · have hd : ¬ (1 + x1 * v1 ≠ 0) := not_not.mpr ((hx1_eq x1).mpr rfl)
              have hc : x1 * p.1 = x1 * p.1 ∧ p.2 = -(-(p.2 * v1⁻¹) * v1) :=
                ⟨rfl, by rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hv1, mul_one]⟩
              rw [M1, Matrix.of_apply, norm_sq_S_pos, if_neg hd, if_pos hc]
              dsimp only [g]; field_simp [hq_ne]
            · intro x23 _ hne
              have hd : ¬ (1 + x1 * v1 ≠ 0) := not_not.mpr ((hx1_eq x1).mpr rfl)
              have hf : ¬ (x23.2 = x1 * p.1 ∧ p.2 = -(x23.1 * v1)) := by
                rintro ⟨h1, h2⟩; apply hne
                have h2' : x23.1 = -(p.2 * v1⁻¹) := by
                  calc x23.1 = (x23.1 * v1) * v1⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hv1, mul_one]
                    _ = (-p.2) * v1⁻¹ := by rw [show x23.1 * v1 = -p.2 by linear_combination h2]
                    _ = -(p.2 * v1⁻¹) := by ring
                exact Prod.ext h2' h1
              rw [M1, Matrix.of_apply, norm_sq_S_pos, if_neg hd, if_neg hf, zero_div, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          let e : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
            { toFun := fun p' => (-(p'.2 * v1⁻¹), x1 * p'.1)
              invFun := fun x23 => (x1⁻¹ * x23.2, -(x23.1 * v1))
              left_inv := fun ⟨a, b⟩ => Prod.ext
                (by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hx1_ne, one_mul])
                (by dsimp only; rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hv1, mul_one])
              right_inv := fun ⟨a, b⟩ => Prod.ext
                (by dsimp only; rw [neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hv1, mul_one])
                (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hx1_ne, one_mul]) }
          have hsecond : ∑ x23 : ZMod q × ZMod q, w (x1, x23) = ∑ p' : ZMod q × ZMod q, g p' := by
            symm
            exact Fintype.sum_equiv e g (fun x23 => w (x1, x23)) (fun _ => rfl)
          rw [hfirst, hsecond]
          field_simp [hq_ne]
        · intro u1 _ hne
          refine Finset.sum_eq_zero fun x23 _ => ?_
          have hd : 1 + u1 * v1 ≠ 0 := fun h => hne ((hx1_eq u1).mp h)
          simp [M1, norm_sq_S_pos, hd]
        · intro hmem; exact absurd (Finset.mem_univ x1) hmem
      simp_rw [hinner, mul_pow, ← Finset.mul_sum]
      have hvar :
          ∑ p : ZMod q × ZMod q,
            (g p - (1 / (q : ℝ) ^ 2) * ∑ p' : ZMod q × ZMod q, g p') ^ 2 ≤
          ∑ p : ZMod q × ZMod q, g p ^ 2 := by
        set S := ∑ p' : ZMod q × ZMod q, g p'
        have hexp :
            ∑ p : ZMod q × ZMod q, (g p - (1 / (q : ℝ) ^ 2) * S) ^ 2 =
            ∑ p : ZMod q × ZMod q, g p ^ 2 - (1 / (q : ℝ) ^ 2) * S ^ 2 := by
          have hcard2 : (Fintype.card (ZMod q × ZMod q) : ℝ) = (q : ℝ) ^ 2 := by
            rw [Fintype.card_prod, ZMod.card]; push_cast; ring
          have h1 : ∀ p : ZMod q × ZMod q,
              (g p - (1 / (q : ℝ) ^ 2) * S) ^ 2 =
              g p ^ 2 - 2 * ((1 / (q : ℝ) ^ 2) * S) * g p + ((1 / (q : ℝ) ^ 2) * S) ^ 2 := fun _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard2]
          field_simp [hq_ne]; ring
        rw [hexp]
        have hnn : 0 ≤ (1 / (q : ℝ) ^ 2) * S ^ 2 := by positivity
        linarith
      let e : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
        { toFun := fun p' => (-(p'.2 * v1⁻¹), x1 * p'.1)
          invFun := fun x23 => (x1⁻¹ * x23.2, -(x23.1 * v1))
          left_inv := fun ⟨a, b⟩ => Prod.ext
            (by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hx1_ne, one_mul])
            (by dsimp only; rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hv1, mul_one])
          right_inv := fun ⟨a, b⟩ => Prod.ext
            (by dsimp only; rw [neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hv1, mul_one])
            (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hx1_ne, one_mul]) }
      have hg_sq : ∑ p : ZMod q × ZMod q, g p ^ 2 = ∑ x23 : ZMod q × ZMod q, w (x1, x23) ^ 2 :=
        Fintype.sum_equiv e (fun p => g p ^ 2) (fun x23 => w (x1, x23) ^ 2) (fun _ => rfl)
      rw [one_div, inv_pow, ← one_div]
      calc (1 / (q : ℝ) ^ 2) *
              ∑ p : ZMod q × ZMod q,
                (g p - (1 / (q : ℝ) ^ 2) * ∑ p' : ZMod q × ZMod q, g p') ^ 2
          ≤ (1 / (q : ℝ) ^ 2) * ∑ p : ZMod q × ZMod q, g p ^ 2 :=
            mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = (1 / (q : ℝ) ^ 2) * ∑ x23 : ZMod q × ZMod q, w (x1, x23) ^ 2 := by rw [hg_sq]
  calc ∑ v1 : ZMod q, ∑ v23 : ZMod q × ZMod q,
          (∑ x : Idx q, (M1 q x (v1, v23) - 1 / (q : ℝ) ^ 3) * w x) ^ 2
      ≤ ∑ v1 : ZMod q,
          if hv1 : v1 = 0 then 0
          else (1 / (q : ℝ) ^ 2) * ∑ x23 : ZMod q × ZMod q, w (-v1⁻¹, x23) ^ 2 :=
        Finset.sum_le_sum fun v1 _ => hv1_term v1
    _ ≤ ∑ v1 : ZMod q,
          (1 / (q : ℝ) ^ 2) * ∑ x23 : ZMod q × ZMod q, w (if v1 = 0 then 0 else -v1⁻¹, x23) ^ 2 := by
        refine Finset.sum_le_sum fun v1 _ => ?_
        split_ifs with hv1
        · positivity
        · exact le_rfl
    _ = (1 / (q : ℝ) ^ 2) *
          ∑ v1 : ZMod q, ∑ x23 : ZMod q × ZMod q, w (if v1 = 0 then 0 else -v1⁻¹, x23) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (1 / (q : ℝ) ^ 2) * ∑ x : Idx q, w x ^ 2 := by
        congr 1
        rw [Fintype.sum_prod_type]
        let e1 : ZMod q ≃ ZMod q :=
          { toFun := fun v1 => if v1 = 0 then 0 else -v1⁻¹
            invFun := fun x1 => if x1 = 0 then 0 else -x1⁻¹
            left_inv := fun v1 => by
              by_cases h : v1 = 0
              · simp [h]
              · have h' : -v1⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h)
                simp [h, h']
            right_inv := fun x1 => by
              by_cases h : x1 = 0
              · simp [h]
              · have h' : -x1⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h)
                simp [h, h'] }
        exact Fintype.sum_equiv e1
          (fun v1 => ∑ x23 : ZMod q × ZMod q, w (e1 v1, x23) ^ 2)
          (fun x1 => ∑ x23 : ZMod q × ZMod q, w (x1, x23) ^ 2) (fun _ => rfl)

/-- Non-symmetric tensor product centered mixing for doubly stochastic kernels. -/
private lemma centered_mixing_tensor_nonsym {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β]
    (M₁ : Matrix α α ℝ) (M₂ : Matrix β β ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h1_nn : ∀ a a', 0 ≤ M₁ a a') (h2_nn : ∀ b b', 0 ≤ M₂ b b')
    (h1_row : ∀ a, ∑ a', M₁ a a' = 1) (h1_col : ∀ a', ∑ a, M₁ a a' = 1)
    (h2_row : ∀ b, ∑ b', M₂ b b' = 1) (h2_col : ∀ b', ∑ b, M₂ b b' = 1)
    (h1_mix : ∀ w : α → ℝ,
      ∑ a : α, (∑ a' : α, (M₁ a a' - 1 / (Fintype.card α : ℝ)) * w a') ^ 2 ≤
        c * ∑ a' : α, w a' ^ 2)
    (h2_mix : ∀ w : β → ℝ,
      ∑ b : β, (∑ b' : β, (M₂ b b' - 1 / (Fintype.card β : ℝ)) * w b') ^ 2 ≤
        c * ∑ b' : β, w b' ^ 2)
    (v : α × β → ℝ) :
    ∑ p : α × β,
      (∑ p' : α × β,
        (M₁ p.1 p'.1 * M₂ p.2 p'.2 - 1 / (Fintype.card (α × β) : ℝ)) * v p') ^ 2 ≤
      c * ∑ p' : α × β, v p' ^ 2 := by
  have hA_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let vbar : β → ℝ := fun b' => (1 / (Fintype.card α : ℝ)) * ∑ a' : α, v (a', b')
  let vperp : α × β → ℝ := fun p' => v p' - vbar p'.2
  have hvperp_sum : ∀ b' : β, ∑ a' : α, vperp (a', b') = 0 := by
    intro b'
    simp only [vperp, vbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hA_pos.ne']
    ring
  have hv_orth : ∑ p' : α × β, v p' ^ 2 =
      (Fintype.card α : ℝ) * ∑ b' : β, vbar b' ^ 2 + ∑ p' : α × β, vperp p' ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have h1 : ∀ a' : α, v (a', b') ^ 2 =
        vbar b' ^ 2 + 2 * vbar b' * vperp (a', b') + vperp (a', b') ^ 2 := fun a' => by
      dsimp [vperp]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hvperp_sum b', mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let g1 : β → ℝ := fun b => ∑ b' : β, (M₂ b b' - 1 / (Fintype.card β : ℝ)) * vbar b'
  let g2 : α × β → ℝ := fun p => ∑ a' : α, (M₁ p.1 a' - 1 / (Fintype.card α : ℝ)) *
      (∑ b' : β, M₂ p.2 b' * vperp (a', b'))
  have hg2_sum : ∀ b : β, ∑ a : α, g2 (a, b) = 0 := by
    intro b
    dsimp [g2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [← Finset.sum_mul]
    have hcol0 : ∑ a : α, (M₁ a a' - 1 / (Fintype.card α : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, h1_col a', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hA_pos.ne']; ring
    rw [hcol0, zero_mul]
  have hsplit : ∀ p : α × β,
      ∑ p' : α × β, (M₁ p.1 p'.1 * M₂ p.2 p'.2 - 1 / (Fintype.card (α × β) : ℝ)) * v p' =
      g1 p.2 + g2 p := by
    intro ⟨a, b⟩
    rw [Fintype.sum_prod_type]
    have hcard : (1 : ℝ) / (Fintype.card (α × β) : ℝ) =
        (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card β : ℝ)) := by
      rw [Fintype.card_prod, Nat.cast_mul]; ring
    have hterm : ∀ a' b',
        (M₁ a a' * M₂ b b' - 1 / (Fintype.card (α × β) : ℝ)) * v (a', b') =
        (1 / (Fintype.card α : ℝ)) * (M₂ b b' - 1 / (Fintype.card β : ℝ)) * v (a', b') +
        (M₁ a a' - 1 / (Fintype.card α : ℝ)) * M₂ b b' * v (a', b') := by
      intro a' b'; rw [hcard]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      dsimp [g1, vbar]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← Finset.mul_sum]; ring
    · dsimp [g2]
      have hrow0 : ∑ a' : α, (M₁ a a' - 1 / (Fintype.card α : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, h1_row a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hA_pos.ne']; ring
      have hdiff :
          ∑ a' : α, ∑ b' : β, (M₁ a a' - 1 / (Fintype.card α : ℝ)) * M₂ b b' * v (a', b') -
          ∑ a' : α, (M₁ a a' - 1 / (Fintype.card α : ℝ)) *
            ∑ b' : β, M₂ b b' * vperp (a', b') = 0 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hterm2 : ∀ a' b',
            (M₁ a a' - 1 / (Fintype.card α : ℝ)) * M₂ b b' * v (a', b') -
            (M₁ a a' - 1 / (Fintype.card α : ℝ)) * (M₂ b b' * vperp (a', b')) =
            (M₁ a a' - 1 / (Fintype.card α : ℝ)) * (M₂ b b' * vbar b') := by
          intro a' b'; dsimp [vperp]; ring
        simp_rw [hterm2, ← Finset.mul_sum, ← Finset.sum_mul, hrow0, zero_mul]
      linarith
  have hL2_orth :
      ∑ p : α × β, (g1 p.2 + g2 p) ^ 2 =
      (Fintype.card α : ℝ) * ∑ b : β, g1 b ^ 2 + ∑ p : α × β, g2 p ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : ∀ a : α, (g1 b + g2 (a, b)) ^ 2 =
        g1 b ^ 2 + 2 * g1 b * g2 (a, b) + g2 (a, b) ^ 2 := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hg2_sum b, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hg1_le : ∑ b : β, g1 b ^ 2 ≤ c * ∑ b' : β, vbar b' ^ 2 := h2_mix vbar
  have hM2_contr : ∀ w : β → ℝ,
      ∑ b : β, (∑ b' : β, M₂ b b' * w b') ^ 2 ≤ ∑ b' : β, w b' ^ 2 := by
    intro w
    have hstep : ∀ b : β, (∑ b' : β, M₂ b b' * w b') ^ 2 ≤ ∑ b' : β, M₂ b b' * w b' ^ 2 := by
      intro b
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset β)
        (fun b' => Real.sqrt (M₂ b b')) (fun b' => Real.sqrt (M₂ b b') * w b')
      have h1 : ∀ b' : β, Real.sqrt (M₂ b b') * (Real.sqrt (M₂ b b') * w b') = M₂ b b' * w b' := by
        intro b'; rw [← mul_assoc, Real.mul_self_sqrt (h2_nn b b')]
      have h2 : ∀ b' : β, Real.sqrt (M₂ b b') ^ 2 = M₂ b b' := fun b' => Real.sq_sqrt (h2_nn b b')
      have h3 : ∀ b' : β, (Real.sqrt (M₂ b b') * w b') ^ 2 = M₂ b b' * w b' ^ 2 := by
        intro b'; rw [mul_pow, Real.sq_sqrt (h2_nn b b')]
      simp_rw [h1, h2, h3, h2_row b, one_mul] at hcs
      exact hcs
    calc ∑ b : β, (∑ b' : β, M₂ b b' * w b') ^ 2
        ≤ ∑ b : β, ∑ b' : β, M₂ b b' * w b' ^ 2 := Finset.sum_le_sum fun b _ => hstep b
      _ = ∑ b' : β, (∑ b : β, M₂ b b') * w b' ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => by rw [Finset.sum_mul]
      _ = ∑ b' : β, w b' ^ 2 := by simp_rw [h2_col, one_mul]
  have hg2_le : ∑ p : α × β, g2 p ^ 2 ≤ c * ∑ p' : α × β, vperp p' ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ b : β, ∑ a : α, g2 (a, b) ^ 2
        ≤ ∑ b : β, c * ∑ a' : α, (∑ b' : β, M₂ b b' * vperp (a', b')) ^ 2 :=
          Finset.sum_le_sum fun b _ => h1_mix (fun a' => ∑ b' : β, M₂ b b' * vperp (a', b'))
      _ = c * ∑ a' : α, ∑ b : β, (∑ b' : β, M₂ b b' * vperp (a', b')) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ c * ∑ a' : α, ∑ b' : β, vperp (a', b') ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a' _ => hM2_contr (fun b' => vperp (a', b'))) hc
      _ = c * ∑ p' : α × β, vperp p' ^ 2 := by rw [Fintype.sum_prod_type]
  simp_rw [hsplit]
  rw [hL2_orth, hv_orth]
  have hterm1 : (Fintype.card α : ℝ) * ∑ b : β, g1 b ^ 2 ≤
      c * ((Fintype.card α : ℝ) * ∑ b' : β, vbar b' ^ 2) := by
    have := mul_le_mul_of_nonneg_left hg1_le hA_pos.le
    linarith
  linarith

/-- Centered `L^2` contraction of `MAFA q`: `‖(MAFA - E2) w‖_2^2 ≤ (1 / q^2) ‖w‖_2^2`. -/
lemma quad_MAFA_centered_sq_le (q : ℕ) [Fact q.Prime] (w : Idx2 q → ℝ) :
    ∑ a : Idx2 q, (∑ b : Idx2 q, (MAFA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * w b) ^ 2 ≤
      (1 / (q : ℝ) ^ 2) * ∑ b : Idx2 q, w b ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  let wswap : Idx2 q → ℝ := fun b => w (b.2, b.1)
  have hswap_sum : ∀ a : Idx2 q,
      ∑ b : Idx2 q, (MAFA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * w b =
      ∑ b : Idx2 q,
        (M1 q a.1 b.1 * (M1 q)ᵀ a.2 b.2 - 1 / (Fintype.card (Idx2 q) : ℝ)) * wswap b := by
    intro a
    refine Fintype.sum_equiv (Equiv.prodComm (Idx q) (Idx q)) _ _ fun ⟨u, v⟩ => ?_
    simp [MAFA_eq_M1_mul_M1T, wswap, Matrix.transpose_apply]
  have hswap_sq : ∑ b : Idx2 q, wswap b ^ 2 = ∑ b : Idx2 q, w b ^ 2 :=
    Fintype.sum_equiv (Equiv.prodComm (Idx q) (Idx q)) _ _ fun _ => rfl
  simp_rw [hswap_sum]
  rw [← hswap_sq]
  exact centered_mixing_tensor_nonsym (M1 q) (M1 q)ᵀ (by positivity)
    (M1_nonneg q) (fun a b => M1_nonneg q b a)
    (M1_row_sum q) (M1_col_sum q)
    (M1_col_sum q) (M1_row_sum q)
    (quad_M1_centered_sq_le q) (quad_M1T_centered_sq_le q) wswap

private lemma sum_MAFA_row (q : ℕ) [Fact q.Prime] (a : Idx2 q) : ∑ b : Idx2 q, MAFA q a b = 1 := by
  have h : ∑ b : Idx2 q, MAFA q a b = ∑ b1 : Idx q, ∑ b2 : Idx q, M1 q a.1 b2 * M1 q b1 a.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => MAFA_eq_M1_mul_M1T q a (b1, b2)
  rw [h]
  simp_rw [← Finset.sum_mul, M1_row_sum, one_mul, M1_col_sum]

private lemma sum_MAFA_col (q : ℕ) [Fact q.Prime] (b : Idx2 q) : ∑ a : Idx2 q, MAFA q a b = 1 := by
  have h : ∑ a : Idx2 q, MAFA q a b = ∑ a1 : Idx q, ∑ a2 : Idx q, M1 q a1 b.2 * M1 q b.1 a2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => MAFA_eq_M1_mul_M1T q (a1, a2) b
  rw [h]
  simp_rw [← Finset.mul_sum, M1_row_sum, mul_one, M1_col_sum]

/-! ### Section 8: Explicit Mixed-Rank Repair `(D_mix q, G_mix q)` on `U 2 q` -/

/-- Block-diagonal transition unitary `K_mix q = diag(W_block 2 q 0 * W_block 2 q 1, 1)` on `MultiscaleIdx 2 q`. -/
noncomputable def K_mix (q : ℕ) [Fact q.Prime] :
    Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ :=
  fun i j =>
    if i.1 = j.1 then
      if i.1 = 0 then (W_block 2 q 0 * W_block 2 q 1) i.2 j.2
      else if i.2 = j.2 then 1 else 0
    else 0

/-- Hermitian unitary `Z_mix q = U 2 q * (K_mix q)ᴴ`. -/
noncomputable def Z_mix (q : ℕ) [Fact q.Prime] :
    Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ :=
  U 2 q * (K_mix q)ᴴ

/-- First commuting MASA unitary `D_mix q = (1 / √2) (1 + i Z_mix q)`. -/
noncomputable def D_mix (q : ℕ) [Fact q.Prime] :
    Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) • (1 + Complex.I • Z_mix q)

/-- Second commuting MASA unitary `G_mix q = D_mix q * K_mix q`. -/
noncomputable def G_mix (q : ℕ) [Fact q.Prime] :
    Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ :=
  D_mix q * K_mix q

private lemma W_block_2_0_apply (q : ℕ) [Fact q.Prime] (x y : BlockIdx 2 q) :
    W_block 2 q 0 x y = A0 q x.1 y.1 * A q (x.2 0) (y.2 0) := by
  simp [W_block, blockFactor]

private lemma W_block_2_1_apply (q : ℕ) [Fact q.Prime] (x y : BlockIdx 2 q) :
    W_block 2 q 1 x y = A0 q x.1 y.1 * F q (x.2 0) (y.2 0) := by
  simp [W_block, blockFactor]

private lemma W_block_2_0_mul_1_apply (q : ℕ) [Fact q.Prime] (x y : BlockIdx 2 q) :
    (W_block 2 q 0 * W_block 2 q 1) x y =
      (if x.1 = y.1 then 1 else 0) * (A q * F q) (x.2 0) (y.2 0) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z1 : Idx q,
      ∑ z2 : Fin 1 → Idx2 q, W_block 2 q 0 x (z1, z2) * W_block 2 q 1 (z1, z2) y =
      (A0 q x.1 z1 * A0 q z1 y.1) * (A q * F q) (x.2 0) (y.2 0) := by
    intro z1
    have hterm : ∀ z2 : Fin 1 → Idx2 q,
        W_block 2 q 0 x (z1, z2) * W_block 2 q 1 (z1, z2) y =
        (A0 q x.1 z1 * A0 q z1 y.1) * (A q (x.2 0) (z2 0) * F q (z2 0) (y.2 0)) := by
      intro z2; rw [W_block_2_0_apply, W_block_2_1_apply]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Matrix.mul_apply]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Idx2 q)) _ _ fun _ => rfl
  simp_rw [hinner, ← Finset.sum_mul]
  congr 1
  have hA02 : A0 q * A0 q = 1 := by
    have h := A0_unitary q; rwa [A0_conjTranspose] at h
  have hmul : ∑ z1 : Idx q, A0 q x.1 z1 * A0 q z1 y.1 = (A0 q * A0 q) x.1 y.1 := by
    rw [Matrix.mul_apply]
  rw [hmul, hA02, Matrix.one_apply]

private lemma W_block_2_010_apply (q : ℕ) [Fact q.Prime] (x y : BlockIdx 2 q) :
    (W_block 2 q 0 * W_block 2 q 1 * W_block 2 q 0) x y =
      A0 q x.1 y.1 * (A q * F q * A q) (x.2 0) (y.2 0) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x.1]
  · simp only [W_block_2_0_mul_1_apply, W_block_2_0_apply, ↓reduceIte, one_mul]
    have hterm : ∀ z2 : Fin 1 → Idx2 q,
        (A q * F q) (x.2 0) (z2 0) * (A0 q x.1 y.1 * A q (z2 0) (y.2 0)) =
        A0 q x.1 y.1 * ((A q * F q) (x.2 0) (z2 0) * A q (z2 0) (y.2 0)) := fun _ => by ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Matrix.mul_apply]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Idx2 q)) _ _ fun _ => rfl
  · intro z1 _ hne
    refine Finset.sum_eq_zero fun z2 _ => ?_
    rw [W_block_2_0_mul_1_apply, if_neg (Ne.symm hne), zero_mul, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ x.1) hmem

lemma K_mix_unitary (q : ℕ) [Fact q.Prime] : (K_mix q)ᴴ * K_mix q = 1 := by
  have hW01 : (W_block 2 q 0 * W_block 2 q 1)ᴴ * (W_block 2 q 0 * W_block 2 q 1) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W_block 2 q 0)ᴴ,
      W_block_unitary, Matrix.one_mul, W_block_unitary]
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · have h1 :
            ∑ z : BlockIdx 2 q, (K_mix q)ᴴ (0, x) (0, z) * K_mix q (0, z) (0, y) =
            ((W_block 2 q 0 * W_block 2 q 1)ᴴ * (W_block 2 q 0 * W_block 2 q 1)) x y := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun z _ => by simp [Matrix.conjTranspose_apply, K_mix]
        rw [h1, hW01]
        by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
      · simp only [Matrix.conjTranspose_apply, K_mix, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
        · intro z _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ x) hmem
    · intro c _ hne
      refine Finset.sum_eq_zero fun z _ => by
        simp [Matrix.conjTranspose_apply, K_mix, hne]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  · have hne : (a, x) ≠ (b, y) := fun h => hab (congrArg Prod.fst h)
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hca : c = a
    · subst hca; simp [Matrix.conjTranspose_apply, K_mix, hab]
    · simp [Matrix.conjTranspose_apply, K_mix, hca]

private lemma fourierEntry_two (a b : Fin 2) :
    fourierEntry 2 a b = (if a = 1 ∧ b = 1 then -1 else 1) / (Real.sqrt 2 : ℂ) := by
  have hexp2 : Complex.exp (2 * ↑Real.pi * Complex.I / 2) = -1 := by
    rw [show (2 : ℂ) * ↑Real.pi * Complex.I / 2 = ↑Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  fin_cases a <;> fin_cases b <;>
    simp [fourierEntry, fourierPhase, hexp2]

private lemma U_two_apply (q : ℕ) [Fact q.Prime] (a b : Fin 2) (x y : BlockIdx 2 q) :
    U 2 q (a, x) (b, y) =
      ((if a = 1 ∧ b = 1 then -1 else 1) / (Real.sqrt 2 : ℂ)) * W_block 2 q a x y := by
  rw [U, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single y]
    · simp [W, H, fourierEntry_two, mul_comm]
    · intro z _ hne; simp [W, H, hne]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  · intro c _ hne; refine Finset.sum_eq_zero fun z _ => by simp [W, Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

private lemma Z_mix_apply (q : ℕ) [Fact q.Prime] (a b : Fin 2) (x y : BlockIdx 2 q) :
    Z_mix q (a, x) (b, y) =
      (1 / (Real.sqrt 2 : ℂ)) *
        (if a = 0 ∧ b = 0 then (W_block 2 q 0 * W_block 2 q 1 * W_block 2 q 0) x y
         else if a = 1 ∧ b = 1 then -(W_block 2 q 1 x y)
         else W_block 2 q 0 x y) := by
  have hW0_sq : W_block 2 q 0 * W_block 2 q 0 = 1 := by
    have h := W_block_unitary 2 q 0; rwa [W_block_conjTranspose] at h
  have hW1_sq : W_block 2 q 1 * W_block 2 q 1 = 1 := by
    have h := W_block_unitary 2 q 1; rwa [W_block_conjTranspose] at h
  have hW01H : (W_block 2 q 0 * W_block 2 q 1)ᴴ = W_block 2 q 1 * W_block 2 q 0 := by
    rw [Matrix.conjTranspose_mul, W_block_conjTranspose, W_block_conjTranspose]
  rw [Z_mix, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · -- (0, 0)
      have h1 :
          ∑ z : BlockIdx 2 q, U 2 q (0, x) (0, z) * (K_mix q)ᴴ (0, z) (0, y) =
          (1 / (Real.sqrt 2 : ℂ)) *
            (W_block 2 q 0 * (W_block 2 q 0 * W_block 2 q 1)ᴴ) x y := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [U_two_apply]
        simp only [Fin.isValue, zero_ne_one, and_false, ↓reduceIte, Matrix.conjTranspose_apply, K_mix]
        ring
      rw [h1, hW01H, ← Matrix.mul_assoc, if_pos ⟨rfl, rfl⟩]
    · -- (0, 1)
      rw [Finset.sum_eq_single y]
      · rw [U_two_apply]; simp [Matrix.conjTranspose_apply, K_mix]
      · intro z _ hne; simp [Matrix.conjTranspose_apply, K_mix, Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ y) hmem
    · -- (1, 0)
      have h1 :
          ∑ z : BlockIdx 2 q, U 2 q (1, x) (0, z) * (K_mix q)ᴴ (0, z) (0, y) =
          (1 / (Real.sqrt 2 : ℂ)) *
            (W_block 2 q 1 * (W_block 2 q 0 * W_block 2 q 1)ᴴ) x y := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [U_two_apply]
        simp only [Fin.isValue, one_ne_zero, zero_ne_one, and_false, ↓reduceIte,
          Matrix.conjTranspose_apply, K_mix]
        ring
      rw [h1, hW01H, ← Matrix.mul_assoc, hW1_sq, Matrix.one_mul,
        if_neg (by decide), if_neg (by decide)]
    · -- (1, 1)
      rw [Finset.sum_eq_single y]
      · rw [U_two_apply, if_pos ⟨rfl, rfl⟩, if_neg (by decide), if_pos ⟨rfl, rfl⟩]
        simp [Matrix.conjTranspose_apply, K_mix]; ring
      · intro z _ hne; simp [Matrix.conjTranspose_apply, K_mix, Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ y) hmem
  · intro c _ hne
    refine Finset.sum_eq_zero fun z _ => by
      simp [Matrix.conjTranspose_apply, K_mix, Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ b) hmem

lemma Z_mix_conjTranspose (q : ℕ) [Fact q.Prime] : (Z_mix q)ᴴ = Z_mix q := by
  have h010H : (W_block 2 q 0 * W_block 2 q 1 * W_block 2 q 0)ᴴ =
      W_block 2 q 0 * W_block 2 q 1 * W_block 2 q 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      W_block_conjTranspose, W_block_conjTranspose, Matrix.mul_assoc]
  have hstar_coef : star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by
    simp [Complex.star_def]
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.conjTranspose_apply, Z_mix_apply, Z_mix_apply, star_mul', hstar_coef]
  congr 1
  fin_cases a <;> fin_cases b
  · rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
    have h := congrFun (congrFun h010H x) y
    simpa [Matrix.conjTranspose_apply] using h
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    have h := congrFun (congrFun (W_block_conjTranspose 2 q 0) x) y
    simpa [Matrix.conjTranspose_apply] using h
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    have h := congrFun (congrFun (W_block_conjTranspose 2 q 0) x) y
    simpa [Matrix.conjTranspose_apply] using h
  · rw [if_neg (by decide), if_pos ⟨rfl, rfl⟩, if_neg (by decide), if_pos ⟨rfl, rfl⟩, star_neg]
    have h := congrFun (congrFun (W_block_conjTranspose 2 q 1) x) y
    simpa [Matrix.conjTranspose_apply] using congrArg Neg.neg h

lemma Z_mix_unitary (q : ℕ) [Fact q.Prime] : (Z_mix q)ᴴ * Z_mix q = 1 := by
  have hKKH : K_mix q * (K_mix q)ᴴ = 1 := mul_eq_one_comm.mp (K_mix_unitary q)
  rw [Z_mix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U 2 q)ᴴ, U_unitary 2 q (by omega), Matrix.one_mul, hKKH]

lemma D_mix_unitary (q : ℕ) [Fact q.Prime] : (D_mix q)ᴴ * D_mix q = 1 := by
  have hZsq : Z_mix q * Z_mix q = 1 := by
    have h := Z_mix_unitary q; rwa [Z_mix_conjTranspose] at h
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [D_mix, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Z_mix_conjTranspose]
  simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZsq]
  have hsimp :
      (1 : Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ) + Complex.I • Z_mix q +
        ((-Complex.I) • Z_mix q + (-Complex.I * Complex.I) • 1) = (2 : ℂ) • 1 := by
    have hII : -Complex.I * Complex.I = 1 := by simp
    rw [hII, one_smul, neg_smul]
    ext i j; simp; ring
  rw [hsimp, smul_smul]
  have hcoef : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2 = 1 := by
    have h1 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2 =
        2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
    rw [h1, hsqrt2, div_self (by norm_num : (2 : ℂ) ≠ 0)]
  rw [hcoef, one_smul]

lemma G_mix_unitary (q : ℕ) [Fact q.Prime] : (G_mix q)ᴴ * G_mix q = 1 := by
  rw [G_mix, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D_mix q)ᴴ,
    D_mix_unitary, Matrix.one_mul, K_mix_unitary]

lemma D_mix_conjTranspose_mul_G_mix (q : ℕ) [Fact q.Prime] : (D_mix q)ᴴ * G_mix q = K_mix q := by
  rw [G_mix, ← Matrix.mul_assoc, D_mix_unitary, Matrix.one_mul]

/-- Commutation of the two mixed-rank MASA pinching projections `pinchOp (D_mix q)` and `pinchOp (G_mix q)`. -/
lemma pinchOp_D_mix_comm_G_mix (q : ℕ) [Fact q.Prime] :
    pinchOp (D_mix q) * pinchOp (G_mix q) = pinchOp (G_mix q) * pinchOp (D_mix q) := by
  let κ := Sum (Idx q × (ZMod q × ZMod q × ZMod q × ZMod q)) (BlockIdx 2 q)
  let rowClass : MultiscaleIdx 2 q → κ := fun i =>
    if i.1 = 0 then Sum.inl (i.2.1, afRowClass (i.2.2 0)) else Sum.inr i.2
  let colClass : MultiscaleIdx 2 q → κ := fun j =>
    if j.1 = 0 then Sum.inl (j.2.1, afColClass (j.2.2 0)) else Sum.inr j.2
  let c : κ → ℝ := fun k => match k with | Sum.inl _ => 1 / (q : ℝ) ^ 2 | Sum.inr _ => 1
  refine pinchOp_comm_of_block_flat (D_mix q) (K_mix q) (D_mix_unitary q) (K_mix_unitary q)
    rowClass colClass c fun ⟨a, x⟩ ⟨b, y⟩ => ?_
  fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · -- (0, 0)
    by_cases hp : x.1 = y.1
    · by_cases hcl : afRowClass (x.2 0) = afColClass (y.2 0)
      · simp [K_mix, W_block_2_0_mul_1_apply, rowClass, colClass, c, hp, hcl, norm_sq_AF_apply]
      · have hne : rowClass (0, x) ≠ colClass (0, y) := fun h => by
          dsimp only [rowClass, colClass] at h; simp only [↓reduceIte] at h
          injection h with h1; exact hcl (congrArg Prod.snd h1)
        simp [K_mix, W_block_2_0_mul_1_apply, hne, hp, hcl, norm_sq_AF_apply]
    · have hne : rowClass (0, x) ≠ colClass (0, y) := fun h => by
        dsimp only [rowClass, colClass] at h; simp only [↓reduceIte] at h
        injection h with h1; injection h1 with h2 _; exact hp h2
      simp [K_mix, W_block_2_0_mul_1_apply, hne, hp]
  · -- (0, 1)
    simp [K_mix, rowClass, colClass, show (1 : Fin 2) ≠ 0 by decide]
  · -- (1, 0)
    simp [K_mix, rowClass, colClass, show (1 : Fin 2) ≠ 0 by decide]
  · -- (1, 1)
    by_cases hxy : x = y
    · simp [K_mix, rowClass, colClass, c, hxy, show (1 : Fin 2) ≠ 0 by decide]
    · simp only [K_mix, rowClass, colClass, c, hxy, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      rw [if_neg]; intro h; cases h; exact absurd rfl hxy

/-- Row support of `K_mix q` is `q ^ 2` on color `0` and `1` on color `1`. -/
lemma rowSupport_K_mix_zero (q : ℕ) [Fact q.Prime] (x : BlockIdx 2 q) :
    rowSupport (K_mix q) (0, x) = q ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  rw [rowSupport]
  have hfilt :
      Finset.univ.filter (fun j : MultiscaleIdx 2 q => K_mix q (0, x) j ≠ 0) =
      (Finset.univ.filter (fun b : Idx2 q => afColClass b = afRowClass (x.2 0))).image
        (fun b => ((0 : Fin 2), (x.1, fun _ => b))) := by
    ext ⟨a, p, f⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hne
      have ha : a = 0 := by
        by_contra h
        exact hne (by simp [K_mix, Ne.symm h])
      subst ha
      have hsq : ‖K_mix q (0, x) (0, (p, f))‖ ^ 2 ≠ 0 := by
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      simp only [K_mix, ↓reduceIte, W_block_2_0_mul_1_apply] at hsq
      have hp : x.1 = p := by
        by_contra h; simp [h] at hsq
      subst hp
      simp only [↓reduceIte, one_mul, norm_sq_AF_apply] at hsq
      have hcl : afRowClass (x.2 0) = afColClass (f 0) := by
        by_contra h; simp [h] at hsq
      exact ⟨f 0, hcl.symm, rfl, rfl, funext fun k => by fin_cases k; rfl⟩
    · rintro ⟨b, hcl, rfl, rfl, rfl⟩
      have hsq : ‖K_mix q (0, x) (0, (x.1, fun _ => b))‖ ^ 2 = 1 / (q : ℝ) ^ 2 := by
        simp [K_mix, W_block_2_0_mul_1_apply, norm_sq_AF_apply, hcl]
      intro h0; rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
      have hpos : (0 : ℝ) < 1 / (q : ℝ) ^ 2 := by positivity
      linarith
  rw [hfilt, Finset.card_image_of_injective]
  · exact card_afColClass_fiber q (afRowClass (x.2 0))
  · intro b1 b2 h
    have hf : (fun _ : Fin 1 => b1) = (fun _ : Fin 1 => b2) := congrArg (fun t => t.2.2) h
    exact congrFun hf 0

lemma rowSupport_K_mix_one (q : ℕ) [Fact q.Prime] (x : BlockIdx 2 q) :
    rowSupport (K_mix q) (1, x) = 1 := by
  rw [rowSupport]
  have hfilt :
      Finset.univ.filter (fun j : MultiscaleIdx 2 q => K_mix q (1, x) j ≠ 0) = {(1, x)} := by
    ext ⟨a, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases a
    · simp [K_mix]
    · simp only [K_mix, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, true_and]
      by_cases hxy : x = y <;> simp [hxy, eq_comm]
  rw [hfilt, Finset.card_singleton]

lemma rowProb_K_mix_one (q : ℕ) [Fact q.Prime] :
    rowProb (fun i : MultiscaleIdx 2 q => rowSupport (K_mix q) i = 1) = 1 / 2 := by
  have hq2_ne1 : q ^ 2 ≠ 1 := by
    have h2 : 2 ≤ q := (Fact.out (p := q.Prime)).two_le
    nlinarith
  rw [rowProb]
  have hcard :
      (Finset.univ.filter (fun i : MultiscaleIdx 2 q => rowSupport (K_mix q) i = 1)).card =
      Fintype.card (BlockIdx 2 q) := by
    have hfilt :
        Finset.univ.filter (fun i : MultiscaleIdx 2 q => rowSupport (K_mix q) i = 1) =
        Finset.univ.image (fun x : BlockIdx 2 q => ((1 : Fin 2), x)) := by
      ext ⟨a, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      fin_cases a
      · change rowSupport (K_mix q) (0, x) = 1 ↔ ∃ a, (1 : Fin 2) = 0 ∧ a = x
        simp [rowSupport_K_mix_zero, (Fact.out (p := q.Prime)).ne_one]
      · change rowSupport (K_mix q) (1, x) = 1 ↔ ∃ a, (1 : Fin 2) = 1 ∧ a = x
        simp [rowSupport_K_mix_one]
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_univ]
  have hcard_tot : Fintype.card (MultiscaleIdx 2 q) = 2 * Fintype.card (BlockIdx 2 q) := by
    show Fintype.card (Fin 2 × BlockIdx 2 q) = 2 * Fintype.card (BlockIdx 2 q)
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [hcard, hcard_tot]
  have hpos : (0 : ℝ) < (Fintype.card (BlockIdx 2 q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  push_cast; field_simp [hpos.ne']

lemma rowProb_K_mix_q_sq (q : ℕ) [Fact q.Prime] :
    rowProb (fun i : MultiscaleIdx 2 q => rowSupport (K_mix q) i = q ^ 2) = 1 / 2 := by
  have hq2_ne1 : q ^ 2 ≠ 1 := by
    have h2 : 2 ≤ q := (Fact.out (p := q.Prime)).two_le
    nlinarith
  rw [rowProb]
  have hcard :
      (Finset.univ.filter (fun i : MultiscaleIdx 2 q => rowSupport (K_mix q) i = q ^ 2)).card =
      Fintype.card (BlockIdx 2 q) := by
    have hfilt :
        Finset.univ.filter (fun i : MultiscaleIdx 2 q => rowSupport (K_mix q) i = q ^ 2) =
        Finset.univ.image (fun x : BlockIdx 2 q => ((0 : Fin 2), x)) := by
      ext ⟨a, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      fin_cases a
      · change rowSupport (K_mix q) (0, x) = q ^ 2 ↔ ∃ a, (0 : Fin 2) = 0 ∧ a = x
        simp [rowSupport_K_mix_zero]
      · change rowSupport (K_mix q) (1, x) = q ^ 2 ↔ ∃ a, (0 : Fin 2) = 1 ∧ a = x
        simp [rowSupport_K_mix_one, Ne.symm hq2_ne1]
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_univ]
  have hcard_tot : Fintype.card (MultiscaleIdx 2 q) = 2 * Fintype.card (BlockIdx 2 q) := by
    show Fintype.card (Fin 2 × BlockIdx 2 q) = 2 * Fintype.card (BlockIdx 2 q)
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [hcard, hcard_tot]
  have hpos : (0 : ℝ) < (Fintype.card (BlockIdx 2 q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  push_cast; field_simp [hpos.ne']

/-! ### Section 9: Spectral Lower Bounds for `Z_mix q` and `(K_mix q)ᴴ * Z_mix q * K_mix q` -/

/-- Leg 2: `‖((K_mix q)ᴴ * Z_mix q * K_mix q) (a,x) (b,y)‖^2 = (1/2) * P_block 2 q 1 x y`. -/
private lemma norm_sq_KZ_mix_apply (q : ℕ) [Fact q.Prime] (a b : Fin 2) (x y : BlockIdx 2 q) :
    ‖((K_mix q)ᴴ * Z_mix q * K_mix q) (a, x) (b, y)‖ ^ 2 = (1 / 2 : ℝ) * P_block 2 q 1 x y := by
  have hW0_sq : W_block 2 q 0 * W_block 2 q 0 = 1 := by
    have h := W_block_unitary 2 q 0; rwa [W_block_conjTranspose] at h
  have hW1_sq : W_block 2 q 1 * W_block 2 q 1 = 1 := by
    have h := W_block_unitary 2 q 1; rwa [W_block_conjTranspose] at h
  have hW01H : (W_block 2 q 0 * W_block 2 q 1)ᴴ = W_block 2 q 1 * W_block 2 q 0 := by
    rw [Matrix.conjTranspose_mul, W_block_conjTranspose, W_block_conjTranspose]
  have hKZ_eq : ((K_mix q)ᴴ * Z_mix q * K_mix q) (a, x) (b, y) =
      ((if a = 1 ∧ b = 1 then -1 else 1) / (Real.sqrt 2 : ℂ)) * W_block 2 q 1 x y := by
    have hZK : Z_mix q * K_mix q = U 2 q := by
      rw [Z_mix, Matrix.mul_assoc, K_mix_unitary q, Matrix.mul_one]
    rw [Matrix.mul_assoc, hZK, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · fin_cases a
      · change ∑ z : BlockIdx 2 q, (K_mix q)ᴴ (0, x) (0, z) * U 2 q (0, z) (b, y) =
          ((if (0 : Fin 2) = 1 ∧ b = 1 then -1 else 1) / (Real.sqrt 2 : ℂ)) * W_block 2 q 1 x y
        have h1 :
            ∑ z : BlockIdx 2 q, (K_mix q)ᴴ (0, x) (0, z) * U 2 q (0, z) (b, y) =
            (1 / (Real.sqrt 2 : ℂ)) * ((W_block 2 q 0 * W_block 2 q 1)ᴴ * W_block 2 q 0) x y := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [U_two_apply]
          simp only [Fin.isValue, zero_ne_one, false_and, ↓reduceIte, Matrix.conjTranspose_apply, K_mix]
          ring
        rw [h1, hW01H, Matrix.mul_assoc, hW0_sq, Matrix.mul_one]
        simp
      · change ∑ z : BlockIdx 2 q, (K_mix q)ᴴ (1, x) (1, z) * U 2 q (1, z) (b, y) =
          ((if (1 : Fin 2) = 1 ∧ b = 1 then -1 else 1) / (Real.sqrt 2 : ℂ)) * W_block 2 q 1 x y
        rw [Finset.sum_eq_single x]
        · rw [U_two_apply]
          simp [Matrix.conjTranspose_apply, K_mix]
        · intro z _ hne; simp [Matrix.conjTranspose_apply, K_mix, hne]
        · intro hmem; exact absurd (Finset.mem_univ x) hmem
    · intro c _ hne
      refine Finset.sum_eq_zero fun z _ => by simp [Matrix.conjTranspose_apply, K_mix, hne]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  rw [hKZ_eq, norm_mul, mul_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsign : ‖(if a = 1 ∧ b = 1 then (-1 : ℂ) else 1)‖ ^ 2 = 1 := by split_ifs <;> simp
  rw [hsign]
  -- `‖W_block 2 q 1 x y‖ ^ 2 = P_block 2 q 1 x y`
  have hP1 : ‖W_block 2 q 1 x y‖ ^ 2 = P_block 2 q 1 x y := by
    rw [W_block_2_1_apply, norm_mul, mul_pow, norm_sq_A0_eq_P0]
    simp only [P_block, E2, Matrix.of_apply]
    congr 1
    rw [Finset.prod_eq_single (0 : Fin (2 - 1))]
    · simp only [show ((0 : Fin (2 - 1)) : ℕ) < ((1 : Fin 2) : ℕ) by decide, ↓reduceIte,
        F, norm_mul, norm_div, norm_one, norm_stdAddChar, norm_pow, Complex.norm_natCast,
        card_idx2]
      push_cast; ring
    · intro k _ hk; exact absurd (Fin.ext (by omega)) hk
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hP1]

lemma quad_KZ_mix_ge (q : ℕ) [Fact q.Prime] (v : MultiscaleIdx 2 q → ℝ) :
    -(1 / Real.sqrt (q : ℝ)) * ∑ i : MultiscaleIdx 2 q, v i ^ 2 ≤
      ∑ i : MultiscaleIdx 2 q, ∑ j : MultiscaleIdx 2 q,
        v i * ‖((K_mix q)ᴴ * Z_mix q * K_mix q) i j‖ ^ 2 * v j := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  let s : BlockIdx 2 q → ℝ := fun x => v (0, x) + v (1, x)
  have hsplit : ∀ f : MultiscaleIdx 2 q → ℝ,
      ∑ i : MultiscaleIdx 2 q, f i = ∑ x : BlockIdx 2 q, (f (0, x) + f (1, x)) := by
    intro f
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  have hLHS :
      ∑ i : MultiscaleIdx 2 q, ∑ j : MultiscaleIdx 2 q,
        v i * ‖((K_mix q)ᴴ * Z_mix q * K_mix q) i j‖ ^ 2 * v j =
      (1 / 2 : ℝ) * ∑ x : BlockIdx 2 q, s x * ((P_block 2 q 1).mulVec s x) := by
    rw [hsplit]
    simp_rw [hsplit, norm_sq_KZ_mix_apply]
    rw [Finset.mul_sum]
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by dsimp [s]; ring
  have hquad := quad_P_block_ge 2 q 1 s
  have hs_le : ∑ x : BlockIdx 2 q, s x ^ 2 ≤ 2 * ∑ i : MultiscaleIdx 2 q, v i ^ 2 := by
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => by dsimp [s]; nlinarith [sq_nonneg (v (0, x) - v (1, x))]
  rw [hLHS]
  have h1 : -(1 / Real.sqrt (q : ℝ)) * ∑ i : MultiscaleIdx 2 q, v i ^ 2 ≤
      (1 / 2 : ℝ) * (-(1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx 2 q, s x ^ 2) := by
    have hcoeff : 0 ≤ 1 / Real.sqrt (q : ℝ) := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
/-- Leg 1: `∑ i j, v i * ‖Z_mix q i j‖^2 * v j ≥ -(1 / √q) * ∑ i, v i ^ 2`. -/
lemma quad_Z_mix_ge (q : ℕ) [Fact q.Prime] (v : MultiscaleIdx 2 q → ℝ) :
    -(1 / Real.sqrt (q : ℝ)) * ∑ i : MultiscaleIdx 2 q, v i ^ 2 ≤
      ∑ i : MultiscaleIdx 2 q, ∑ j : MultiscaleIdx 2 q,
        v i * ‖Z_mix q i j‖ ^ 2 * v j := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
  have hN2_pos : (0 : ℝ) < (Fintype.card (Idx2 q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN2_eq : (Fintype.card (Idx2 q) : ℝ) = (q : ℝ) ^ 6 := by rw [card_idx2]; push_cast; rfl
  -- Entrywise squared moduli of Z_mix q
  have hZ00 : ∀ x y : BlockIdx 2 q,
      ‖Z_mix q (0, x) (0, y)‖ ^ 2 = (1 / 2 : ℝ) * (P0 q x.1 y.1 * MAFA q (x.2 0) (y.2 0)) := by
    intro x y
    rw [Z_mix_apply, if_pos ⟨rfl, rfl⟩, norm_mul, mul_pow, norm_div, norm_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), W_block_2_010_apply, norm_mul, mul_pow,
      norm_sq_A0_eq_P0]
    simp only [MAFA, Matrix.of_apply]
  have hZ01 : ∀ x y : BlockIdx 2 q,
      ‖Z_mix q (0, x) (1, y)‖ ^ 2 = (1 / 2 : ℝ) * (P0 q x.1 y.1 * MA q (x.2 0) (y.2 0)) := by
    intro x y
    rw [Z_mix_apply, if_neg (by decide), if_neg (by decide), norm_mul, mul_pow, norm_div, norm_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), W_block_2_0_apply, norm_mul, mul_pow,
      norm_sq_A0_eq_P0]
    simp only [MA, Matrix.of_apply, A, norm_mul, mul_pow, norm_sq_A0_eq_P0]
  have hZ10 : ∀ x y : BlockIdx 2 q,
      ‖Z_mix q (1, x) (0, y)‖ ^ 2 = (1 / 2 : ℝ) * (P0 q x.1 y.1 * MA q (x.2 0) (y.2 0)) := by
    intro x y
    rw [Z_mix_apply, if_neg (by decide), if_neg (by decide), norm_mul, mul_pow, norm_div, norm_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), W_block_2_0_apply, norm_mul, mul_pow,
      norm_sq_A0_eq_P0]
    simp only [MA, Matrix.of_apply, A, norm_mul, mul_pow, norm_sq_A0_eq_P0]
  have hZ11 : ∀ x y : BlockIdx 2 q,
      ‖Z_mix q (1, x) (1, y)‖ ^ 2 = (1 / 2 : ℝ) * (P0 q x.1 y.1 * (1 / (Fintype.card (Idx2 q) : ℝ))) := by
    intro x y
    rw [Z_mix_apply, if_neg (by decide), if_pos ⟨rfl, rfl⟩, norm_mul, mul_pow, norm_div, norm_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_neg, W_block_2_1_apply, norm_mul, mul_pow,
      norm_sq_A0_eq_P0]
    simp only [F, norm_mul, norm_div, norm_one, norm_stdAddChar, norm_pow,
      Complex.norm_natCast, hN2_eq]
    ring
  -- Reindex `BlockIdx 2 q` to `Idx q × Idx2 q`
  let v0 : Idx q → Idx2 q → ℝ := fun p a => v (0, (p, fun _ => a))
  let v1 : Idx q → Idx2 q → ℝ := fun p a => v (1, (p, fun _ => a))
  let c0 : Idx q → ℝ := fun p => (1 / (Fintype.card (Idx2 q) : ℝ)) * ∑ a : Idx2 q, v0 p a
  let c1 : Idx q → ℝ := fun p => (1 / (Fintype.card (Idx2 q) : ℝ)) * ∑ a : Idx2 q, v1 p a
  let u0 : Idx q → Idx2 q → ℝ := fun p a => v0 p a - c0 p
  let u1 : Idx q → Idx2 q → ℝ := fun p a => v1 p a - c1 p
  have hu0_sum : ∀ p, ∑ a : Idx2 q, u0 p a = 0 := by
    intro p
    simp only [u0, c0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN2_pos.ne']; ring
  have hu1_sum : ∀ p, ∑ a : Idx2 q, u1 p a = 0 := by
    intro p
    simp only [u1, c1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN2_pos.ne']; ring
  -- Helper: bilinear form for doubly stochastic kernel M decomposes cleanly into c + u
  have hbilin_decomp : ∀ (M : Matrix (Idx2 q) (Idx2 q) ℝ)
      (hrow : ∀ a, ∑ b, M a b = 1) (hcol : ∀ b, ∑ a, M a b = 1)
      (f g : Idx q → Idx2 q → ℝ) (cf cg : Idx q → ℝ)
      (hf : ∀ p, ∑ a, (f p a - cf p) = 0) (hg : ∀ p, ∑ b, (g p b - cg p) = 0)
      (p p' : Idx q),
      ∑ a : Idx2 q, ∑ b : Idx2 q, f p a * M a b * g p' b =
      (Fintype.card (Idx2 q) : ℝ) * (cf p * cg p') +
      ∑ a : Idx2 q, ∑ b : Idx2 q,
        (f p a - cf p) * (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * (g p' b - cg p') := by
    intro M hrow hcol f g cf cg hf hg p p'
    have hsplit : ∀ a b,
        f p a * M a b * g p' b =
        cf p * cg p' * M a b +
        cf p * M a b * (g p' b - cg p') +
        (f p a - cf p) * M a b * cg p' +
        (f p a - cf p) * M a b * (g p' b - cg p') := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hT1 : ∑ a : Idx2 q, ∑ b : Idx2 q, cf p * cg p' * M a b =
        (Fintype.card (Idx2 q) : ℝ) * (cf p * cg p') := by
      have h1 : ∀ a : Idx2 q, ∑ b : Idx2 q, cf p * cg p' * M a b = cf p * cg p' := fun a => by
        rw [← Finset.mul_sum, hrow a, mul_one]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hT2 : ∑ a : Idx2 q, ∑ b : Idx2 q, cf p * M a b * (g p' b - cg p') = 0 := by
      rw [Finset.sum_comm]
      have h1 : ∀ b : Idx2 q,
          ∑ a : Idx2 q, cf p * M a b * (g p' b - cg p') = cf p * (g p' b - cg p') := by
        intro b
        calc ∑ a : Idx2 q, cf p * M a b * (g p' b - cg p')
            = cf p * (∑ a : Idx2 q, M a b) * (g p' b - cg p') := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = cf p * (g p' b - cg p') := by rw [hcol b, mul_one]
      simp_rw [h1]
      rw [← Finset.mul_sum, hg p', mul_zero]
    have hT3 : ∑ a : Idx2 q, ∑ b : Idx2 q, (f p a - cf p) * M a b * cg p' = 0 := by
      have h1 : ∀ a : Idx2 q,
          ∑ b : Idx2 q, (f p a - cf p) * M a b * cg p' = (f p a - cf p) * cg p' := by
        intro a
        calc ∑ b : Idx2 q, (f p a - cf p) * M a b * cg p'
            = (f p a - cf p) * (∑ b : Idx2 q, M a b) * cg p' := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = (f p a - cf p) * cg p' := by rw [hrow a, mul_one]
      simp_rw [h1]
      rw [← Finset.sum_mul, hf p, zero_mul]
    have hT4 :
        ∑ a : Idx2 q, ∑ b : Idx2 q, (f p a - cf p) * M a b * (g p' b - cg p') =
        ∑ a : Idx2 q, ∑ b : Idx2 q,
          (f p a - cf p) * (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * (g p' b - cg p') := by
      have hdiff :
          ∑ a : Idx2 q, ∑ b : Idx2 q,
            (f p a - cf p) * (1 / (Fintype.card (Idx2 q) : ℝ)) * (g p' b - cg p') = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.mul_sum, hg p', mul_zero]
      have hsub : ∀ a b,
          (f p a - cf p) * (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * (g p' b - cg p') =
          (f p a - cf p) * M a b * (g p' b - cg p') -
          (f p a - cf p) * (1 / (Fintype.card (Idx2 q) : ℝ)) * (g p' b - cg p') := fun _ _ => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, hdiff, sub_zero]
    rw [hT1, hT2, hT3, hT4]; ring
  -- Reindex sum over BlockIdx 2 q to Idx q × Idx2 q
  have hsum_block : ∀ (F : BlockIdx 2 q → ℝ),
      ∑ x : BlockIdx 2 q, F x = ∑ p : Idx q, ∑ a : Idx2 q, F (p, fun _ => a) := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Idx2 q)) _ _ fun f => by
      congr 1; exact Prod.ext rfl (funext fun k => by fin_cases k; rfl)
  have hsplit_idx : ∀ (F : MultiscaleIdx 2 q → ℝ),
      ∑ i : MultiscaleIdx 2 q, F i = ∑ x : BlockIdx 2 q, F (0, x) + ∑ x : BlockIdx 2 q, F (1, x) := by
    intro F
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  -- Rewrite total quadratic form as Q_const + Q_perp
  have hQ_eq :
      ∑ i : MultiscaleIdx 2 q, ∑ j : MultiscaleIdx 2 q, v i * ‖Z_mix q i j‖ ^ 2 * v j =
      (1 / 2 : ℝ) * (Fintype.card (Idx2 q) : ℝ) *
        (∑ p : Idx q, ∑ p' : Idx q, (c0 p + c1 p) * P0 q p p' * (c0 p' + c1 p')) +
      (1 / 2 : ℝ) * (∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
        ∑ a : Idx2 q, ∑ b : Idx2 q,
          u0 p a * (MAFA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * u0 p' b) +
      (∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
        ∑ a : Idx2 q, ∑ b : Idx2 q,
          u0 p a * (MA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * u1 p' b) := by
    rw [hsplit_idx]
    simp_rw [hsplit_idx, Finset.sum_add_distrib, hZ00, hZ01, hZ10, hZ11, hsum_block]
    -- Apply hbilin_decomp to each of the 4 blocks
    have hMA_col : ∀ b : Idx2 q, ∑ a : Idx2 q, MA q a b = 1 := by
      intro b
      have hsym : ∀ a, MA q a b = MA q b a := fun a => by
        simp only [MA, Matrix.of_apply]
        have h1 := congrFun (congrFun (P0_transpose q) b.1) a.1
        have h2 := congrFun (congrFun (P0_transpose q) b.2) a.2
        simp only [Matrix.transpose_apply] at h1 h2
        rw [h1, h2]
      simp_rw [hsym]; exact sum_MA_row q b
    have hE2_row : ∀ a : Idx2 q, ∑ b : Idx2 q, E2 q a b = 1 := sum_E2_row q
    have hE2_col : ∀ b : Idx2 q, ∑ a : Idx2 q, E2 q a b = 1 := fun b => by
      simp_rw [E2_symm]; exact sum_E2_row q b
    have hblock00 :
        ∑ p : Idx q, ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
          v0 p a * ((1 / 2 : ℝ) * (P0 q p p' * MAFA q a b)) * v0 p' b =
        (1 / 2 : ℝ) * (Fintype.card (Idx2 q) : ℝ) *
          (∑ p : Idx q, ∑ p' : Idx q, c0 p * P0 q p p' * c0 p') +
        (1 / 2 : ℝ) * (∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
          ∑ a : Idx2 q, ∑ b : Idx2 q,
            u0 p a * (MAFA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * u0 p' b) := by
      have h1 : ∀ p : Idx q,
          ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
            v0 p a * ((1 / 2 : ℝ) * (P0 q p p' * MAFA q a b)) * v0 p' b =
          ∑ p' : Idx q, (1 / 2 : ℝ) * P0 q p p' *
            (∑ a : Idx2 q, ∑ b : Idx2 q, v0 p a * MAFA q a b * v0 p' b) := by
        intro p; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [h1, hbilin_decomp (MAFA q) (sum_MAFA_row q) (sum_MAFA_col q) v0 v0 c0 c0 hu0_sum hu0_sum]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ => by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ => by dsimp [u0]; ring
    have hblock01 :
        ∑ p : Idx q, ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
          v0 p a * ((1 / 2 : ℝ) * (P0 q p p' * MA q a b)) * v1 p' b =
        (1 / 2 : ℝ) * (Fintype.card (Idx2 q) : ℝ) *
          (∑ p : Idx q, ∑ p' : Idx q, c0 p * P0 q p p' * c1 p') +
        (1 / 2 : ℝ) * (∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
          ∑ a : Idx2 q, ∑ b : Idx2 q,
            u0 p a * (MA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * u1 p' b) := by
      have h1 : ∀ p : Idx q,
          ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
            v0 p a * ((1 / 2 : ℝ) * (P0 q p p' * MA q a b)) * v1 p' b =
          ∑ p' : Idx q, (1 / 2 : ℝ) * P0 q p p' *
            (∑ a : Idx2 q, ∑ b : Idx2 q, v0 p a * MA q a b * v1 p' b) := by
        intro p; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [h1, hbilin_decomp (MA q) (sum_MA_row q) hMA_col v0 v1 c0 c1 hu0_sum hu1_sum]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ => by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ => by dsimp [u0, u1]; ring
    have hblock10 :
        ∑ p : Idx q, ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
          v1 p a * ((1 / 2 : ℝ) * (P0 q p p' * MA q a b)) * v0 p' b =
        ∑ p : Idx q, ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
          v0 p a * ((1 / 2 : ℝ) * (P0 q p p' * MA q a b)) * v1 p' b := by
      have hP0s : ∀ p p', P0 q p p' = P0 q p' p := fun p p' => by
        have h := congrFun (congrFun (P0_transpose q) p') p
        simpa [Matrix.transpose_apply] using h
      have hMAs : ∀ a b, MA q a b = MA q b a := fun a b => by
        simp only [MA, Matrix.of_apply, hP0s a.1 b.1, hP0s a.2 b.2]
      calc ∑ p : Idx q, ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
              v1 p a * ((1 / 2 : ℝ) * (P0 q p p' * MA q a b)) * v0 p' b
          = ∑ p : Idx q, ∑ p' : Idx q, ∑ a : Idx2 q, ∑ b : Idx2 q,
              v1 p a * ((1 / 2 : ℝ) * (P0 q p p' * MA q a b)) * v0 p' b := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p' : Idx q, ∑ p : Idx q, ∑ a : Idx2 q, ∑ b : Idx2 q,
              v1 p a * ((1 / 2 : ℝ) * (P0 q p p' * MA q a b)) * v0 p' b := Finset.sum_comm
        _ = ∑ p' : Idx q, ∑ p : Idx q, ∑ b : Idx2 q, ∑ a : Idx2 q,
              v0 p' b * ((1 / 2 : ℝ) * (P0 q p' p * MA q b a)) * v1 p a := by
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
              rw [hP0s p p', hMAs a b]; ring
        _ = ∑ p' : Idx q, ∑ b : Idx2 q, ∑ p : Idx q, ∑ a : Idx2 q,
              v0 p' b * ((1 / 2 : ℝ) * (P0 q p' p * MA q b a)) * v1 p a := by
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_comm
    have hblock11 :
        ∑ p : Idx q, ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
          v1 p a * ((1 / 2 : ℝ) * (P0 q p p' * (1 / (Fintype.card (Idx2 q) : ℝ)))) * v1 p' b =
        (1 / 2 : ℝ) * (Fintype.card (Idx2 q) : ℝ) *
          (∑ p : Idx q, ∑ p' : Idx q, c1 p * P0 q p p' * c1 p') := by
      have h1 : ∀ p : Idx q,
          ∑ a : Idx2 q, ∑ p' : Idx q, ∑ b : Idx2 q,
            v1 p a * ((1 / 2 : ℝ) * (P0 q p p' * (1 / (Fintype.card (Idx2 q) : ℝ)))) * v1 p' b =
          ∑ p' : Idx q, (1 / 2 : ℝ) * P0 q p p' *
            (∑ a : Idx2 q, ∑ b : Idx2 q, v1 p a * E2 q a b * v1 p' b) := by
        intro p; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by
          simp only [E2, Matrix.of_apply, hN2_eq]; ring
      simp_rw [h1, hbilin_decomp (E2 q) hE2_row hE2_col v1 v1 c1 c1 hu1_sum hu1_sum]
      have hz : ∀ a b : Idx2 q, E2 q a b - 1 / (Fintype.card (Idx2 q) : ℝ) = 0 := by
        intro a b; simp only [E2, Matrix.of_apply, hN2_eq]; ring
      simp_rw [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ => by ring
    -- Combine the 4 blocks
    dsimp only [v0, v1] at hblock00 hblock01 hblock10 hblock11
    rw [hblock00, hblock10, hblock01, hblock11]
    have hc_comb :
        (∑ p : Idx q, ∑ p' : Idx q, c0 p * P0 q p p' * c0 p') +
        (∑ p : Idx q, ∑ p' : Idx q, c0 p * P0 q p p' * c1 p') +
        (∑ p : Idx q, ∑ p' : Idx q, c0 p * P0 q p p' * c1 p') +
        (∑ p : Idx q, ∑ p' : Idx q, c1 p * P0 q p p' * c1 p') =
        ∑ p : Idx q, ∑ p' : Idx q, (c0 p + c1 p) * P0 q p p' * (c0 p' + c1 p') := by
      have h10c :
          ∑ p : Idx q, ∑ p' : Idx q, c0 p * P0 q p p' * c1 p' =
          ∑ p : Idx q, ∑ p' : Idx q, c1 p * P0 q p p' * c0 p' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
        have h := congrFun (congrFun (P0_transpose q) p') p
        simp only [Matrix.transpose_apply] at h
        rw [h]; ring
      conv_lhs => rw [add_assoc, add_assoc]
      rw [← add_assoc (∑ p, ∑ p', c0 p * P0 q p p' * c1 p'),
        show (∑ p, ∑ p', c0 p * P0 q p p' * c1 p') + (∑ p, ∑ p', c0 p * P0 q p p' * c1 p') =
          (∑ p, ∑ p', c0 p * P0 q p p' * c1 p') + (∑ p, ∑ p', c1 p * P0 q p p' * c0 p') by rw [h10c]]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by ring
    rw [← hc_comb]; ring
  -- Bound 1: constant part via P0 ≥ -(1/√q) I
  have hP0_ge : ∀ w : Idx q → ℝ,
      -(1 / Real.sqrt (q : ℝ)) * ∑ p : Idx q, w p ^ 2 ≤
      ∑ p : Idx q, ∑ p' : Idx q, w p * P0 q p p' * w p' := by
    intro w
    have hN0_pos : (0 : ℝ) < (Fintype.card (Idx q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let z : Idx q → ℝ := fun p => ∑ p' : Idx q, (P0 q p p' - 1 / (Fintype.card (Idx q) : ℝ)) * w p'
    have hsplit : ∑ p : Idx q, ∑ p' : Idx q, w p * P0 q p p' * w p' =
        (1 / (Fintype.card (Idx q) : ℝ)) * (∑ p : Idx q, w p) ^ 2 + ∑ p : Idx q, w p * z p := by
      have h1 : ∀ p : Idx q,
          ∑ p' : Idx q, w p * P0 q p p' * w p' =
          (1 / (Fintype.card (Idx q) : ℝ)) * (w p * ∑ p' : Idx q, w p') + w p * z p := by
        intro p; dsimp [z]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p' _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Idx q)) w z
    have hmix := quad_P0_centered_sq_le q w
    have hsq : (∑ p : Idx q, w p * z p) ^ 2 ≤
        ((1 / Real.sqrt (q : ℝ)) * ∑ p : Idx q, w p ^ 2) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]
      calc (∑ p : Idx q, w p * z p) ^ 2
          ≤ (∑ p : Idx q, w p ^ 2) * (∑ p : Idx q, z p ^ 2) := hcs
        _ ≤ (∑ p : Idx q, w p ^ 2) * ((1 / (q : ℝ)) * ∑ p : Idx q, w p ^ 2) :=
            mul_le_mul_of_nonneg_left hmix (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (1 / (q : ℝ)) * (∑ p : Idx q, w p ^ 2) ^ 2 := by ring
    have habs : |∑ p : Idx q, w p * z p| ≤ (1 / Real.sqrt (q : ℝ)) * ∑ p : Idx q, w p ^ 2 := by
      have hnn : 0 ≤ (1 / Real.sqrt (q : ℝ)) * ∑ p : Idx q, w p ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith [sq_abs (∑ p : Idx q, w p * z p)]
    have hE_nn : 0 ≤ (1 / (Fintype.card (Idx q) : ℝ)) * (∑ p : Idx q, w p) ^ 2 := by positivity
    linarith [neg_abs_le (∑ p : Idx q, w p * z p)]
  have hQ_const :
      -(1 / Real.sqrt (q : ℝ)) * (Fintype.card (Idx2 q) : ℝ) *
        (∑ p : Idx q, c0 p ^ 2 + ∑ p : Idx q, c1 p ^ 2) ≤
      (1 / 2 : ℝ) * (Fintype.card (Idx2 q) : ℝ) *
        (∑ p : Idx q, ∑ p' : Idx q, (c0 p + c1 p) * P0 q p p' * (c0 p' + c1 p')) := by
    have h1 := hP0_ge (fun p => c0 p + c1 p)
    have h2 : ∑ p : Idx q, (c0 p + c1 p) ^ 2 ≤ 2 * (∑ p : Idx q, c0 p ^ 2 + ∑ p : Idx q, c1 p ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (c0 p - c1 p)]
    have hcoeff : 0 ≤ 1 / Real.sqrt (q : ℝ) := by positivity
    have h3 : -(1 / Real.sqrt (q : ℝ)) * (2 * (∑ p : Idx q, c0 p ^ 2 + ∑ p : Idx q, c1 p ^ 2)) ≤
        ∑ p : Idx q, ∑ p' : Idx q, (c0 p + c1 p) * P0 q p p' * (c0 p' + c1 p') := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card (Idx2 q) : ℝ) by positivity)
    linarith
  -- Bound 2: generic bilinear bound for P0 ⊗ (M - E2) using P0 doubly stochastic
  have hP0_bilin_bound : ∀ (M : Matrix (Idx2 q) (Idx2 q) ℝ) (r : ℝ) (hr : 0 ≤ r)
      (hmix : ∀ w : Idx2 q → ℝ,
        ∑ a : Idx2 q, (∑ b : Idx2 q, (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * w b) ^ 2 ≤
          r ^ 2 * ∑ b : Idx2 q, w b ^ 2)
      (f g : Idx q → Idx2 q → ℝ),
      -(r / 2) * (∑ p : Idx q, ∑ a : Idx2 q, f p a ^ 2 + ∑ p : Idx q, ∑ a : Idx2 q, g p a ^ 2) ≤
      ∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
        ∑ a : Idx2 q, ∑ b : Idx2 q, f p a * (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * g p' b := by
    intro M r hr hmix f g
    have hP0_nn : ∀ p p', 0 ≤ P0 q p p' := fun p p' => by simp only [P0, Matrix.of_apply]; positivity
    have hP0_col : ∀ p', ∑ p : Idx q, P0 q p p' = 1 := fun p' => by
      have hsym : ∀ p, P0 q p p' = P0 q p' p := fun p => by
        have h := congrFun (congrFun (P0_transpose q) p') p
        simpa [Matrix.transpose_apply] using h
      simp_rw [hsym]; exact sum_P0_row q p'
    have hpt : ∀ p p' : Idx q,
        -(r / 2) * (∑ a : Idx2 q, f p a ^ 2 + ∑ b : Idx2 q, g p' b ^ 2) ≤
        ∑ a : Idx2 q, ∑ b : Idx2 q, f p a * (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * g p' b := by
      intro p p'
      let z : Idx2 q → ℝ := fun a => ∑ b : Idx2 q, (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * g p' b
      have hsum_eq :
          ∑ a : Idx2 q, ∑ b : Idx2 q, f p a * (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * g p' b =
          ∑ a : Idx2 q, f p a * z a := by
        refine Finset.sum_congr rfl fun a _ => by
          dsimp [z]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsum_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Idx2 q)) (f p) z
      have hzm := hmix (g p')
      have hsf_nn : 0 ≤ ∑ a : Idx2 q, f p a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsg_nn : 0 ≤ ∑ b : Idx2 q, g p' b ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (∑ a : Idx2 q, f p a * z a) ^ 2 ≤
          (r * Real.sqrt (∑ a : Idx2 q, f p a ^ 2) * Real.sqrt (∑ b : Idx2 q, g p' b ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hsf_nn, Real.sq_sqrt hsg_nn]
        calc (∑ a : Idx2 q, f p a * z a) ^ 2
            ≤ (∑ a : Idx2 q, f p a ^ 2) * (∑ a : Idx2 q, z a ^ 2) := hcs
          _ ≤ (∑ a : Idx2 q, f p a ^ 2) * (r ^ 2 * ∑ b : Idx2 q, g p' b ^ 2) :=
              mul_le_mul_of_nonneg_left hzm hsf_nn
          _ = r ^ 2 * (∑ a : Idx2 q, f p a ^ 2) * (∑ b : Idx2 q, g p' b ^ 2) := by ring
      have habs : |∑ a : Idx2 q, f p a * z a| ≤
          r * Real.sqrt (∑ a : Idx2 q, f p a ^ 2) * Real.sqrt (∑ b : Idx2 q, g p' b ^ 2) := by
        have hnn : 0 ≤ r * Real.sqrt (∑ a : Idx2 q, f p a ^ 2) * Real.sqrt (∑ b : Idx2 q, g p' b ^ 2) := by
          positivity
        nlinarith [sq_abs (∑ a : Idx2 q, f p a * z a)]
      have hamgm :
          Real.sqrt (∑ a : Idx2 q, f p a ^ 2) * Real.sqrt (∑ b : Idx2 q, g p' b ^ 2) ≤
          (1 / 2 : ℝ) * (∑ a : Idx2 q, f p a ^ 2 + ∑ b : Idx2 q, g p' b ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt (∑ a : Idx2 q, f p a ^ 2) - Real.sqrt (∑ b : Idx2 q, g p' b ^ 2)),
          Real.sq_sqrt hsf_nn, Real.sq_sqrt hsg_nn]
      have hbd : r * (Real.sqrt (∑ a : Idx2 q, f p a ^ 2) * Real.sqrt (∑ b : Idx2 q, g p' b ^ 2)) ≤
          (r / 2) * (∑ a : Idx2 q, f p a ^ 2 + ∑ b : Idx2 q, g p' b ^ 2) := by
        have := mul_le_mul_of_nonneg_left hamgm hr; linarith
      linarith [neg_abs_le (∑ a : Idx2 q, f p a * z a)]
    calc -(r / 2) * (∑ p : Idx q, ∑ a : Idx2 q, f p a ^ 2 + ∑ p : Idx q, ∑ a : Idx2 q, g p a ^ 2)
        = ∑ p : Idx q, ∑ p' : Idx q,
            P0 q p p' * (-(r / 2) * (∑ a : Idx2 q, f p a ^ 2 + ∑ b : Idx2 q, g p' b ^ 2)) := by
          have h1 : ∀ p p',
              P0 q p p' * (-(r / 2) * (∑ a : Idx2 q, f p a ^ 2 + ∑ b : Idx2 q, g p' b ^ 2)) =
              -(r / 2) * (P0 q p p' * ∑ a : Idx2 q, f p a ^ 2) +
              -(r / 2) * (P0 q p p' * ∑ b : Idx2 q, g p' b ^ 2) := fun _ _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hL : ∑ p : Idx q, ∑ p' : Idx q, P0 q p p' * ∑ a : Idx2 q, f p a ^ 2 =
              ∑ p : Idx q, ∑ a : Idx2 q, f p a ^ 2 := by
            refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul, sum_P0_row, one_mul]
          have hR : ∑ p : Idx q, ∑ p' : Idx q, P0 q p p' * ∑ b : Idx2 q, g p' b ^ 2 =
              ∑ p' : Idx q, ∑ b : Idx2 q, g p' b ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p' _ => by rw [← Finset.sum_mul, hP0_col, one_mul]
          rw [hL, hR]; ring
      _ ≤ ∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
            ∑ a : Idx2 q, ∑ b : Idx2 q, f p a * (M a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * g p' b :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ =>
            mul_le_mul_of_nonneg_left (hpt p p') (hP0_nn p p')
  have hQ_u0 :
      -(1 / (2 * (q : ℝ))) * (2 * ∑ p : Idx q, ∑ a : Idx2 q, u0 p a ^ 2) ≤
      ∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
        ∑ a : Idx2 q, ∑ b : Idx2 q,
          u0 p a * (MAFA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * u0 p' b := by
    have h := hP0_bilin_bound (MAFA q) (1 / (q : ℝ)) (by positivity)
      (fun w => by
        rw [div_pow, one_pow]; exact quad_MAFA_centered_sq_le q w) u0 u0
    have hdiv : (1 / (q : ℝ)) / 2 = 1 / (2 * (q : ℝ)) := by ring
    rw [hdiv] at h
    linarith
  have hQ_u01 :
      -(1 / (2 * Real.sqrt (q : ℝ))) *
        (∑ p : Idx q, ∑ a : Idx2 q, u0 p a ^ 2 + ∑ p : Idx q, ∑ a : Idx2 q, u1 p a ^ 2) ≤
      ∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
        ∑ a : Idx2 q, ∑ b : Idx2 q,
          u0 p a * (MA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * u1 p' b := by
    have h := hP0_bilin_bound (MA q) (1 / Real.sqrt (q : ℝ)) (by positivity)
      (fun w => by
        rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]; exact quad_MA_centered_sq_le q w) u0 u1
    have hdiv : (1 / Real.sqrt (q : ℝ)) / 2 = 1 / (2 * Real.sqrt (q : ℝ)) := by ring
    rwa [hdiv] at h
  -- Orthogonality of norm^2: ∑ v_i^2 = |Idx2 q| * (∑ c0^2 + ∑ c1^2) + ∑ u0^2 + ∑ u1^2
  have hv_norm :
      ∑ i : MultiscaleIdx 2 q, v i ^ 2 =
      (Fintype.card (Idx2 q) : ℝ) * (∑ p : Idx q, c0 p ^ 2 + ∑ p : Idx q, c1 p ^ 2) +
      (∑ p : Idx q, ∑ a : Idx2 q, u0 p a ^ 2 + ∑ p : Idx q, ∑ a : Idx2 q, u1 p a ^ 2) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, hsum_block, hsum_block]
    have h0 : ∑ p : Idx q, ∑ a : Idx2 q, v0 p a ^ 2 =
        (Fintype.card (Idx2 q) : ℝ) * ∑ p : Idx q, c0 p ^ 2 + ∑ p : Idx q, ∑ a : Idx2 q, u0 p a ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : ∀ a : Idx2 q, v0 p a ^ 2 = c0 p ^ 2 + 2 * c0 p * u0 p a + u0 p a ^ 2 := fun a => by
        dsimp [u0]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hu0_sum p, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : ∑ p : Idx q, ∑ a : Idx2 q, v1 p a ^ 2 =
        (Fintype.card (Idx2 q) : ℝ) * ∑ p : Idx q, c1 p ^ 2 + ∑ p : Idx q, ∑ a : Idx2 q, u1 p a ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h2 : ∀ a : Idx2 q, v1 p a ^ 2 = c1 p ^ 2 + 2 * c1 p * u1 p a + u1 p a ^ 2 := fun a => by
        dsimp [u1]; ring
      simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, hu1_sum p, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ p : Idx q, ∑ a : Idx2 q, v0 p a ^ 2) + (∑ p : Idx q, ∑ a : Idx2 q, v1 p a ^ 2) = _
    rw [h0, h1]; ring
  -- Combine all bounds using 1/q ≤ 1/√q
  have hq_inv_le : 1 / (q : ℝ) ≤ 1 / Real.sqrt (q : ℝ) := by
    have hsqrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      nlinarith [Real.sq_sqrt hq_pos.le, Real.sqrt_nonneg (q : ℝ)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hq_pos) hsqrt_le
  have hu0_nn : 0 ≤ ∑ p : Idx q, ∑ a : Idx2 q, u0 p a ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu1_nn : 0 ≤ ∑ p : Idx q, ∑ a : Idx2 q, u1 p a ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoeff_nn : 0 ≤ 1 / (2 * Real.sqrt (q : ℝ)) := by positivity
  have hu0_bd :
      -(1 / (2 * Real.sqrt (q : ℝ))) * ∑ p : Idx q, ∑ a : Idx2 q, u0 p a ^ 2 ≤
      -(1 / (2 * (q : ℝ))) * ∑ p : Idx q, ∑ a : Idx2 q, u0 p a ^ 2 := by
    have hsqrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
      have hsq : Real.sqrt (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hq_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    have h1 : 1 / (2 * (q : ℝ)) ≤ 1 / (2 * Real.sqrt (q : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    nlinarith
  have hhalf_u0 :
      -(1 / (2 * Real.sqrt (q : ℝ))) * ∑ p : Idx q, ∑ a : Idx2 q, u0 p a ^ 2 ≤
      (1 / 2 : ℝ) * (∑ p : Idx q, ∑ p' : Idx q, P0 q p p' *
        ∑ a : Idx2 q, ∑ b : Idx2 q,
          u0 p a * (MAFA q a b - 1 / (Fintype.card (Idx2 q) : ℝ)) * u0 p' b) := by
    linarith [hQ_u0, hu0_bd]
  have hsqrt_split : 1 / Real.sqrt (q : ℝ) = 2 * (1 / (2 * Real.sqrt (q : ℝ))) := by ring
  rw [hQ_eq, hv_norm]
  nlinarith [hQ_const, hhalf_u0, hQ_u01, hsqrt_split, hu0_nn, hu1_nn, hcoeff_nn]

/-- Helper: `‖(1 + i * H) i j‖^2 = δ_{ij} + ‖H i j‖^2` for any Hermitian matrix `H`. -/
private lemma norm_sq_one_add_I_smul_hermitian {ι : Type*} [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : Hᴴ = H) (i j : ι) :
    ‖((1 : Matrix ι ι ℂ) + Complex.I • H) i j‖ ^ 2 =
      (if i = j then (1 : ℝ) else 0) + ‖H i j‖ ^ 2 := by
  by_cases hij : i = j
  · subst hij
    have him : (H i i).im = 0 := by
      have h := congrFun (congrFun hH i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      have h2 := congrArg Complex.im h
      simp at h2
      linarith
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
      Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, him]
    ring
  · simp [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul, hij,
      Complex.norm_I]

/-- Helper: `‖(H + i * 1) i j‖^2 = δ_{ij} + ‖H i j‖^2` for any Hermitian matrix `H`. -/
private lemma norm_sq_hermitian_add_I_smul_one {ι : Type*} [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : Hᴴ = H) (i j : ι) :
    ‖(H + Complex.I • (1 : Matrix ι ι ℂ)) i j‖ ^ 2 =
      (if i = j then (1 : ℝ) else 0) + ‖H i j‖ ^ 2 := by
  by_cases hij : i = j
  · subst hij
    have him : (H i i).im = 0 := by
      have h := congrFun (congrFun hH i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      have h2 := congrArg Complex.im h
      simp at h2
      linarith
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
      Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, him]
    ring
  · simp [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul, hij]

/-- **Theorem 2 (Mixed-rank two-color Fourier repair)**:
For every prime `q`, the two-color Fourier-coupled unitary `U 2 q` admits a commuting MASA repair
`(D_mix q, G_mix q)` whose transition unitary `K_mix q = (D_mix q)ᴴ * G_mix q` has exact 50/50
mixed row-support distribution `Pr(r = 1) = Pr(r = q^2) = 1/2` and achieves
`repairDist (U 2 q) (D_mix q) (G_mix q) ^ 2 ≤ 1 - (1 - 1 / Real.sqrt q) ^ 2 / 4`. -/
theorem mixed_rank_fourier_repair (q : ℕ) [Fact q.Prime] :
    ∃ D G : Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ,
      Dᴴ * D = 1 ∧ Gᴴ * G = 1 ∧
      pinchOp D * pinchOp G = pinchOp G * pinchOp D ∧
      rowProb (fun i => rowSupport (Dᴴ * G) i = 1) = 1 / 2 ∧
      rowProb (fun i => rowSupport (Dᴴ * G) i = q ^ 2) = 1 / 2 ∧
      repairDist (U 2 q) D G ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by
  refine ⟨D_mix q, G_mix q, D_mix_unitary q, G_mix_unitary q, pinchOp_D_mix_comm_G_mix q, ?_, ?_, ?_⟩
  · rw [D_mix_conjTranspose_mul_G_mix]; exact rowProb_K_mix_one q
  · rw [D_mix_conjTranspose_mul_G_mix]; exact rowProb_K_mix_q_sq q
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_lt.le
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
      have := Real.sqrt_le_sqrt hq_ge1; simpa using this
    have hc0 : 0 ≤ (1 - 1 / Real.sqrt (q : ℝ)) / 2 := by
      have hle : 1 / Real.sqrt (q : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt_ge1 (Real.sqrt_nonneg _)
      linarith
    have hc1 : (1 - 1 / Real.sqrt (q : ℝ)) / 2 ≤ 1 := by
      have hnn : 0 ≤ 1 / Real.sqrt (q : ℝ) := by positivity
      linarith
    have hD_norm_sq : ∀ i j : MultiscaleIdx 2 q,
        ‖D_mix q i j‖ ^ 2 = (1 / 2 : ℝ) * ((if i = j then 1 else 0) + ‖Z_mix q i j‖ ^ 2) := by
      intro i j
      rw [D_mix, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_div, norm_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        norm_sq_one_add_I_smul_hermitian (Z_mix q) (Z_mix_conjTranspose q) i j]
    have hUG_eq : (U 2 q)ᴴ * G_mix q =
        (1 / (Real.sqrt 2 : ℂ)) • ((K_mix q)ᴴ * Z_mix q * K_mix q + Complex.I • 1) := by
      have hU_eq : U 2 q = Z_mix q * K_mix q := by
        rw [Z_mix, Matrix.mul_assoc, K_mix_unitary q, Matrix.mul_one]
      have hUH : (U 2 q)ᴴ = (K_mix q)ᴴ * Z_mix q := by
        rw [hU_eq, Matrix.conjTranspose_mul, Z_mix_conjTranspose]
      have hZsq : Z_mix q * Z_mix q = 1 := by
        have h := Z_mix_unitary q; rwa [Z_mix_conjTranspose] at h
      have hK := K_mix_unitary q
      rw [G_mix, D_mix, hUH]
      have habstr : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Z K : Matrix ι ι ℂ) (c : ℂ),
          Z * Z = 1 → Kᴴ * K = 1 →
          (Kᴴ * Z) * (c • (1 + Complex.I • Z) * K) = c • (Kᴴ * Z * K + Complex.I • 1) := by
        intro ι _ _ Z K c hZZ hKK
        calc (Kᴴ * Z) * (c • (1 + Complex.I • Z) * K)
            = c • ((Kᴴ * Z) * ((1 + Complex.I • Z) * K)) := by
              rw [Matrix.smul_mul, Matrix.mul_smul]
          _ = c • ((Kᴴ * Z) * (K + Complex.I • (Z * K))) := by
              rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
          _ = c • (Kᴴ * Z * K + Complex.I • (Kᴴ * (Z * Z) * K)) := by
              rw [Matrix.mul_add, Matrix.mul_smul]
              simp only [Matrix.mul_assoc]
          _ = c • (Kᴴ * Z * K + Complex.I • 1) := by
              rw [hZZ, Matrix.mul_one, hKK]
      exact habstr (Z_mix q) (K_mix q) (1 / (Real.sqrt 2 : ℂ)) hZsq hK
    have hKZK_herm : ((K_mix q)ᴴ * Z_mix q * K_mix q)ᴴ = (K_mix q)ᴴ * Z_mix q * K_mix q := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Z_mix_conjTranspose, Matrix.mul_assoc]
    have hUG_norm_sq : ∀ i j : MultiscaleIdx 2 q,
        ‖((U 2 q)ᴴ * G_mix q) i j‖ ^ 2 =
          (1 / 2 : ℝ) * ((if i = j then 1 else 0) + ‖((K_mix q)ᴴ * Z_mix q * K_mix q) i j‖ ^ 2) := by
      intro i j
      rw [hUG_eq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_div, norm_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        norm_sq_hermitian_add_I_smul_one ((K_mix q)ᴴ * Z_mix q * K_mix q) hKZK_herm i j]
    have hsym1 : ∀ i j : MultiscaleIdx 2 q, ‖D_mix q i j‖ ^ 2 = ‖D_mix q j i‖ ^ 2 := by
      intro i j
      rw [hD_norm_sq i j, hD_norm_sq j i]
      have hif : (if i = j then (1 : ℝ) else 0) = (if j = i then 1 else 0) := by
        by_cases h : i = j <;> simp [h, eq_comm]
      have h := congrFun (congrFun (Z_mix_conjTranspose q) j) i
      simp only [Matrix.conjTranspose_apply] at h
      rw [hif, ← h, norm_star]
    have hsym2 : ∀ i j : MultiscaleIdx 2 q,
        ‖((U 2 q)ᴴ * G_mix q) i j‖ ^ 2 = ‖((U 2 q)ᴴ * G_mix q) j i‖ ^ 2 := by
      intro i j
      rw [hUG_norm_sq i j, hUG_norm_sq j i]
      have hif : (if i = j then (1 : ℝ) else 0) = (if j = i then 1 else 0) := by
        by_cases h : i = j <;> simp [h, eq_comm]
      have h := congrFun (congrFun hKZK_herm j) i
      simp only [Matrix.conjTranspose_apply] at h
      rw [hif, ← h, norm_star]
    have hquad1 : ∀ v : MultiscaleIdx 2 q → ℝ,
        ((1 - 1 / Real.sqrt (q : ℝ)) / 2) * ∑ i : MultiscaleIdx 2 q, v i ^ 2 ≤
        ∑ i : MultiscaleIdx 2 q, v i * ∑ j : MultiscaleIdx 2 q, ‖D_mix q i j‖ ^ 2 * v j := by
      intro v
      have hsplit :
          ∑ i : MultiscaleIdx 2 q, v i * ∑ j : MultiscaleIdx 2 q, ‖D_mix q i j‖ ^ 2 * v j =
          (1 / 2 : ℝ) * ∑ i : MultiscaleIdx 2 q, v i ^ 2 +
          (1 / 2 : ℝ) * ∑ i : MultiscaleIdx 2 q, ∑ j : MultiscaleIdx 2 q,
            v i * ‖Z_mix q i j‖ ^ 2 * v j := by
        simp_rw [hD_norm_sq, mul_add, add_mul, Finset.sum_add_distrib]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hne; simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have hZ := quad_Z_mix_ge q v
      linarith
    have hquad2 : ∀ v : MultiscaleIdx 2 q → ℝ,
        ((1 - 1 / Real.sqrt (q : ℝ)) / 2) * ∑ i : MultiscaleIdx 2 q, v i ^ 2 ≤
        ∑ i : MultiscaleIdx 2 q, v i *
          ∑ j : MultiscaleIdx 2 q, ‖((U 2 q)ᴴ * G_mix q) i j‖ ^ 2 * v j := by
      intro v
      have hsplit :
          ∑ i : MultiscaleIdx 2 q, v i *
            ∑ j : MultiscaleIdx 2 q, ‖((U 2 q)ᴴ * G_mix q) i j‖ ^ 2 * v j =
          (1 / 2 : ℝ) * ∑ i : MultiscaleIdx 2 q, v i ^ 2 +
          (1 / 2 : ℝ) * ∑ i : MultiscaleIdx 2 q, ∑ j : MultiscaleIdx 2 q,
            v i * ‖((K_mix q)ᴴ * Z_mix q * K_mix q) i j‖ ^ 2 * v j := by
        simp_rw [hUG_norm_sq, mul_add, add_mul, Finset.sum_add_distrib]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hne; simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have hKZ := quad_KZ_mix_ge q v
      linarith
    have hrep := repairDist_sq_le_of_quad_ge (U 2 q) (D_mix q) (G_mix q)
      (U_unitary 2 q (by omega)) (D_mix_unitary q) (G_mix_unitary q)
      hc0 hc1 hsym1 hquad1 hsym2 hquad2
    have hsq : ((1 - 1 / Real.sqrt (q : ℝ)) / 2) ^ 2 = (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by ring
    rwa [hsq] at hrep

/-- **Theorem 3 (Sharp two-color `q^2` rank-compensation threshold)**:
There exists an absolute constant `A > 0` such that for every prime `q`:
(a) (Necessity) For every commuting MASA repair `(D, G)` of `U 2 q` with `0 < t ≤ 1/1000`,
    `1 / √q ≤ t^5`, `repairDist (U 2 q) D G ^ 2 ≤ 3/4 + t`, and every integer `1 ≤ L`,
    setting `s = Pr(r ≤ 1)` and `h = Pr(r > L)` for `K = Dᴴ * G`:
      `s * (1 / 2 - h) ≤ A * t + 1 / √q + 4 * √L / q`.
(b) (Sharpness at `L = q^2`) There exists a commuting MASA repair `(D, G)` of `U 2 q`
    (for every prime `q`, with no `t` restriction) achieving exact `Pr(r = 1) = Pr(r = q^2) = 1/2`
    and `repairDist (U 2 q) D G ^ 2 ≤ 1 - (1 - 1 / √q)^2 / 4`. -/
theorem sharp_two_color_rank_compensation :
    ∃ A : ℝ, 0 < A ∧
      ∀ (q : ℕ) [Fact q.Prime],
        (∀ (D G : Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ) {t : ℝ} {L : ℕ},
          Dᴴ * D = 1 → Gᴴ * G = 1 →
          pinchOp D * pinchOp G = pinchOp G * pinchOp D →
          0 < t → t ≤ 1 / 1000 →
          1 / Real.sqrt (q : ℝ) ≤ t ^ 5 →
          repairDist (U 2 q) D G ^ 2 ≤ 3 / 4 + t →
          1 ≤ L →
          let K := Dᴴ * G
          let s : ℝ := rowProb (fun i => rowSupport K i ≤ 1)
          let h : ℝ := rowProb (fun i => L < rowSupport K i)
          s * (1 / 2 - h) ≤
            A * t + 1 / Real.sqrt (q : ℝ) + 4 * Real.sqrt (L : ℝ) / (q : ℝ)) ∧
        (∃ D G : Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ,
          Dᴴ * D = 1 ∧ Gᴴ * G = 1 ∧
          pinchOp D * pinchOp G = pinchOp G * pinchOp D ∧
          rowProb (fun i => rowSupport (Dᴴ * G) i = 1) = 1 / 2 ∧
          rowProb (fun i => rowSupport (Dᴴ * G) i = q ^ 2) = 1 / 2 ∧
          repairDist (U 2 q) D G ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4) := by
  rcases two_cut_rank_transport with ⟨A, hA_pos, htrans⟩
  refine ⟨A, hA_pos, fun q _ => ⟨?_, mixed_rank_fourier_repair q⟩⟩
  intro D G t L hD hG hcomm ht0 ht1 hqt hdist hL
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hU_unit := U_unitary 2 q (by omega)
  have hcol_l1 : ∀ j : MultiscaleIdx 2 q,
      ∑ i : MultiscaleIdx 2 q, ‖U 2 q i j‖ ≤
        Real.sqrt (Fintype.card (MultiscaleIdx 2 q) : ℝ) * t ^ 5 := by
    intro j
    calc ∑ i : MultiscaleIdx 2 q, ‖U 2 q i j‖
        ≤ Real.sqrt (Fintype.card (MultiscaleIdx 2 q) : ℝ) * (1 / Real.sqrt (q : ℝ)) :=
          sum_norm_col_U_le 2 q (by omega) j
      _ ≤ Real.sqrt (Fintype.card (MultiscaleIdx 2 q) : ℝ) * t ^ 5 :=
          mul_le_mul_of_nonneg_left hqt (Real.sqrt_nonneg _)
  have hcolor : ∀ (a : Fin 2) (j : MultiscaleIdx 2 q),
      ∑ i ∈ Finset.univ.filter (fun i : MultiscaleIdx 2 q => i.1 = a), ‖U 2 q i j‖ ^ 2 =
        1 / (2 : ℝ) := by
    intro a j
    simpa [Fintype.card_fin] using color_balanced_U 2 q a j
  have hsep : ∀ (i k j : MultiscaleIdx 2 q),
      (i.1 : ℕ) + 0 < (k.1 : ℕ) →
      (∑ l : MultiscaleIdx 2 q, ‖U 2 q i l‖) * ‖U 2 q k j‖ ≤ 1 / (q : ℝ) := by
    intro i k j hik
    exact directed_separation_U 2 q (by omega) i k j (by simpa using hik)
  have hmain := htrans (U 2 q) D G hU_unit hD hG hcomm ht0 ht1 hdist
    (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (q : ℝ)) hqt
    (centered_mixing_U 2 q (by omega)) hcol_l1
    (m := 2) (by omega) Prod.fst 0 (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    hcolor hsep (R := 1) (L := L) le_rfl hL
  dsimp only at hmain ⊢
  set K := Dᴴ * G
  set s : ℝ := rowProb (fun i => rowSupport K i ≤ 1)
  set h : ℝ := rowProb (fun i => L < rowSupport K i)
  -- Every row of unitary K has rowSupport ≥ 1
  have hK_unit : Kᴴ * K = 1 := by
    dsimp [K]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc D, mul_eq_one_comm.mp hD, Matrix.one_mul, hG]
  have hKKH : K * Kᴴ = 1 := mul_eq_one_comm.mp hK_unit
  have hsupp_pos : ∀ i : MultiscaleIdx 2 q, 1 ≤ rowSupport K i := by
    intro i
    by_contra hlt
    push_neg at hlt
    have h0 : rowSupport K i = 0 := Nat.lt_one_iff.mp hlt
    have hemp : Finset.univ.filter (fun j : MultiscaleIdx 2 q => K i j ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp h0
    have hrow0 : ∀ j, K i j = 0 := by
      intro j; by_contra hne
      have hmem : j ∈ Finset.univ.filter (fun j : MultiscaleIdx 2 q => K i j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hemp] at hmem; exact Finset.notMem_empty j hmem
    have h1 := congrFun (congrFun hKKH i) i
    simp [Matrix.mul_apply, hrow0] at h1
  -- Evaluate nearExp = (1 / 2) * s
  have hnear :
      rowExpect (fun i : MultiscaleIdx 2 q =>
        if rowSupport K i ≤ 1 then
          min (1 : ℝ) (((2 * 0 + 1 : ℕ) : ℝ) * (rowSupport K i : ℝ) / ((2 : ℕ) : ℝ))
        else 0) = (1 / 2 : ℝ) * s := by
    have hterm : ∀ i : MultiscaleIdx 2 q,
        (if rowSupport K i ≤ 1 then
          min (1 : ℝ) (((2 * 0 + 1 : ℕ) : ℝ) * (rowSupport K i : ℝ) / ((2 : ℕ) : ℝ))
        else 0) = if rowSupport K i ≤ 1 then (1 / 2 : ℝ) else 0 := by
      intro i
      by_cases hle : rowSupport K i ≤ 1
      · have heq : rowSupport K i = 1 := le_antisymm hle (hsupp_pos i)
        rw [if_pos hle, if_pos hle, heq]; norm_num
      · rw [if_neg hle, if_neg hle]
    simp_rw [hterm]
    dsimp only [s, rowExpect, rowProb]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Bounds on s and h in [0, 1]
  have hprob_bounds : ∀ (P : MultiscaleIdx 2 q → Prop) [DecidablePred P],
      0 ≤ rowProb P ∧ rowProb P ≤ 1 := by
    intro P _
    have hN : (0 : ℝ) < (Fintype.card (MultiscaleIdx 2 q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [rowProb]
    constructor
    · positivity
    · rw [div_le_one hN]
      exact_mod_cast Finset.card_filter_le Finset.univ P
  rcases hprob_bounds (fun i => rowSupport K i ≤ 1) with ⟨hs0, hs1⟩
  rcases hprob_bounds (fun i => L < rowSupport K i) with ⟨hh0, hh1⟩
  have hsqrt_prod_le : Real.sqrt (s * (1 - s) * h * (1 - h)) ≤ 1 := by
    have h1 : s * (1 - s) * h * (1 - h) ≤ 1 := by
      have ha : s * (1 - s) ≤ 1 := by nlinarith
      have hb : h * (1 - h) ≤ 1 := by nlinarith
      have hha : 0 ≤ s * (1 - s) := by nlinarith
      have hhb : 0 ≤ h * (1 - h) := by nlinarith
      have hmul : s * (1 - s) * (h * (1 - h)) ≤ 1 := by nlinarith
      linarith
    calc Real.sqrt (s * (1 - s) * h * (1 - h))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  have hterm_rho : (1 / Real.sqrt (q : ℝ)) * Real.sqrt (s * (1 - s) * h * (1 - h)) ≤
      1 / Real.sqrt (q : ℝ) := by
    calc (1 / Real.sqrt (q : ℝ)) * Real.sqrt (s * (1 - s) * h * (1 - h))
        ≤ (1 / Real.sqrt (q : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsqrt_prod_le (by positivity)
      _ = 1 / Real.sqrt (q : ℝ) := mul_one _
  have hterm_delta :
      2 * (1 / (q : ℝ)) * Real.sqrt ((1 : ℕ) * (L : ℕ) : ℝ) * (1 - h + s) ≤
      4 * Real.sqrt (L : ℝ) / (q : ℝ) := by
    have hsum_le : 1 - h + s ≤ 2 := by linarith
    have hsqrt1L : Real.sqrt ((1 : ℕ) * (L : ℕ) : ℝ) = Real.sqrt (L : ℝ) := by simp
    rw [hsqrt1L]
    have hnn : 0 ≤ 2 * (1 / (q : ℝ)) * Real.sqrt (L : ℝ) := by positivity
    calc 2 * (1 / (q : ℝ)) * Real.sqrt (L : ℝ) * (1 - h + s)
        ≤ 2 * (1 / (q : ℝ)) * Real.sqrt (L : ℝ) * 2 := mul_le_mul_of_nonneg_left hsum_le hnn
      _ = 4 * Real.sqrt (L : ℝ) / (q : ℝ) := by ring
  rw [hnear] at hmain
  have hsh : s * (1 / 2 - h) = s * (1 - h) - (1 / 2) * s := by ring
  linarith

end HelperMixedFourier
