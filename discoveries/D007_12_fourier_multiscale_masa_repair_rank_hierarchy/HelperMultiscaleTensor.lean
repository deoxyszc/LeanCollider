import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace HelperMultiscaleTensor

open scoped BigOperators Matrix InnerProductSpace

/-! ### Section 1: Unified MASA Core Definitions -/

/-- Unnormalized squared Frobenius norm `‖X‖_F² = ∑ i j, ‖X i j‖²`. -/
noncomputable def frobNormSq {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖X i j‖ ^ 2

/-- A matrix `P` is a monomial unitary if it is a permutation matrix multiplied on the right
by a diagonal matrix of unit-modulus phases. -/
def IsMonomialUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : Prop :=
  ∃ (σ : Equiv.Perm ι) (φ : ι → ℂ),
    (∀ j : ι, ‖φ j‖ = 1) ∧ ∀ i j : ι, P i j = if i = σ j then φ j else 0

/-- The `i`-th rank-one atom `a_i(k, l) = A k i * conj (A l i)` in Hilbert-Schmidt space
`EuclideanSpace ℂ (ι × ι)`. -/
noncomputable def atom {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i : ι) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι => A p.1 i * star (A p.2 i))

@[simp]
lemma atom_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i k l : ι) :
    atom A i (k, l) = A k i * star (A l i) := rfl

/-- The rank-one pinching / conditional expectation operator `E_A = ∑ i, |a_i⟩⟨a_i|`
as a continuous linear operator on `EuclideanSpace ℂ (ι × ι)`. -/
noncomputable def pinchOp {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  ∑ i : ι, (innerSL ℂ (atom A i)).smulRight (atom A i)

/-- Two-sided Hilbert-Schmidt operator-norm repair distance
`max ‖E_I - E_D‖ ‖E_U - E_G‖`. -/
noncomputable def repairDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U D G : Matrix ι ι ℂ) : ℝ :=
  max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp D‖ ‖pinchOp U - pinchOp G‖

/-- Maximum row support size `max_i #supp(K_{i, ·})`. -/
noncomputable def maxRowSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) : ℕ :=
  Finset.univ.sup fun i : ι => (Finset.univ.filter fun j : ι => K i j ≠ 0).card

lemma pinchOp_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A x = ∑ i : ι, ⟪atom A i, x⟫_ℂ • atom A i := by
  simp [pinchOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) : A * Aᴴ = 1 :=
  mul_eq_one_comm.mp hA

lemma isMonomialUnitary_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : IsMonomialUnitary P) : Pᴴ * P = 1 := by
  obtain ⟨σ, φ, hφ, hPeq⟩ := hP
  ext k l
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ k)]
  · rw [Matrix.conjTranspose_apply, hPeq (σ k) k, hPeq (σ k) l]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, Matrix.one_apply_eq]
      rw [star_mul_eq_norm_sq, hφ k]
      norm_num
    · have hne : σ k ≠ σ l := fun h => hkl (σ.injective h)
      simp [hne, Matrix.one_apply_ne hkl]
  · intro i _ hi
    rw [Matrix.conjTranspose_apply, hPeq i k]
    simp [hi]
  · intro hmem
    exact absurd (Finset.mem_univ (σ k)) hmem

theorem inner_atom_atom {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (i j : ι) :
    ⟪atom A i, atom B j⟫_ℂ = ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (∑ k : ι, star (A k i) * B k j) = (Aᴴ * B) i j := by
    rw [Matrix.mul_apply]; rfl
  have h2 : (∑ l : ι, A l i * star (B l j)) = star ((Aᴴ * B) i j) := by
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, star_sum, star_mul, mul_comm]
  rw [← mul_star_eq_norm_sq, ← h2, ← h1, Finset.sum_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [atom]
  ring

theorem inner_atom_self_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i j : ι) :
    ⟪atom A i, atom A j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_atom_atom, hA]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

lemma norm_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    ‖atom A i‖ = 1 := by
  have hsq : ‖atom A i‖ ^ 2 = 1 := by
    have h := inner_atom_self_eq_ite A hA i i
    simp only [↓reduceIte] at h
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (atom A i), h]
    simp
  nlinarith [norm_nonneg (atom A i)]

lemma pinchOp_apply_atom_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i : ι) :
    pinchOp A (atom A i) = atom A i := by
  rw [pinchOp_apply]
  have hterm : ∀ j : ι, ⟪atom A j, atom A i⟫_ℂ • atom A j =
      if j = i then atom A j else 0 := by
    intro j
    rw [inner_atom_self_eq_ite A hA j i]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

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

end HelperMultiscaleTensor
