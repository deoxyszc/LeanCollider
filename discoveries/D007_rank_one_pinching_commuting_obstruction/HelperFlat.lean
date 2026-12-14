import HelperMatch
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace HelperFlat

open scoped BigOperators Matrix

/-! ### Complex & Hilbert-Schmidt helpers -/

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [mul_star_eq_norm_sq, Complex.ofReal_re]

private lemma re_mul_star_comm (a b : ℂ) : (a * star b).re = (b * star a).re := by
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_add_sq_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a * star b).re + ‖b‖ ^ 2 := by
  rw [← re_mul_star_self (a + b), ← re_mul_star_self a, ← re_mul_star_self b]
  simp [Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sub_ofReal_mul_sq (a b : ℂ) (c : ℝ) :
    ‖a - (c : ℂ) * b‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * c * (a * star b).re + c ^ 2 * ‖b‖ ^ 2 := by
  rw [← re_mul_star_self (a - (c : ℂ) * b), ← re_mul_star_self a, ← re_mul_star_self b]
  simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Real Hilbert-Schmidt inner product on complex square matrices. -/
noncomputable def hsRe {α : Type*} [Fintype α] (A B : Matrix α α ℂ) : ℝ :=
  ∑ i, ∑ j, (A i j * star (B i j)).re

/-- Squared Hilbert-Schmidt norm on complex square matrices. -/
noncomputable def hsNormSq {α : Type*} [Fintype α] (A : Matrix α α ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma hsRe_comm {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    hsRe A B = hsRe B A := by
  simp only [hsRe]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact re_mul_star_comm (A i j) (B i j)

lemma hsRe_add_left {α : Type*} [Fintype α] (A B C : Matrix α α ℂ) :
    hsRe (A + B) C = hsRe A C + hsRe B C := by
  simp only [hsRe, Matrix.add_apply, add_mul, Complex.add_re, Finset.sum_add_distrib]

lemma hsNormSq_nonneg {α : Type*} [Fintype α] (A : Matrix α α ℂ) :
    0 ≤ hsNormSq A := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsNormSq_add {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    hsNormSq (A + B) = hsNormSq A + 2 * hsRe A B + hsNormSq B := by
  simp only [hsNormSq, hsRe, Matrix.add_apply, norm_add_sq_complex, Finset.sum_add_distrib,
    ← Finset.mul_sum]

lemma hsNormSq_sub_smul {α : Type*} [Fintype α] (A B : Matrix α α ℂ) (c : ℝ) :
    hsNormSq (A - (c : ℂ) • B) =
      hsNormSq A - 2 * c * hsRe A B + c ^ 2 * hsNormSq B := by
  simp only [hsNormSq, hsRe, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    norm_sub_ofReal_mul_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma hsRe_eq_trace_mul_conjTranspose {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    hsRe A B = (Matrix.trace (A * Bᴴ)).re := by
  simp only [hsRe, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]

lemma hsRe_one {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    hsRe A 1 = (Matrix.trace A).re := by
  rw [hsRe_eq_trace_mul_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_one]

lemma hsNormSq_one {α : Type*} [Fintype α] [DecidableEq α] :
    hsNormSq (1 : Matrix α α ℂ) = (Fintype.card α : ℝ) := by
  simp only [hsNormSq, Matrix.one_apply]
  have hrow : ∀ i : α, ∑ j : α, ‖(if i = j then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp [hrow]

/-! ### Unitary matrix doubly stochastic properties -/

lemma unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : Mᴴ * M = 1) : M * Mᴴ = 1 :=
  mul_eq_one_comm.mp hM

lemma unitary_row_norm_sq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : Mᴴ * M = 1) (i : α) :
    ∑ j, ‖M i j‖ ^ 2 = 1 := by
  have hR : M * Mᴴ = 1 := unitary_mul_conjTranspose hM
  have hdiag : ((M * Mᴴ) i i).re = ((1 : Matrix α α ℂ) i i).re := by rw [hR]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum, re_mul_star_self] at hdiag
  exact hdiag

lemma unitary_col_norm_sq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : Mᴴ * M = 1) (j : α) :
    ∑ i, ‖M i j‖ ^ 2 = 1 := by
  have hdiag : ((Mᴴ * M) j j).re = ((1 : Matrix α α ℂ) j j).re := by rw [hM]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum] at hdiag
  have hterm : ∀ i : α, (star (M i j) * M i j).re = ‖M i j‖ ^ 2 := fun i => by
    rw [mul_comm, re_mul_star_self]
  simp only [hterm] at hdiag
  exact hdiag

lemma unitary_hsNormSq {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : Mᴴ * M = 1) :
    hsNormSq M = (Fintype.card α : ℝ) := by
  simp only [hsNormSq, unitary_row_norm_sq_sum hM, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

/-! ### Real HS cross inner-product lower bound -/

/-- If two complex matrices `X, Z` have squared HS norm `n` and real HS inner products
with `1` at least `n * √t` (`t ≥ 0`), then `hsRe X Z ≥ n * (2 * t - 1)`. -/
theorem hsRe_cross_lower_of_hsNormSq {α : Type*} [Fintype α] [DecidableEq α]
    (X Z : Matrix α α ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hX_norm : hsNormSq X = (Fintype.card α : ℝ))
    (hZ_norm : hsNormSq Z = (Fintype.card α : ℝ))
    (hX_tr : (Fintype.card α : ℝ) * Real.sqrt t ≤ hsRe X 1)
    (hZ_tr : (Fintype.card α : ℝ) * Real.sqrt t ≤ hsRe Z 1) :
    (Fintype.card α : ℝ) * (2 * t - 1) ≤ hsRe X Z := by
  set n : ℝ := (Fintype.card α : ℝ)
  set c : ℝ := 2 * Real.sqrt t
  have hc_nonneg : 0 ≤ c := mul_nonneg (by norm_num) (Real.sqrt_nonneg t)
  have hcs : 0 ≤ hsNormSq ((X + Z) - (c : ℂ) • (1 : Matrix α α ℂ)) := hsNormSq_nonneg _
  rw [hsNormSq_sub_smul, hsNormSq_add, hsRe_add_left, hsNormSq_one, hX_norm, hZ_norm] at hcs
  have htr : 2 * (n * Real.sqrt t) ≤ hsRe X 1 + hsRe Z 1 := by linarith
  have hmul : 2 * c * (2 * (n * Real.sqrt t)) ≤ 2 * c * (hsRe X 1 + hsRe Z 1) :=
    mul_le_mul_of_nonneg_left htr (by linarith)
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht
  have h1 : 2 * c * (2 * (n * Real.sqrt t)) = 8 * n * t := by
    simp only [c]
    nlinarith [hsq]
  have h2 : c ^ 2 * n = 4 * n * t := by
    simp only [c]
    nlinarith [hsq]
  linarith

/-! ### Main flat-bridge two-sided obstruction -/

/-- Two-sided flat-bridge obstruction (with upper-bound flatness `‖(Bᴴ * C) i j‖ ≤ 1 / √n`):
for any finite nonempty `n`-th order complex unitary matrices `U, B, C` with `D = Uᴴ * C`,
if `‖(Bᴴ * C) i j‖ ≤ 1 / √n` for all `i, j`, every row of `B` and `D` has 4th-power norm
sum at least `1 - d^2`, and `2 * d^2 < 1`, then
`n * √n * √(1 - 2 * d^2) ≤ ∑ i, ∑ j, ‖U i j‖`. -/
theorem flat_bridge_obstruction_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (U B C : Matrix α α ℂ) (d : ℝ)
    (hU : Uᴴ * U = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (hBC_flat : ∀ i j, ‖(Bᴴ * C) i j‖ ≤ 1 / Real.sqrt (Fintype.card α : ℝ))
    (hB_row4 : ∀ i, 1 - d ^ 2 ≤ ∑ j, ‖B i j‖ ^ 4)
    (hD_row4 : ∀ i, 1 - d ^ 2 ≤ ∑ j, ‖(Uᴴ * C) i j‖ ^ 4)
    (hd : 2 * d ^ 2 < 1) :
    (Fintype.card α : ℝ) * Real.sqrt (Fintype.card α : ℝ) * Real.sqrt (1 - 2 * d ^ 2) ≤
      ∑ i, ∑ j, ‖U i j‖ := by
  set n : ℝ := (Fintype.card α : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set D : Matrix α α ℂ := Uᴴ * C
  have hU_right : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hB_right : B * Bᴴ = 1 := unitary_mul_conjTranspose hB
  have hD : Dᴴ * D = 1 := by
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      Cᴴ * U * (Uᴴ * C) = Cᴴ * (U * Uᴴ) * C := by simp [Matrix.mul_assoc]
      _ = Cᴴ * C := by rw [hU_right, Matrix.mul_one]
      _ = 1 := hC
  have hD_right : D * Dᴴ = 1 := unitary_mul_conjTranspose hD
  -- Step 1: Apply HelperMatch twice to |B|^2 and |D|^2.
  obtain ⟨σ, hσ⟩ := HelperMatch.exists_perm_match_strong
    (fun i j => ‖B i j‖ ^ 2) d
    (fun i j => sq_nonneg _)
    (unitary_row_norm_sq_sum hB)
    (unitary_col_norm_sq_sum hB)
    (fun i => by
      have hi := hB_row4 i
      have hrew : ∀ j, (‖B i j‖ ^ 2) ^ 2 = ‖B i j‖ ^ 4 := fun j => by ring
      simpa only [hrew] using hi)
    hd
  obtain ⟨τ, hτ⟩ := HelperMatch.exists_perm_match_strong
    (fun i j => ‖D i j‖ ^ 2) d
    (fun i j => sq_nonneg _)
    (unitary_row_norm_sq_sum hD)
    (unitary_col_norm_sq_sum hD)
    (fun i => by
      have hi := hD_row4 i
      have hrew : ∀ j, (‖D i j‖ ^ 2) ^ 2 = ‖D i j‖ ^ 4 := fun j => by ring
      simpa only [hrew] using hi)
    hd
  -- Step 2: Phase factors and permuted/phased unitaries X, Y.
  set t : ℝ := (1 + Real.sqrt (1 - 2 * d ^ 2)) / 2
  have ht_nonneg : 0 ≤ t := by
    have : 0 ≤ Real.sqrt (1 - 2 * d ^ 2) := Real.sqrt_nonneg _
    simp only [t]
    linarith
  have hB_pos : ∀ i, 0 < ‖B i (σ i)‖ := fun i => by
    have h1 : (1 : ℝ) / 2 < ‖B i (σ i)‖ ^ 2 := (hσ i).2
    by_contra hle
    have h0 : ‖B i (σ i)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at h1
    norm_num at h1
  have hD_pos : ∀ i, 0 < ‖D i (τ i)‖ := fun i => by
    have h1 : (1 : ℝ) / 2 < ‖D i (τ i)‖ ^ 2 := (hτ i).2
    by_contra hle
    have h0 : ‖D i (τ i)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at h1
    norm_num at h1
  let αB : α → ℂ := fun j => star (B j (σ j)) / (‖B j (σ j)‖ : ℂ)
  let αD : α → ℂ := fun j => star (D j (τ j)) / (‖D j (τ j)‖ : ℂ)
  have hαB_norm : ∀ j, ‖αB j‖ = 1 := fun j => by
    simp only [αB, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (ne_of_gt (hB_pos j))
  have hαD_norm : ∀ j, ‖αD j‖ = 1 := fun j => by
    simp only [αD, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (ne_of_gt (hD_pos j))
  have hαB_mul : ∀ j, αB j * star (αB j) = 1 := fun j => by
    rw [mul_star_eq_norm_sq, hαB_norm j]; norm_num
  have hαD_mul : ∀ j, αD j * star (αD j) = 1 := fun j => by
    rw [mul_star_eq_norm_sq, hαD_norm j]; norm_num
  let X : Matrix α α ℂ := fun i j => B i (σ j) * αB j
  let Y : Matrix α α ℂ := fun i j => D i (τ j) * αD j
  -- Step 3: X and Y are unitary.
  have hX : Xᴴ * X = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [X, star_mul]
    have hpull :
        ∑ i, star (αB j) * star (B i (σ j)) * (B i (σ k) * αB k) =
          (star (αB j) * αB k) * ∑ i, star (B i (σ j)) * B i (σ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpull]
    have hinner : ∑ i, star (B i (σ j)) * B i (σ k) = (Bᴴ * B) (σ j) (σ k) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hinner, hB]
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.one_apply_eq, mul_one]
      rw [mul_comm, hαB_mul j]
    · have hσne : σ j ≠ σ k := fun h => hjk (σ.injective h)
      simp [Matrix.one_apply_ne hjk, Matrix.one_apply_ne hσne]
  have hY : Yᴴ * Y = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Y, star_mul]
    have hpull :
        ∑ i, star (αD j) * star (D i (τ j)) * (D i (τ k) * αD k) =
          (star (αD j) * αD k) * ∑ i, star (D i (τ j)) * D i (τ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpull]
    have hinner : ∑ i, star (D i (τ j)) * D i (τ k) = (Dᴴ * D) (τ j) (τ k) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hinner, hD]
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.one_apply_eq, mul_one]
      rw [mul_comm, hαD_mul j]
    · have hτne : τ j ≠ τ k := fun h => hjk (τ.injective h)
      simp [Matrix.one_apply_ne hjk, Matrix.one_apply_ne hτne]
  -- Step 4: Diagonal real parts of X and Y are at least √t.
  have hX_diag : ∀ i, Real.sqrt t ≤ (X i i).re := fun i => by
    have hge : t ≤ ‖B i (σ i)‖ ^ 2 := HelperMatch.entry_ge_of_two_mul_sub_one_ge (hσ i).1
    have hsqrt : Real.sqrt t ≤ ‖B i (σ i)‖ := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hge
    have hne : (‖B i (σ i)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hB_pos i))
    have hval : X i i = (‖B i (σ i)‖ : ℂ) := by
      simp only [X, αB]
      rw [mul_div_assoc', mul_star_eq_norm_sq]
      push_cast
      field_simp [hne]
    rw [hval, Complex.ofReal_re]
    exact hsqrt
  have hY_diag : ∀ i, Real.sqrt t ≤ (Y i i).re := fun i => by
    have hge : t ≤ ‖D i (τ i)‖ ^ 2 := HelperMatch.entry_ge_of_two_mul_sub_one_ge (hτ i).1
    have hsqrt : Real.sqrt t ≤ ‖D i (τ i)‖ := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hge
    have hne : (‖D i (τ i)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hD_pos i))
    have hval : Y i i = (‖D i (τ i)‖ : ℂ) := by
      simp only [Y, αD]
      rw [mul_div_assoc', mul_star_eq_norm_sq]
      push_cast
      field_simp [hne]
    rw [hval, Complex.ofReal_re]
    exact hsqrt
  -- Step 5: Set Z = U * Y * Uᴴ, verify unitarity and trace lower bounds, get cross inner product.
  let Z : Matrix α α ℂ := U * Y * Uᴴ
  have hZ : Zᴴ * Z = 1 := by
    simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      U * (Yᴴ * Uᴴ) * (U * Y * Uᴴ) = U * Yᴴ * (Uᴴ * U) * Y * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Yᴴ * Y) * Uᴴ := by rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hY, Matrix.mul_one]
      _ = 1 := hU_right
  have hX_tr : n * Real.sqrt t ≤ hsRe X 1 := by
    rw [hsRe_one, Matrix.trace, Complex.re_sum]
    calc
      n * Real.sqrt t = ∑ _i : α, Real.sqrt t := by
        simp [n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : α, (X i i).re := Finset.sum_le_sum fun i _ => hX_diag i
  have hZ_tr : n * Real.sqrt t ≤ hsRe Z 1 := by
    rw [hsRe_one]
    have htrZ : Matrix.trace Z = Matrix.trace Y := by
      simp only [Z]
      rw [Matrix.trace_mul_comm (U * Y) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [htrZ, Matrix.trace, Complex.re_sum]
    calc
      n * Real.sqrt t = ∑ _i : α, Real.sqrt t := by
        simp [n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : α, (Y i i).re := Finset.sum_le_sum fun i _ => hY_diag i
  have hcross : n * (2 * t - 1) ≤ hsRe X Z :=
    hsRe_cross_lower_of_hsNormSq X Z t ht_nonneg
      (unitary_hsNormSq hX) (unitary_hsNormSq hZ) hX_tr hZ_tr
  -- Step 6: F = Xᴴ * U * Y is flat and hsRe X Z = Re tr(F * Uᴴ).
  let F : Matrix α α ℂ := Xᴴ * U * Y
  have hF_flat : ∀ j k, ‖F j k‖ ≤ 1 / Real.sqrt n := by
    intro j k
    have hF_entry : F j k = star (αB j) * αD k * (Bᴴ * C) (σ j) (τ k) := by
      have hBUD : Bᴴ * U * D = Bᴴ * C := by
        simp only [D]
        calc
          Bᴴ * U * (Uᴴ * C) = Bᴴ * (U * Uᴴ) * C := by simp [Matrix.mul_assoc]
          _ = Bᴴ * C := by rw [hU_right, Matrix.mul_one]
      rw [← hBUD]
      simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [X, Y, star_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hF_entry, norm_mul, norm_mul, norm_star, hαB_norm j, hαD_norm k, one_mul, one_mul]
    exact hBC_flat (σ j) (τ k)
  have hcross_eq : hsRe X Z = (Matrix.trace (F * Uᴴ)).re := by
    rw [hsRe_comm, hsRe_eq_trace_mul_conjTranspose, Matrix.trace_mul_comm Z Xᴴ]
    have hmul : Xᴴ * Z = F * Uᴴ := by
      simp only [Z, F, Matrix.mul_assoc]
    rw [hmul]
  -- Step 7: Entrywise upper bound on Re tr(F * Uᴴ).
  have hupper : (Matrix.trace (F * Uᴴ)).re ≤ (1 / Real.sqrt n) * ∑ i, ∑ j, ‖U i j‖ := by
    rw [← hsRe_eq_trace_mul_conjTranspose]
    simp only [hsRe]
    calc
      ∑ i, ∑ j, (F i j * star (U i j)).re
          ≤ ∑ i, ∑ j, (1 / Real.sqrt n) * ‖U i j‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            calc
              (F i j * star (U i j)).re ≤ ‖F i j * star (U i j)‖ := Complex.re_le_norm _
              _ = ‖F i j‖ * ‖U i j‖ := by rw [norm_mul, norm_star]
              _ ≤ (1 / Real.sqrt n) * ‖U i j‖ :=
                mul_le_mul_of_nonneg_right (hF_flat i j) (norm_nonneg _)
      _ = (1 / Real.sqrt n) * ∑ i, ∑ j, ‖U i j‖ := by
            simp only [← Finset.mul_sum]
  -- Step 8: Combine lower and upper bounds.
  have hcomb : n * Real.sqrt (1 - 2 * d ^ 2) ≤ (1 / Real.sqrt n) * ∑ i, ∑ j, ‖U i j‖ := by
    have h2t : 2 * t - 1 = Real.sqrt (1 - 2 * d ^ 2) := by
      simp only [t]; ring
    rw [← h2t]
    linarith [hcross, hcross_eq, hupper]
  have hmul_sqn := mul_le_mul_of_nonneg_left hcomb (le_of_lt hsqn_pos)
  have hcancel : Real.sqrt n * ((1 / Real.sqrt n) * ∑ i, ∑ j, ‖U i j‖) = ∑ i, ∑ j, ‖U i j‖ := by
    field_simp [ne_of_gt hsqn_pos]
  rw [hcancel] at hmul_sqn
  have hlhs : Real.sqrt n * (n * Real.sqrt (1 - 2 * d ^ 2)) =
      n * Real.sqrt n * Real.sqrt (1 - 2 * d ^ 2) := by ring
  linarith

/-- Two-sided flat-bridge obstruction (exact flatness `‖(Bᴴ * C) i j‖ = 1 / √n`). -/
theorem flat_bridge_obstruction {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (U B C : Matrix α α ℂ) (d : ℝ)
    (hU : Uᴴ * U = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (hBC_flat : ∀ i j, ‖(Bᴴ * C) i j‖ = 1 / Real.sqrt (Fintype.card α : ℝ))
    (hB_row4 : ∀ i, 1 - d ^ 2 ≤ ∑ j, ‖B i j‖ ^ 4)
    (hD_row4 : ∀ i, 1 - d ^ 2 ≤ ∑ j, ‖(Uᴴ * C) i j‖ ^ 4)
    (hd : 2 * d ^ 2 < 1) :
    (Fintype.card α : ℝ) * Real.sqrt (Fintype.card α : ℝ) * Real.sqrt (1 - 2 * d ^ 2) ≤
      ∑ i, ∑ j, ‖U i j‖ :=
  flat_bridge_obstruction_le U B C d hU hB hC
    (fun i j => le_of_eq (hBC_flat i j)) hB_row4 hD_row4 hd

end HelperFlat
