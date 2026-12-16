import HelperMultiscaleTensor

/-!
# Fourier Multiscale Repair Upper Bound (`HelperFourierRepair`)

Proves the non-trivial commuting-MASA repair upper bound for the multiscale Fourier-coupled
unitary family `U m q = W m q * H m q` with commuting pair `(B m q, C m q)`:
`repairDist (U m q) (B m q) (C m q) ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4`.
-/

noncomputable section

open scoped Matrix BigOperators InnerProductSpace ComplexOrder
open Matrix Complex HelperMultiscaleTensor

namespace MultiscaleMASARepair

/-! ### Section 1: General Operator-Norm Upper Bound from Overlap Quadratic Form -/

lemma norm_sq_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    ‖pinchOp X z‖ ^ 2 = ∑ i : ι, ‖⟪atom X i, z⟫_ℂ‖ ^ 2 := by
  have hre : ‖pinchOp X z‖ ^ 2 = (⟪pinchOp X z, pinchOp X z⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖pinchOp X z‖ ^ 2 = (((‖pinchOp X z‖ : ℝ) : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre]
  have hsum : ⟪pinchOp X z, pinchOp X z⟫_ℂ =
      ∑ i : ι, ∑ j : ι, star (⟪atom X i, z⟫_ℂ) * ⟪atom X j, z⟫_ℂ * ⟪atom X i, atom X j⟫_ℂ := by
    simp only [pinchOp_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Complex.star_def]; ring
  rw [hsum]
  have hdiag : ∑ i : ι, ∑ j : ι, star (⟪atom X i, z⟫_ℂ) * ⟪atom X j, z⟫_ℂ * ⟪atom X i, atom X j⟫_ℂ =
      ∑ i : ι, ((‖⟪atom X i, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [inner_atom_self_eq_ite X hX i i, if_pos rfl, mul_one, star_mul_eq_norm_sq]
    · intro j _ hji
      rw [inner_atom_self_eq_ite X hX i j, if_neg (Ne.symm hji), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hdiag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

lemma pinchOp_inner_self_adj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪pinchOp X x, y⟫_ℂ = ⟪x, pinchOp X y⟫_ℂ := by
  simp only [pinchOp_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm x (atom X i)]
  ring

lemma pinchOp_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    pinchOp X (pinchOp X z) = pinchOp X z := by
  simp only [pinchOp_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [inner_atom_self_eq_ite X hX i i, if_pos rfl, mul_one]
  · intro j _ hji
    rw [inner_atom_self_eq_ite X hX i j, if_neg (Ne.symm hji), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

lemma norm_sq_sub_pinchOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (z : EuclideanSpace ℂ (ι × ι)) :
    ‖z - pinchOp X z‖ ^ 2 = ‖z‖ ^ 2 - ‖pinchOp X z‖ ^ 2 := by
  have horth : ⟪pinchOp X z, z - pinchOp X z⟫_ℂ = 0 := by
    rw [inner_sub_right, ← pinchOp_inner_self_adj X (pinchOp X z) z, pinchOp_idem X hX z, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (pinchOp X z) (z - pinchOp X z) horth
  have hadd : pinchOp X z + (z - pinchOp X z) = z := add_sub_cancel _ _
  rw [hadd] at hpyth
  linarith

lemma pinchOp_sub_norm_sq_le_of_quad_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsym : ∀ i j : ι, ‖(Xᴴ * Y) i j‖ ^ 2 = ‖(Xᴴ * Y) j i‖ ^ 2)
    (hquad : ∀ v : ι → ℝ,
      c * ∑ i : ι, v i ^ 2 ≤ ∑ i : ι, v i * (∑ j : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v j)) :
    ‖pinchOp X - pinchOp Y‖ ^ 2 ≤ 1 - c ^ 2 := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  suffices hle : ‖pinchOp X - pinchOp Y‖ ≤ Real.sqrt (1 - c ^ 2) by
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [Real.sq_sqrt h1c] at this
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  set P := pinchOp X
  set Q := pinchOp Y
  have hM_sq : ∀ v : ι → ℝ,
      c ^ 2 * ∑ i : ι, v i ^ 2 ≤ ∑ j : ι, (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v i) ^ 2 := by
    intro v
    have hq := hquad v
    have hq' : c * ∑ i : ι, v i ^ 2 ≤ ∑ j : ι, v j * (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v i) := by
      convert hq using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsym i j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ v
      (fun j => ∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v i)
    have hnn : 0 ≤ c * ∑ i : ι, v i ^ 2 :=
      mul_nonneg hc0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hsq : (c * ∑ i : ι, v i ^ 2) ^ 2 ≤
        (∑ i : ι, v i ^ 2) * (∑ j : ι, (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * v i) ^ 2) :=
      (pow_le_pow_left₀ hnn hq' 2).trans hcs
    by_cases hv0 : ∑ i : ι, v i ^ 2 = 0
    · rw [hv0, mul_zero]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    · have hv_pos : 0 < ∑ i : ι, v i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hv0)
      nlinarith
  have hQP : ∀ w : EuclideanSpace ℂ (ι × ι), c ^ 2 * ‖P w‖ ^ 2 ≤ ‖Q (P w)‖ ^ 2 := by
    intro w
    rw [norm_sq_pinchOp Y hY (P w), norm_sq_pinchOp X hX w]
    let a : ι → ℂ := fun i => ⟪atom X i, w⟫_ℂ
    have hinner : ∀ j : ι, ⟪atom Y j, P w⟫_ℂ = ∑ i : ι, ((‖(Xᴴ * Y) i j‖ ^ 2 : ℝ) : ℂ) * a i := by
      intro j
      dsimp [P]
      rw [pinchOp_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, inner_atom_atom]
      have hEntry : (Yᴴ * X) j i = star ((Xᴴ * Y) i j) := by
        have h1 : (Yᴴ * X) = (Xᴴ * Y)ᴴ := by simp [Matrix.conjTranspose_mul]
        rw [h1, Matrix.conjTranspose_apply]
      rw [hEntry, norm_star, mul_comm]
    simp_rw [hinner]
    let vRe : ι → ℝ := fun i => (a i).re
    let vIm : ι → ℝ := fun i => (a i).im
    have hnorm_j : ∀ j : ι,
        ‖∑ i : ι, ((‖(Xᴴ * Y) i j‖ ^ 2 : ℝ) : ℂ) * a i‖ ^ 2 =
        (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * vRe i) ^ 2 +
        (∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * vIm i) ^ 2 := by
      intro j
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (∑ i : ι, ((‖(Xᴴ * Y) i j‖ ^ 2 : ℝ) : ℂ) * a i).re =
          ∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * vRe i := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
      have him : (∑ i : ι, ((‖(Xᴴ * Y) i j‖ ^ 2 : ℝ) : ℂ) * a i).im =
          ∑ i : ι, ‖(Xᴴ * Y) i j‖ ^ 2 * vIm i := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rfl
      rw [hre, him]; ring
    simp_rw [hnorm_j, Finset.sum_add_distrib]
    have ha_sum : ∑ i : ι, ‖a i‖ ^ 2 = (∑ i : ι, vRe i ^ 2) + (∑ i : ι, vIm i ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [vRe, vIm]; ring
    rw [ha_sum, mul_add]
    exact add_le_add (hM_sq vRe) (hM_sq vIm)
  have hPQ : ∀ w : EuclideanSpace ℂ (ι × ι), c ^ 2 * ‖Q w‖ ^ 2 ≤ ‖P (Q w)‖ ^ 2 := by
    intro w
    rw [norm_sq_pinchOp X hX (Q w), norm_sq_pinchOp Y hY w]
    let b : ι → ℂ := fun j => ⟪atom Y j, w⟫_ℂ
    have hinner : ∀ i : ι, ⟪atom X i, Q w⟫_ℂ = ∑ j : ι, ((‖(Xᴴ * Y) j i‖ ^ 2 : ℝ) : ℂ) * b j := by
      intro i
      dsimp [Q]
      rw [pinchOp_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, inner_atom_atom, hsym i j, mul_comm]
    simp_rw [hinner]
    let vRe : ι → ℝ := fun j => (b j).re
    let vIm : ι → ℝ := fun j => (b j).im
    have hnorm_i : ∀ i : ι,
        ‖∑ j : ι, ((‖(Xᴴ * Y) j i‖ ^ 2 : ℝ) : ℂ) * b j‖ ^ 2 =
        (∑ j : ι, ‖(Xᴴ * Y) j i‖ ^ 2 * vRe j) ^ 2 +
        (∑ j : ι, ‖(Xᴴ * Y) j i‖ ^ 2 * vIm j) ^ 2 := by
      intro i
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (∑ j : ι, ((‖(Xᴴ * Y) j i‖ ^ 2 : ℝ) : ℂ) * b j).re =
          ∑ j : ι, ‖(Xᴴ * Y) j i‖ ^ 2 * vRe j := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
      have him : (∑ j : ι, ((‖(Xᴴ * Y) j i‖ ^ 2 : ℝ) : ℂ) * b j).im =
          ∑ j : ι, ‖(Xᴴ * Y) j i‖ ^ 2 * vIm j := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rfl
      rw [hre, him]; ring
    simp_rw [hnorm_i, Finset.sum_add_distrib]
    have hb_sum : ∑ j : ι, ‖b j‖ ^ 2 = (∑ j : ι, vRe j ^ 2) + (∑ j : ι, vIm j ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [vRe, vIm]; ring
    rw [hb_sum, mul_add]
    exact add_le_add (hM_sq vRe) (hM_sq vIm)
  set u := P (z - Q z)
  set v := Q z - P (Q z)
  have hdecomp : (P - Q) z = u - v := by
    simp only [ContinuousLinearMap.sub_apply, u, v, map_sub]; abel
  have horth : ⟪u, -v⟫_ℂ = 0 := by
    rw [inner_neg_right]
    suffices h : ⟪u, v⟫_ℂ = 0 by simp [h]
    dsimp [u, v]
    rw [pinchOp_inner_self_adj X, map_sub (pinchOp X), pinchOp_idem X hX, sub_self,
      inner_zero_right]
  have hpyth : ‖(P - Q) z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (-v) horth
    simp only [← sq, norm_neg] at h
    rw [hdecomp, sub_eq_add_neg, h]
  have hv_le : ‖v‖ ^ 2 ≤ (1 - c ^ 2) * ‖Q z‖ ^ 2 := by
    have h1 := norm_sq_sub_pinchOp X hX (Q z)
    have h2 := hPQ z
    dsimp [v]; nlinarith
  have hu_le : ‖u‖ ^ 2 ≤ (1 - c ^ 2) * ‖z - Q z‖ ^ 2 := by
    set w := z - Q z
    have hQw0 : Q w = 0 := by dsimp [w]; rw [map_sub (pinchOp Y), pinchOp_idem Y hY, sub_self]
    have hPw_orth : ‖u - Q u‖ ^ 2 ≤ (1 - c ^ 2) * ‖u‖ ^ 2 := by
      have h1 := norm_sq_sub_pinchOp Y hY u
      have h2 := hQP w
      nlinarith
    have hu_sq : (‖u‖ ^ 2 : ℝ) = (⟪u - Q u, w⟫_ℂ).re := by
      have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm
      have h2 : ⟪u, u⟫_ℂ = ⟪u - Q u, w⟫_ℂ := by
        rw [inner_sub_left, pinchOp_inner_self_adj Y, hQw0, inner_zero_right, sub_zero]
        dsimp [u, P]
        rw [pinchOp_inner_self_adj X, pinchOp_idem X hX, ← pinchOp_inner_self_adj X]
      have h3 := congrArg Complex.re (h1.trans h2)
      exact (Complex.ofReal_re (‖u‖ ^ 2)).symm.trans h3
    have hcs : ‖u‖ ^ 2 ≤ ‖u - Q u‖ * ‖w‖ := by
      rw [hu_sq]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h4 : ‖u‖ ^ 4 ≤ (1 - c ^ 2) * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      calc ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖u - Q u‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
        _ = ‖u - Q u‖ ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ ((1 - c ^ 2) * ‖u‖ ^ 2) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hPw_orth (sq_nonneg _)
        _ = (1 - c ^ 2) * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by ring
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; simp; positivity
    · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hu0
      nlinarith
  have hsum_sq : ‖(P - Q) z‖ ^ 2 ≤ (Real.sqrt (1 - c ^ 2) * ‖z‖) ^ 2 := by
    have hpyth_z := norm_sq_sub_pinchOp Y hY z
    rw [mul_pow, Real.sq_sqrt h1c]
    nlinarith
  nlinarith [norm_nonneg ((P - Q) z), mul_nonneg (Real.sqrt_nonneg (1 - c ^ 2)) (norm_nonneg z)]

lemma repairDist_sq_le_of_quad_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U B C : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsym1 : ∀ i j : ι, ‖B i j‖ ^ 2 = ‖B j i‖ ^ 2)
    (hquad1 : ∀ v : ι → ℝ, c * ∑ i : ι, v i ^ 2 ≤ ∑ i : ι, v i * (∑ j : ι, ‖B i j‖ ^ 2 * v j))
    (hsym2 : ∀ i j : ι, ‖(Uᴴ * C) i j‖ ^ 2 = ‖(Uᴴ * C) j i‖ ^ 2)
    (hquad2 : ∀ v : ι → ℝ,
      c * ∑ i : ι, v i ^ 2 ≤ ∑ i : ι, v i * (∑ j : ι, ‖(Uᴴ * C) i j‖ ^ 2 * v j)) :
    repairDist U B C ^ 2 ≤ 1 - c ^ 2 := by
  dsimp [repairDist]
  have h1 : ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ^ 2 ≤ 1 - c ^ 2 :=
    pinchOp_sub_norm_sq_le_of_quad_ge (1 : Matrix ι ι ℂ) B (by simp) hB hc0 hc1
      (by simpa using hsym1) (by simpa using hquad1)
  have h2 : ‖pinchOp U - pinchOp C‖ ^ 2 ≤ 1 - c ^ 2 :=
    pinchOp_sub_norm_sq_le_of_quad_ge U C hU hC hc0 hc1 hsym2 hquad2
  rcases le_total ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp U - pinchOp C‖ with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

/-! ### Section 2: First Leg Overlap Symmetry and Quadratic Form -/

lemma norm_sq_B_entry (m q : ℕ) [Fact q.Prime] (a b : Fin m) (x y : BlockIdx m q) :
    ‖B m q (a, x) (b, y)‖ ^ 2 =
      if a = b then (1 / 2 : ℝ) * ((if x = y then 1 else 0) + P_block m q a x y) else 0 := by
  have hsqrt2_sq : ‖((1 / (Real.sqrt 2 : ℝ) : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  dsimp [B]
  rw [norm_mul, mul_pow]
  have h1 : ‖(1 : ℂ) / (Real.sqrt 2 : ℂ)‖ ^ 2 = 1 / 2 := by
    simpa [Complex.ofReal_div, Complex.ofReal_one] using hsqrt2_sq
  rw [h1]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, W, Matrix.one_apply, Prod.mk.injEq, true_and]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have him := W_block_diag_im m q a x
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← norm_sq_W_block_eq_P_block,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, him]
    · simp only [hxy, ↓reduceIte, zero_add, norm_mul, Complex.norm_I, one_mul,
        norm_sq_W_block_eq_P_block]
  · simp only [hab, ↓reduceIte, W, Matrix.one_apply, Prod.mk.injEq, false_and, mul_zero,
      add_zero, norm_zero, sq, mul_zero]

lemma norm_sq_B_symm (m q : ℕ) [Fact q.Prime] (i j : MultiscaleIdx m q) :
    ‖B m q i j‖ ^ 2 = ‖B m q j i‖ ^ 2 := by
  rcases i with ⟨a, x⟩; rcases j with ⟨b, y⟩
  simp only [norm_sq_B_entry]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, P_block_symm m q a x y]
    by_cases hxy : x = y <;> simp [hxy, Ne.symm]
  · simp [hab, Ne.symm hab]

lemma quad_B_ge (m q : ℕ) [Fact q.Prime] (v : MultiscaleIdx m q → ℝ) :
    ((1 - 1 / Real.sqrt (q : ℝ)) / 2) * ∑ i : MultiscaleIdx m q, v i ^ 2 ≤
      ∑ i : MultiscaleIdx m q, v i * (∑ j : MultiscaleIdx m q, ‖B m q i j‖ ^ 2 * v j) := by
  rw [Fintype.sum_prod_type (f := fun i => v i ^ 2),
    Fintype.sum_prod_type (f := fun i => v i * ∑ j : MultiscaleIdx m q, ‖B m q i j‖ ^ 2 * v j),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hrow : ∀ x : BlockIdx m q,
      ∑ j : MultiscaleIdx m q, ‖B m q (a, x) j‖ ^ 2 * v j =
      (1 / 2 : ℝ) * (v (a, x) + ∑ y : BlockIdx m q, P_block m q a x y * v (a, y)) := by
    intro x
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp only [norm_sq_B_entry, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [Ne.symm hyx]
      · intro hmem; exact absurd (Finset.mem_univ x) hmem
    · intro b _ hba
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [norm_sq_B_entry, Ne.symm hba]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  simp_rw [hrow]
  have hq_block := quad_P_block_ge m q a (fun x => v (a, x))
  have hrhs :
      ∑ x : BlockIdx m q,
        v (a, x) * ((1 / 2 : ℝ) * (v (a, x) + ∑ y : BlockIdx m q, P_block m q a x y * v (a, y))) =
      (1 / 2 : ℝ) * (∑ x : BlockIdx m q, v (a, x) ^ 2 +
        ∑ x : BlockIdx m q, v (a, x) * ∑ y : BlockIdx m q, P_block m q a x y * v (a, y)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hrhs]
  have hnn : 0 ≤ ∑ x : BlockIdx m q, v (a, x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ((1 - 1 / Real.sqrt (q : ℝ)) / 2) * ∑ x : BlockIdx m q, v (a, x) ^ 2 =
      (1 / 2 : ℝ) * (∑ x : BlockIdx m q, v (a, x) ^ 2 +
        (-(1 / Real.sqrt (q : ℝ))) * ∑ x : BlockIdx m q, v (a, x) ^ 2) := by ring
  rw [hle]
  have hqb' : -(1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, v (a, x) ^ 2 ≤
      ∑ x : BlockIdx m q, v (a, x) * ∑ y : BlockIdx m q, P_block m q a x y * v (a, y) := by
    simpa [Matrix.mulVec, dotProduct] using hq_block
  exact mul_le_mul_of_nonneg_left (add_le_add_right hqb' _) (by norm_num)

/-! ### Section 3: Schur Test and Hadamard Contraction of Distinct `W_block` Scales -/

lemma schur_quad_re_ge {β : Type*} [Fintype β] (M : Matrix β β ℂ) (R : ℝ)
    (hrow : ∀ x : β, ∑ y : β, ‖M x y‖ ≤ R)
    (hcol : ∀ y : β, ∑ x : β, ‖M x y‖ ≤ R)
    (u : β → ℂ) :
    -(R * ∑ x : β, ‖u x‖ ^ 2) ≤ (∑ x : β, ∑ y : β, M x y * u x * star (u y)).re := by
  have hnorm : ‖∑ x : β, ∑ y : β, M x y * u x * star (u y)‖ ≤ R * ∑ x : β, ‖u x‖ ^ 2 := by
    calc ‖∑ x : β, ∑ y : β, M x y * u x * star (u y)‖
        ≤ ∑ x : β, ‖∑ y : β, M x y * u x * star (u y)‖ := norm_sum_le _ _
      _ ≤ ∑ x : β, ∑ y : β, ‖M x y * u x * star (u y)‖ :=
          Finset.sum_le_sum fun x _ => norm_sum_le _ _
      _ = ∑ x : β, ∑ y : β, ‖M x y‖ * (‖u x‖ * ‖u y‖) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [norm_mul, norm_mul, norm_star]; ring
      _ ≤ ∑ x : β, ∑ y : β, ‖M x y‖ * ((‖u x‖ ^ 2 + ‖u y‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          nlinarith [sq_nonneg (‖u x‖ - ‖u y‖)]
      _ = (1 / 2 : ℝ) * (∑ x : β, (∑ y : β, ‖M x y‖) * ‖u x‖ ^ 2) +
          (1 / 2 : ℝ) * (∑ y : β, (∑ x : β, ‖M x y‖) * ‖u y‖ ^ 2) := by
          have h1 : ∀ x : β, ∑ y : β, ‖M x y‖ * ((‖u x‖ ^ 2 + ‖u y‖ ^ 2) / 2) =
              (1 / 2 : ℝ) * ((∑ y : β, ‖M x y‖) * ‖u x‖ ^ 2) +
              (1 / 2 : ℝ) * (∑ y : β, ‖M x y‖ * ‖u y‖ ^ 2) := by
            intro x
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) * (∑ x : β, R * ‖u x‖ ^ 2) + (1 / 2 : ℝ) * (∑ y : β, R * ‖u y‖ ^ 2) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)) (by norm_num)
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)) (by norm_num)
      _ = R * ∑ x : β, ‖u x‖ ^ 2 := by
          rw [← Finset.mul_sum (a := R)]; ring
  have hre : -‖∑ x : β, ∑ y : β, M x y * u x * star (u y)‖ ≤
      (∑ x : β, ∑ y : β, M x y * u x * star (u y)).re := by
    have := Complex.abs_re_le_norm (∑ x : β, ∑ y : β, M x y * u x * star (u y))
    linarith [neg_abs_le (∑ x : β, ∑ y : β, M x y * u x * star (u y)).re]
  linarith

lemma hadamard_W_block_row_sum_le (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m)
    {a b : Fin m} (hab : a ≠ b) (x : BlockIdx m q) :
    ∑ y : BlockIdx m q, ‖W_block m q a x y * star (W_block m q b x y)‖ ≤ 1 / (q : ℝ) := by
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).one_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlt_or_gt : a.val < b.val ∨ b.val < a.val := by
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact Or.inl h
    · exact absurd (Fin.ext h) hab
    · exact Or.inr h
  rcases hlt_or_gt with hlt | hgt
  · calc ∑ y : BlockIdx m q, ‖W_block m q a x y * star (W_block m q b x y)‖
        = ∑ y : BlockIdx m q, ‖W_block m q a x y‖ * ‖W_block m q b x y‖ := by
          refine Finset.sum_congr rfl fun y _ => by rw [norm_mul, norm_star]
      _ ≤ ∑ y : BlockIdx m q, ‖W_block m q a x y‖ * (1 / (q : ℝ) ^ (2 * m - 1 + b.val)) := by
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (norm_W_block_le m q hm b x y) (norm_nonneg _)
      _ = (∑ y : BlockIdx m q, ‖W_block m q a x y‖) * (1 / (q : ℝ) ^ (2 * m - 1 + b.val)) := by
          rw [← Finset.sum_mul]
      _ = (q : ℝ) ^ (2 * m - 1 + a.val) / (q : ℝ) ^ (2 * m - 1 + b.val) := by
          rw [sum_norm_row_W_block m q hm a x]; ring
      _ = 1 / (q : ℝ) ^ (b.val - a.val) := by
          have hexp : 2 * m - 1 + b.val = (2 * m - 1 + a.val) + (b.val - a.val) := by omega
          rw [hexp, pow_add _ (2 * m - 1 + a.val), div_mul_eq_div_div,
            div_self (pow_ne_zero _ hq_pos.ne')]
      _ ≤ 1 / (q : ℝ) := by
          refine one_div_le_one_div_of_le hq_pos ?_
          have hba1 : 1 ≤ b.val - a.val := by omega
          calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (q : ℝ) ^ (b.val - a.val) := pow_le_pow_right₀ hq_ge1 hba1
  · calc ∑ y : BlockIdx m q, ‖W_block m q a x y * star (W_block m q b x y)‖
        = ∑ y : BlockIdx m q, ‖W_block m q a x y‖ * ‖W_block m q b x y‖ := by
          refine Finset.sum_congr rfl fun y _ => by rw [norm_mul, norm_star]
      _ ≤ ∑ y : BlockIdx m q, (1 / (q : ℝ) ^ (2 * m - 1 + a.val)) * ‖W_block m q b x y‖ := by
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (norm_W_block_le m q hm a x y) (norm_nonneg _)
      _ = (1 / (q : ℝ) ^ (2 * m - 1 + a.val)) * ∑ y : BlockIdx m q, ‖W_block m q b x y‖ := by
          rw [← Finset.mul_sum]
      _ = (q : ℝ) ^ (2 * m - 1 + b.val) / (q : ℝ) ^ (2 * m - 1 + a.val) := by
          rw [sum_norm_row_W_block m q hm b x]; ring
      _ = 1 / (q : ℝ) ^ (a.val - b.val) := by
          have hexp : 2 * m - 1 + a.val = (2 * m - 1 + b.val) + (a.val - b.val) := by omega
          rw [hexp, pow_add _ (2 * m - 1 + b.val), div_mul_eq_div_div,
            div_self (pow_ne_zero _ hq_pos.ne')]
      _ ≤ 1 / (q : ℝ) := by
          refine one_div_le_one_div_of_le hq_pos ?_
          have hab1 : 1 ≤ a.val - b.val := by omega
          calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (q : ℝ) ^ (a.val - b.val) := pow_le_pow_right₀ hq_ge1 hab1

lemma hadamard_W_block_col_sum_le (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m)
    {a b : Fin m} (hab : a ≠ b) (y : BlockIdx m q) :
    ∑ x : BlockIdx m q, ‖W_block m q a x y * star (W_block m q b x y)‖ ≤ 1 / (q : ℝ) := by
  have hsym : ∀ x : BlockIdx m q,
      ‖W_block m q a x y * star (W_block m q b x y)‖ =
      ‖W_block m q a y x * star (W_block m q b y x)‖ := by
    intro x
    have ha := congr_fun (congr_fun (W_block_conjTranspose m q a) x) y
    have hb := congr_fun (congr_fun (W_block_conjTranspose m q b) x) y
    rw [Matrix.conjTranspose_apply] at ha hb
    rw [← ha, ← hb, norm_mul, norm_mul, norm_star, norm_star, norm_star]
  simp_rw [hsym]
  exact hadamard_W_block_row_sum_le m q hm hab y

/-! ### Section 4: Second Leg `‖pinchOp (U m q) - pinchOp (C m q)‖²` via Fourier Parseval -/

def K_entry (m q : ℕ) [Fact q.Prime] (a : Fin m) (x y : BlockIdx m q) : ℂ :=
  ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * (W_block m q a x y + if x = y then Complex.I else 0)

lemma UC_overlap_entry (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m)
    (b b' : Fin m) (x y : BlockIdx m q) :
    ((U m q)ᴴ * C m q) (b, x) (b', y) =
      ((1 / (m : ℝ) : ℝ) : ℂ) *
        ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
          K_entry m q a x y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hWB : (W m q)ᴴ * B m q =
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) •
        (W m q + Complex.I • (1 : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ)) := by
    rw [W_conjTranspose]
    dsimp [B]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, W_mul_W]
  have hUC : (U m q)ᴴ * C m q = ((H m q)ᴴ * ((W m q)ᴴ * B m q)) * H m q := by
    dsimp [U, C]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hUC, hWB, Matrix.mul_apply, Fintype.sum_prod_type]
  have houter : ∀ c : Fin m,
      ∑ z : BlockIdx m q,
        ((H m q)ᴴ * (((1 : ℂ) / (Real.sqrt 2 : ℂ)) •
          (W m q + Complex.I • (1 : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ)))) (b, x) (c, z) *
          H m q (c, z) (b', y) =
      star (fourierEntry m c b) * K_entry m q c x y * fourierEntry m c b' := by
    intro c
    rw [Finset.sum_eq_single y]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single x]
        · simp only [Matrix.conjTranspose_apply, H, ↓reduceIte, Matrix.smul_apply, Matrix.add_apply,
            Matrix.one_apply, W, Prod.mk.injEq, true_and, smul_eq_mul, K_entry]
          by_cases hxy : x = y <;> simp [hxy]
        · intro z _ hzx
          simp [Matrix.conjTranspose_apply, H, hzx]
        · intro hmem; exact absurd (Finset.mem_univ x) hmem
      · intro a _ hac
        refine Finset.sum_eq_zero fun z _ => ?_
        simp [Matrix.smul_apply, Matrix.add_apply, W, hac]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    · intro z _ hzy
      simp [H, hzy]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  simp_rw [houter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp [fourierEntry]
  have hstar_fe : (starRingEnd ℂ) (fourierPhase m ((a.val : ℤ) * (b.val : ℤ)) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) =
      fourierPhase m (-((a.val : ℤ) * (b.val : ℤ))) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def, star_fourierPhase]
  rw [hstar_fe]
  have hprod_sqrt : ((1 : ℂ) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
      ((1 : ℂ) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hm_pos.le]
  have hphase : fourierPhase m (-((a.val : ℤ) * (b.val : ℤ))) *
      fourierPhase m ((a.val : ℤ) * (b'.val : ℤ)) =
      fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) := by
    rw [← fourierPhase_add]
    congr 1; ring
  calc fourierPhase m (-((a.val : ℤ) * (b.val : ℤ))) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ) *
        K_entry m q a x y *
        (fourierPhase m ((a.val : ℤ) * (b'.val : ℤ)) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ))
      = (((1 : ℂ) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
          ((1 : ℂ) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ))) *
        (fourierPhase m (-((a.val : ℤ) * (b.val : ℤ))) *
          fourierPhase m ((a.val : ℤ) * (b'.val : ℤ))) * K_entry m q a x y := by ring
    _ = ((1 / (m : ℝ) : ℝ) : ℂ) *
        (fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) * K_entry m q a x y) := by
        rw [hprod_sqrt, hphase]; ring

lemma norm_sq_UC_symm (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m)
    (i j : MultiscaleIdx m q) :
    ‖((U m q)ᴴ * C m q) i j‖ ^ 2 = ‖((U m q)ᴴ * C m q) j i‖ ^ 2 := by
  rcases i with ⟨b, x⟩
  rcases j with ⟨b', y⟩
  rw [UC_overlap_entry m q hm b b' x y, UC_overlap_entry m q hm b' b y x]
  by_cases hxy : x = y
  · subst hxy
    by_cases hbb : b = b'
    · subst hbb; rfl
    · have hzero : ∀ d : ℤ, d ≠ 0 → |d| < (m : ℤ) →
          ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * d) = 0 := by
        intro d hd0 hdlt
        have h := sum_fourierPhase_fin hm hdlt
        rw [if_neg hd0] at h
        exact h
      have hd1_ne : (b'.val : ℤ) - (b.val : ℤ) ≠ 0 := by
        intro h; exact hbb (Fin.ext (by omega))
      have hd1_lt : |(b'.val : ℤ) - (b.val : ℤ)| < (m : ℤ) := by
        have hb1 := b.isLt; have hb2 := b'.isLt
        rw [abs_lt]; constructor <;> omega
      have hd2_ne : (b.val : ℤ) - (b'.val : ℤ) ≠ 0 := by
        intro h; exact hbb (Fin.ext (by omega))
      have hd2_lt : |(b.val : ℤ) - (b'.val : ℤ)| < (m : ℤ) := by
        have hb1 := b.isLt; have hb2 := b'.isLt
        rw [abs_lt]; constructor <;> omega
      have hdrop : ∀ d : ℤ, d ≠ 0 → |d| < (m : ℤ) →
          ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * d) * K_entry m q a x x =
          ((1 : ℂ) / (Real.sqrt 2 : ℂ)) *
            ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * d) * W_block m q a x x := by
        intro d hd0 hdlt
        have h1 : ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * d) * K_entry m q a x x =
            ((1 : ℂ) / (Real.sqrt 2 : ℂ)) *
              ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * d) * W_block m q a x x +
            (((1 : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.I) *
              ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * d) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [K_entry, ↓reduceIte]; ring
        rw [h1, hzero d hd0 hdlt, mul_zero, add_zero]
      rw [hdrop _ hd1_ne hd1_lt, hdrop _ hd2_ne hd2_lt]
      have hconj : star (∑ a : Fin m, fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
            W_block m q a x x) =
          ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * ((b.val : ℤ) - (b'.val : ℤ))) *
            W_block m q a x x := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [star_mul, star_fourierPhase, mul_comm]
        have hh := congr_fun (congr_fun (W_block_conjTranspose m q a) x) x
        rw [Matrix.conjTranspose_apply] at hh
        rw [hh]
        congr 2; ring
      rw [← hconj]
      simp only [norm_mul, norm_star]
  · have hconj : star (∑ a : Fin m, fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
          K_entry m q a x y) =
        ∑ a : Fin m, fourierPhase m ((a.val : ℤ) * ((b.val : ℤ) - (b'.val : ℤ))) *
          K_entry m q a y x := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul, star_fourierPhase, mul_comm]
      have hK_conj : star (K_entry m q a x y) = K_entry m q a y x := by
        dsimp [K_entry]
        simp only [hxy, Ne.symm hxy, ↓reduceIte, add_zero]
        rw [map_mul]
        have hh := congr_fun (congr_fun (W_block_conjTranspose m q a) y) x
        rw [Matrix.conjTranspose_apply, Complex.star_def] at hh
        rw [hh]
        congr 1
        simp [Complex.star_def]
      rw [hK_conj]
      congr 2; ring
    rw [← hconj]
    simp only [norm_mul, norm_star]

/-- Modular subtraction on `Fin m` for `1 ≤ m`. -/
def finSub (m : ℕ) (hm : 1 ≤ m) (a k : Fin m) : Fin m :=
  ⟨(a.val + m - k.val) % m, Nat.mod_lt _ hm⟩

/-- Modular addition on `Fin m` for `1 ≤ m`. -/
def finAdd (m : ℕ) (hm : 1 ≤ m) (a k : Fin m) : Fin m :=
  ⟨(a.val + k.val) % m, Nat.mod_lt _ hm⟩

lemma finSub_add_cancel (m : ℕ) (hm : 1 ≤ m) (a k : Fin m) :
    finAdd m hm (finSub m hm a k) k = a := by
  ext
  dsimp [finAdd, finSub]
  have ha := a.isLt; have hk := k.isLt
  have h1 : ((a.val + m - k.val) % m + k.val) % m = (a.val + m - k.val + k.val) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma finAdd_sub_cancel (m : ℕ) (hm : 1 ≤ m) (a k : Fin m) :
    finSub m hm (finAdd m hm a k) k = a := by
  ext
  dsimp [finAdd, finSub]
  have ha := a.isLt; have hk := k.isLt
  have hmod : (a.val + k.val) % m = if a.val + k.val < m then a.val + k.val else a.val + k.val - m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  split_ifs with h
  · have : a.val + k.val + m - k.val = a.val + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have : a.val + k.val - m + m - k.val = a.val := by omega
    rw [this, Nat.mod_eq_of_lt ha]

lemma finSub_eq_self_iff (m : ℕ) (hm : 1 ≤ m) (a k : Fin m) :
    finSub m hm a k = a ↔ k.val = 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp [finSub] at hv
    have ha := a.isLt; have hk := k.isLt
    by_cases hka : k.val ≤ a.val
    · have : (a.val + m - k.val) % m = a.val - k.val := by
        have h1 : a.val + m - k.val = (a.val - k.val) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (a.val + m - k.val) % m = a.val + m - k.val := Nat.mod_eq_of_lt (by omega)
      omega
  · intro hk
    ext
    dsimp [finSub]
    rw [hk, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

lemma finSub_int_mod (m : ℕ) (hm : 1 ≤ m) (a a' : Fin m) :
    ((a.val : ℤ) - (a'.val : ℤ)) % (m : ℤ) = ((finSub m hm a a').val : ℤ) % (m : ℤ) := by
  dsimp [finSub]
  have ha := a.isLt; have ha' := a'.isLt
  have hnat : ((a.val + m - a'.val : ℕ) : ℤ) = (a.val : ℤ) + (m : ℤ) - (a'.val : ℤ) := by omega
  rw [hnat, Int.emod_emod]
  have : (a.val : ℤ) + (m : ℤ) - (a'.val : ℤ) = ((a.val : ℤ) - (a'.val : ℤ)) + (m : ℤ) := by ring
  rw [this, Int.add_emod_right]

lemma quad_UC_ge (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (v : MultiscaleIdx m q → ℝ) :
    ((1 - 1 / Real.sqrt (q : ℝ)) / 2) * ∑ i : MultiscaleIdx m q, v i ^ 2 ≤
      ∑ i : MultiscaleIdx m q, v i * (∑ j : MultiscaleIdx m q, ‖((U m q)ᴴ * C m q) i j‖ ^ 2 * v j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have h1q_le_sqrt : 1 / (q : ℝ) ≤ 1 / Real.sqrt (q : ℝ) := by
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hq_pos) ?_
    calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
  -- Unitary DFT of `v(·, x)` in the `Fin m` coordinate
  let vhat : Fin m → BlockIdx m q → ℂ := fun k x =>
    ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      ∑ b : Fin m, fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) * (v (b, x) : ℂ)
  -- Parseval identity: `∑ k, ∑ x, ‖vhat k x‖² = ∑ i, v i ^ 2`
  have hparseval : ∑ k : Fin m, ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 =
      ∑ i : MultiscaleIdx m q, v i ^ 2 := by
    have hprod : ∑ i : MultiscaleIdx m q, v i ^ 2 = ∑ b : Fin m, ∑ x : BlockIdx m q, v (b, x) ^ 2 :=
      Fintype.sum_prod_type (fun i : Fin m × BlockIdx m q => v i ^ 2)
    rw [hprod, Finset.sum_comm (f := fun k x => ‖vhat k x‖ ^ 2),
      Finset.sum_comm (f := fun b x => v (b, x) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hparseval_x : ∑ k : Fin m, ‖vhat k x‖ ^ 2 = ∑ b : Fin m, v (b, x) ^ 2 := by
      have hre_eq : ((∑ k : Fin m, ‖vhat k x‖ ^ 2 : ℝ) : ℂ) = ((∑ b : Fin m, v (b, x) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_sum]
        have hterm : ∀ k : Fin m, ((‖vhat k x‖ ^ 2 : ℝ) : ℂ) =
            ((1 / (m : ℝ) : ℝ) : ℂ) *
              ∑ b : Fin m, ∑ b' : Fin m,
                fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                  ((v (b, x) : ℂ) * (v (b', x) : ℂ)) := by
          intro k
          have h1 : ((‖vhat k x‖ ^ 2 : ℝ) : ℂ) = vhat k x * star (vhat k x) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h1]
          dsimp [vhat]
          rw [map_mul, map_sum, Complex.conj_ofReal]
          have hsqrt2 : ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) =
              ((1 / (m : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]
            congr 1
            rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hm_pos.le]
          calc ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                (∑ b : Fin m, fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                  ∑ b' : Fin m, (starRingEnd ℂ) (fourierPhase m (-((k.val : ℤ) * (b'.val : ℤ))) * (v (b', x) : ℂ)))
              = (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
                ((∑ b : Fin m, fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                  (∑ b' : Fin m, (starRingEnd ℂ) (fourierPhase m (-((k.val : ℤ) * (b'.val : ℤ))) * (v (b', x) : ℂ)))) := by ring
            _ = ((1 / (m : ℝ) : ℝ) : ℂ) *
                ∑ b : Fin m, ∑ b' : Fin m,
                  fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                    ((v (b, x) : ℂ) * (v (b', x) : ℂ)) := by
                rw [hsqrt2, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b' _ => ?_
                rw [map_mul, ← Complex.star_def, star_fourierPhase, neg_neg, Complex.star_def, Complex.conj_ofReal]
                have hph : fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) *
                    fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) =
                    fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) := by
                  rw [← fourierPhase_add]; congr 1; ring
                calc fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) * (v (b, x) : ℂ) *
                      (fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) * (v (b', x) : ℂ))
                    = (fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) *
                        fourierPhase m ((k.val : ℤ) * (b'.val : ℤ))) *
                      ((v (b, x) : ℂ) * (v (b', x) : ℂ)) := by ring
                  _ = fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                      ((v (b, x) : ℂ) * (v (b', x) : ℂ)) := by rw [hph]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hswap : ∑ b : Fin m, ∑ k : Fin m, ∑ b' : Fin m,
              fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                ((v (b, x) : ℂ) * (v (b', x) : ℂ)) =
            ∑ b : Fin m, ∑ b' : Fin m,
              (∑ k : Fin m, fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ)))) *
                ((v (b, x) : ℂ) * (v (b', x) : ℂ)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => by rw [Finset.sum_mul]
        rw [hswap]
        have horth : ∀ b b' : Fin m,
            ∑ k : Fin m, fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) =
            if b = b' then (m : ℂ) else 0 := by
          intro b b'
          have hH := H_unitary m q hm
          have hent := congr_fun (congr_fun hH (b, x)) (b', x)
          rw [Matrix.mul_apply, Fintype.sum_prod_type] at hent
          have hlhs : ∑ k : Fin m, ∑ z : BlockIdx m q,
                (H m q)ᴴ (b, x) (k, z) * H m q (k, z) (b', x) =
              ((1 / (m : ℝ) : ℝ) : ℂ) *
                ∑ k : Fin m, fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single x]
            · simp only [Matrix.conjTranspose_apply, H, ↓reduceIte, fourierEntry]
              have hstar_fe : star (fourierPhase m ((k.val : ℤ) * (b.val : ℤ)) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) =
                  fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
                rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def, star_fourierPhase]
              rw [hstar_fe]
              have hps : ((1 : ℂ) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
                  ((1 : ℂ) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by
                rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul]
                congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hm_pos.le]
              have hph : fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) *
                  fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) =
                  fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) := by
                rw [← fourierPhase_add]; congr 1; ring
              calc (fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
                    (fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ))
                  = (((1 : ℂ) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
                      ((1 : ℂ) / ((Real.sqrt (m : ℝ) : ℝ) : ℂ))) *
                    (fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) *
                      fourierPhase m ((k.val : ℤ) * (b'.val : ℤ))) := by ring
                _ = ((1 / (m : ℝ) : ℝ) : ℂ) *
                    fourierPhase m ((k.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) := by
                    rw [hps, hph]
            · intro z _ hzx; simp [H, hzx]
            · intro hmem; exact absurd (Finset.mem_univ x) hmem
          rw [hlhs, Matrix.one_apply] at hent
          have hm0 : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
          have h1m : ((1 / (m : ℝ) : ℝ) : ℂ) * (m : ℂ) = 1 := by
            rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
            field_simp [hm0]
          have := congrArg (fun z : ℂ => (m : ℂ) * z) hent
          rw [← mul_assoc, mul_comm (m : ℂ) ((1 / (m : ℝ) : ℝ) : ℂ), h1m, one_mul] at this
          rw [this]
          by_cases hbb : b = b' <;> simp [hbb]
        simp_rw [horth]
        have hcol : ∀ b : Fin m,
            ∑ b' : Fin m, (if b = b' then (m : ℂ) else 0) * ((v (b, x) : ℂ) * (v (b', x) : ℂ)) =
            (m : ℂ) * ((v (b, x) : ℂ) ^ 2) := by
          intro b
          rw [Finset.sum_eq_single b]
          · simp [sq]
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro hmem; exact absurd (Finset.mem_univ b) hmem
        simp_rw [hcol, ← Finset.mul_sum, ← mul_assoc]
        have hm0 : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
        have h1m : ((1 / (m : ℝ) : ℝ) : ℂ) * (m : ℂ) = 1 := by
          rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
          field_simp [hm0]
        rw [h1m, one_mul]
        refine Finset.sum_congr rfl fun b _ => by simp [Complex.ofReal_pow]
      exact Complex.ofReal_injective hre_eq
    exact hparseval_x
  -- Express the quadratic form in Fourier coordinates `vhat`
  have hquad_eq :
      ∑ i : MultiscaleIdx m q, v i * (∑ j : MultiscaleIdx m q, ‖((U m q)ᴴ * C m q) i j‖ ^ 2 * v j) =
      ((1 / (m : ℝ)) *
        ∑ k : Fin m, ∑ a : Fin m, ∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
          (K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
            vhat k x * star (vhat k y))).re := by
    have hcomplex :
        ((∑ i : MultiscaleIdx m q, v i *
            (∑ j : MultiscaleIdx m q, ‖((U m q)ᴴ * C m q) i j‖ ^ 2 * v j) : ℝ) : ℂ) =
        ((1 / (m : ℝ) : ℝ) : ℂ) *
          ∑ k : Fin m, ∑ a : Fin m, ∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
            (K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
              vhat k x * star (vhat k y)) := by
      -- Expand LHS over `(b, x)` and `(b', y)` and expand `‖((U m q)ᴴ * C m q) (b, x) (b', y)‖²`
      rw [Complex.ofReal_sum, Fintype.sum_prod_type]
      have hterm_xy : ∀ (x y : BlockIdx m q),
          ∑ b : Fin m, ∑ b' : Fin m,
            ((v (b, x) * (‖((U m q)ᴴ * C m q) (b, x) (b', y)‖ ^ 2 * v (b', y)) : ℝ) : ℂ) =
          ((1 / (m : ℝ) : ℝ) : ℂ) *
            ∑ k : Fin m, ∑ a : Fin m,
              K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
                vhat k x * star (vhat k y) := by
        intro x y
        have hnorm_exp : ∀ b b' : Fin m,
            ((‖((U m q)ᴴ * C m q) (b, x) (b', y)‖ ^ 2 : ℝ) : ℂ) =
            ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
              ∑ a : Fin m, ∑ a' : Fin m,
                fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) *
                  (K_entry m q a x y * star (K_entry m q a' x y)) := by
          intro b b'
          have h1 : ((‖((U m q)ᴴ * C m q) (b, x) (b', y)‖ ^ 2 : ℝ) : ℂ) =
              ((U m q)ᴴ * C m q) (b, x) (b', y) * star (((U m q)ᴴ * C m q) (b, x) (b', y)) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h1, UC_overlap_entry m q hm b b' x y, star_mul, star_sum, Complex.star_def,
            Complex.conj_ofReal]
          have hsq : ((1 / (m : ℝ) : ℝ) : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) =
              ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]; congr 1; ring
          calc ((1 / (m : ℝ) : ℝ) : ℂ) *
                (∑ a : Fin m, fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                  K_entry m q a x y) *
                ((∑ a' : Fin m, star (fourierPhase m ((a'.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                    K_entry m q a' x y)) * ((1 / (m : ℝ) : ℝ) : ℂ))
              = (((1 / (m : ℝ) : ℝ) : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ)) *
                ((∑ a : Fin m, fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                  K_entry m q a x y) *
                  (∑ a' : Fin m, star (fourierPhase m ((a'.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                    K_entry m q a' x y))) := by ring
            _ = ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
                ∑ a : Fin m, ∑ a' : Fin m,
                  fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) *
                    (K_entry m q a x y * star (K_entry m q a' x y)) := by
                rw [hsq, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [star_mul, star_fourierPhase]
                have hph : fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                    fourierPhase m (-((a'.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ)))) =
                    fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) := by
                  rw [← fourierPhase_add]; congr 1; ring
                calc fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) * K_entry m q a x y *
                      (star (K_entry m q a' x y) *
                        fourierPhase m (-((a'.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ)))))
                    = (fourierPhase m ((a.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))) *
                        fourierPhase m (-((a'.val : ℤ) * ((b'.val : ℤ) - (b.val : ℤ))))) *
                      (K_entry m q a x y * star (K_entry m q a' x y)) := by ring
                  _ = fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) *
                      (K_entry m q a x y * star (K_entry m q a' x y)) := by rw [hph]
        have hstep1 :
            ∑ b : Fin m, ∑ b' : Fin m,
              ((v (b, x) * (‖((U m q)ᴴ * C m q) (b, x) (b', y)‖ ^ 2 * v (b', y)) : ℝ) : ℂ) =
            ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
              ∑ a : Fin m, ∑ a' : Fin m,
                (K_entry m q a x y * star (K_entry m q a' x y)) *
                  ((∑ b : Fin m, fourierPhase m (-(((a.val : ℤ) - (a'.val : ℤ)) * (b.val : ℤ))) *
                      (v (b, x) : ℂ)) *
                    (∑ b' : Fin m, fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * (b'.val : ℤ)) *
                      (v (b', y) : ℂ))) := by
          simp_rw [Complex.ofReal_mul, hnorm_exp]
          have hpull : ∀ b b' : Fin m,
              (v (b, x) : ℂ) * (((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
                (∑ a : Fin m, ∑ a' : Fin m,
                  fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) *
                    (K_entry m q a x y * star (K_entry m q a' x y))) * (v (b', y) : ℂ)) =
              ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
                ∑ a : Fin m, ∑ a' : Fin m,
                  (K_entry m q a x y * star (K_entry m q a' x y)) *
                    ((fourierPhase m (-(((a.val : ℤ) - (a'.val : ℤ)) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                      (fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * (b'.val : ℤ)) * (v (b', y) : ℂ))) := by
            intro b b'
            rw [Finset.mul_sum, Finset.mul_sum]
            have h2 : (v (b, x) : ℂ) * (((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
                (∑ a : Fin m, ∑ a' : Fin m,
                  fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) *
                    (K_entry m q a x y * star (K_entry m q a' x y))) * (v (b', y) : ℂ)) =
                ∑ a : Fin m, ∑ a' : Fin m,
                  ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
                    (fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) *
                      (K_entry m q a x y * star (K_entry m q a' x y))) * ((v (b, x) : ℂ) * (v (b', y) : ℂ)) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ => by ring
            rw [← Finset.mul_sum, h2]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            have hph : fourierPhase m (-(((a.val : ℤ) - (a'.val : ℤ)) * (b.val : ℤ))) *
                fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * (b'.val : ℤ)) =
                fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) := by
              rw [← fourierPhase_add]; congr 1; ring
            calc ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
                  (fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * ((b'.val : ℤ) - (b.val : ℤ))) *
                    (K_entry m q a x y * star (K_entry m q a' x y))) * ((v (b, x) : ℂ) * (v (b', y) : ℂ))
                = ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
                  ((K_entry m q a x y * star (K_entry m q a' x y)) *
                    ((fourierPhase m (-(((a.val : ℤ) - (a'.val : ℤ)) * (b.val : ℤ))) *
                      fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * (b'.val : ℤ))) *
                      ((v (b, x) : ℂ) * (v (b', y) : ℂ)))) := by rw [hph]; ring
              _ = ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) *
                  ((K_entry m q a x y * star (K_entry m q a' x y)) *
                    ((fourierPhase m (-(((a.val : ℤ) - (a'.val : ℤ)) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                      (fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * (b'.val : ℤ)) * (v (b', y) : ℂ)))) := by ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          -- Swap `(b, b')` sums inside `(a, a')` sums
          rw [Finset.sum_comm]
          have hswap1 : ∀ b' : Fin m,
              ∑ b : Fin m, ∑ a : Fin m, ∑ a' : Fin m,
                (K_entry m q a x y * star (K_entry m q a' x y)) *
                  ((fourierPhase m (-(((a.val : ℤ) - (a'.val : ℤ)) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                    (fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * (b'.val : ℤ)) * (v (b', y) : ℂ))) =
              ∑ a : Fin m, ∑ a' : Fin m, ∑ b : Fin m,
                (K_entry m q a x y * star (K_entry m q a' x y)) *
                  ((fourierPhase m (-(((a.val : ℤ) - (a'.val : ℤ)) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                    (fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * (b'.val : ℤ)) * (v (b', y) : ℂ))) := by
            intro b'
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp_rw [hswap1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_mul]
        rw [hstep1]
        -- Reindex `a' = finSub m hm a k` (bijection `k ↦ finSub m hm a k`)
        have hbij : ∀ a : Fin m,
            ∑ a' : Fin m,
              (K_entry m q a x y * star (K_entry m q a' x y)) *
                ((∑ b : Fin m, fourierPhase m (-(((a.val : ℤ) - (a'.val : ℤ)) * (b.val : ℤ))) *
                    (v (b, x) : ℂ)) *
                  (∑ b' : Fin m, fourierPhase m (((a.val : ℤ) - (a'.val : ℤ)) * (b'.val : ℤ)) *
                    (v (b', y) : ℂ))) =
            (m : ℂ) * ∑ k : Fin m,
              K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
                vhat k x * star (vhat k y) := by
          intro a
          let e : Fin m ≃ Fin m :=
            { toFun := fun k => finSub m hm a k
              invFun := fun a' => finSub m hm a a'
              left_inv := fun k => by
                ext; dsimp [finSub]
                have ha := a.isLt; have hk := k.isLt
                by_cases hka : k.val ≤ a.val
                · have h1 : (a.val + m - k.val) % m = a.val - k.val := by
                    have : a.val + m - k.val = (a.val - k.val) + m := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h1]
                  have : a.val + m - (a.val - k.val) = k.val + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
                · have h1 : (a.val + m - k.val) % m = a.val + m - k.val := Nat.mod_eq_of_lt (by omega)
                  rw [h1]
                  have : a.val + m - (a.val + m - k.val) = k.val := by omega
                  rw [this, Nat.mod_eq_of_lt hk]
              right_inv := fun a' => by
                ext; dsimp [finSub]
                have ha := a.isLt; have ha' := a'.isLt
                by_cases hka : a'.val ≤ a.val
                · have h1 : (a.val + m - a'.val) % m = a.val - a'.val := by
                    have : a.val + m - a'.val = (a.val - a'.val) + m := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h1]
                  have : a.val + m - (a.val - a'.val) = a'.val + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha']
                · have h1 : (a.val + m - a'.val) % m = a.val + m - a'.val := Nat.mod_eq_of_lt (by omega)
                  rw [h1]
                  have : a.val + m - (a.val + m - a'.val) = a'.val := by omega
                  rw [this, Nat.mod_eq_of_lt ha'] }
          rw [← Equiv.sum_comp e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [e]
          have hmod_k : ((a.val : ℤ) - ((finSub m hm a k).val : ℤ)) % (m : ℤ) = (k.val : ℤ) % (m : ℤ) := by
            have h1 := finSub_int_mod m hm a (finSub m hm a k)
            have h2 : finSub m hm a (finSub m hm a k) = k := e.left_inv k
            rw [h2] at h1
            exact h1
          have hph1 : ∀ b : Fin m,
              fourierPhase m (-(((a.val : ℤ) - ((finSub m hm a k).val : ℤ)) * (b.val : ℤ))) =
              fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) := by
            intro b
            apply fourierPhase_mod
            have hmul : (((a.val : ℤ) - ((finSub m hm a k).val : ℤ)) * (b.val : ℤ)) % (m : ℤ) =
                ((k.val : ℤ) * (b.val : ℤ)) % (m : ℤ) := by
              rw [Int.mul_emod, hmod_k, ← Int.mul_emod]
            have hneg_mod : ∀ u v : ℤ, u % (m : ℤ) = v % (m : ℤ) → (-u) % (m : ℤ) = (-v) % (m : ℤ) := by
              intro u v huv
              have hdvd : (m : ℤ) ∣ (u - v) :=
                Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp huv)
              have hdvd' : (m : ℤ) ∣ ((-u) - (-v)) := by
                have : (-u) - (-v) = -(u - v) := by ring
                rw [this]; exact dvd_neg.mpr hdvd
              exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd')
            exact hneg_mod _ _ hmul
          have hph2 : ∀ b' : Fin m,
              fourierPhase m (((a.val : ℤ) - ((finSub m hm a k).val : ℤ)) * (b'.val : ℤ)) =
              fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) := by
            intro b'
            apply fourierPhase_mod
            rw [Int.mul_emod, hmod_k, ← Int.mul_emod]
          simp_rw [hph1, hph2]
          dsimp [vhat]
          rw [map_mul, map_sum, Complex.conj_ofReal]
          have hstar_y : ∑ b' : Fin m, (starRingEnd ℂ) (fourierPhase m (-((k.val : ℤ) * (b'.val : ℤ))) * (v (b', y) : ℂ)) =
              ∑ b' : Fin m, fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) * (v (b', y) : ℂ) := by
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [map_mul, ← Complex.star_def, star_fourierPhase, neg_neg, Complex.star_def, Complex.conj_ofReal]
          rw [hstar_y]
          have hm_cancel : (m : ℂ) * (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ)) = 1 := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
            have : (m : ℝ) * (1 / Real.sqrt (m : ℝ) * (1 / Real.sqrt (m : ℝ))) = 1 := by
              rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hm_pos.le]
              field_simp [hm_pos.ne']
            rw [this, Complex.ofReal_one]
          calc (K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y)) *
                ((∑ b : Fin m, fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                  (∑ b' : Fin m, fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) * (v (b', y) : ℂ)))
              = ((m : ℂ) * (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ))) *
                ((K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y)) *
                  ((∑ b : Fin m, fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                    (∑ b' : Fin m, fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) * (v (b', y) : ℂ)))) := by
                rw [hm_cancel, one_mul]
            _ = (m : ℂ) * (K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
                  (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                    ∑ b : Fin m, fourierPhase m (-((k.val : ℤ) * (b.val : ℤ))) * (v (b, x) : ℂ)) *
                  (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                    ∑ b' : Fin m, fourierPhase m ((k.val : ℤ) * (b'.val : ℤ)) * (v (b', y) : ℂ))) := by ring
        simp_rw [hbij, ← Finset.mul_sum, ← mul_assoc]
        have hm_red : ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) * (m : ℂ) = ((1 / (m : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
          congr 1; field_simp [hm_pos.ne']
        rw [hm_red, Finset.sum_comm]
      -- Sum `hterm_xy` over `(x, y)`
      have hLHS_rearrange :
          ∑ b : Fin m, ∑ x : BlockIdx m q,
            ((v (b, x) * ∑ j : MultiscaleIdx m q, ‖((U m q)ᴴ * C m q) (b, x) j‖ ^ 2 * v j : ℝ) : ℂ) =
          ∑ x : BlockIdx m q, ∑ y : BlockIdx m q, ∑ b : Fin m, ∑ b' : Fin m,
            ((v (b, x) * (‖((U m q)ᴴ * C m q) (b, x) (b', y)‖ ^ 2 * v (b', y)) : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ b : Fin m,
            ((v (b, x) * ∑ j : MultiscaleIdx m q, ‖((U m q)ᴴ * C m q) (b, x) j‖ ^ 2 * v j : ℝ) : ℂ) =
            ∑ y : BlockIdx m q, ∑ b' : Fin m,
              ((v (b, x) * (‖((U m q)ᴴ * C m q) (b, x) (b', y)‖ ^ 2 * v (b', y)) : ℝ) : ℂ) := by
          intro b
          rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_sum]
        simp_rw [h1]
        rw [Finset.sum_comm]
      rw [hLHS_rearrange]
      simp_rw [hterm_xy, ← Finset.mul_sum]
      congr 1
      -- Swap `∑ x, ∑ y, ∑ k, ∑ a` to `∑ k, ∑ a, ∑ x, ∑ y`
      have hswap_xy : ∀ x : BlockIdx m q,
          ∑ y : BlockIdx m q, ∑ k : Fin m, ∑ a : Fin m,
            K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) * vhat k x * star (vhat k y) =
          ∑ k : Fin m, ∑ a : Fin m, ∑ y : BlockIdx m q,
            K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) * vhat k x * star (vhat k y) := by
        intro x
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      simp_rw [hswap_xy]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    have hre := congrArg Complex.re hcomplex
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    simpa [Complex.re_sum] using hre
  -- Now bound each Fourier mode `k : Fin m` from below!
  have hmode : ∀ k : Fin m,
      ((m : ℝ) * ((1 - 1 / Real.sqrt (q : ℝ)) / 2)) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 ≤
      (∑ a : Fin m, ∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
        K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
          vhat k x * star (vhat k y)).re := by
    intro k
    -- Expand `K_entry a x y * star (K_entry (finSub a k) x y)`
    have hK_prod : ∀ (a : Fin m) (x y : BlockIdx m q),
        K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) =
        ((1 / 2 : ℝ) : ℂ) * (W_block m q a x y * star (W_block m q (finSub m hm a k) x y) +
          (if x = y then 1 + Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x) else 0)) := by
      intro a x y
      dsimp [K_entry]
      rw [map_mul]
      have hsc : (starRingEnd ℂ) ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = (1 : ℂ) / (Real.sqrt 2 : ℂ) := by
        simp [map_div₀]
      rw [hsc]
      have hhalf : ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul]
        congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, map_add, Complex.conj_I]
        calc ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * (W_block m q a x x + Complex.I) *
              (((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((starRingEnd ℂ) (W_block m q (finSub m hm a k) x x) + -Complex.I))
            = (((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ))) *
              (W_block m q a x x * (starRingEnd ℂ) (W_block m q (finSub m hm a k) x x) +
                (- (Complex.I * Complex.I)) +
                Complex.I * ((starRingEnd ℂ) (W_block m q (finSub m hm a k) x x) - W_block m q a x x)) := by ring
          _ = ((1 / 2 : ℝ) : ℂ) * (W_block m q a x x * (starRingEnd ℂ) (W_block m q (finSub m hm a k) x x) +
                (1 + Complex.I * ((starRingEnd ℂ) (W_block m q (finSub m hm a k) x x) - W_block m q a x x))) := by
              rw [hhalf, Complex.I_mul_I]; ring
      · simp only [hxy, ↓reduceIte, add_zero]
        calc ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * W_block m q a x y *
              (((1 : ℂ) / (Real.sqrt 2 : ℂ)) * (starRingEnd ℂ) (W_block m q (finSub m hm a k) x y))
            = (((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ))) *
              (W_block m q a x y * (starRingEnd ℂ) (W_block m q (finSub m hm a k) x y)) := by ring
          _ = ((1 / 2 : ℝ) : ℂ) * (W_block m q a x y * (starRingEnd ℂ) (W_block m q (finSub m hm a k) x y)) := by
              rw [hhalf]
    -- The diagonal `I * (W(a-k) - W(a))` term is purely imaginary (and also sums to 0 over `a`)!
    have him_zero : ∀ (a : Fin m) (x : BlockIdx m q),
        (Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x) *
          vhat k x * star (vhat k x)).re = 0 := by
      intro a x
      have h1 := W_block_diag_im m q (finSub m hm a k) x
      have h2 := W_block_diag_im m q a x
      have hvv : vhat k x * star (vhat k x) = ((‖vhat k x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc _ (vhat k x), hvv]
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, h1, h2]
      right
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have hre_split :
        (∑ a : Fin m, ∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
          K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
            vhat k x * star (vhat k y)).re =
        (1 / 2 : ℝ) * ((m : ℝ) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 +
          ∑ a : Fin m, (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
            W_block m q a x y * star (W_block m q (finSub m hm a k) x y) *
              vhat k x * star (vhat k y)).re) := by
      simp_rw [hK_prod]
      have hper_a : ∀ a : Fin m,
          (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
            ((1 / 2 : ℝ) : ℂ) * (W_block m q a x y * star (W_block m q (finSub m hm a k) x y) +
              (if x = y then 1 + Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x) else 0)) *
              vhat k x * star (vhat k y)).re =
          (1 / 2 : ℝ) * (∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 +
            (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
              W_block m q a x y * star (W_block m q (finSub m hm a k) x y) *
                vhat k x * star (vhat k y)).re) := by
        intro a
        have hpull :
            ∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
              ((1 / 2 : ℝ) : ℂ) * (W_block m q a x y * star (W_block m q (finSub m hm a k) x y) +
                (if x = y then 1 + Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x) else 0)) *
                vhat k x * star (vhat k y) =
            ((1 / 2 : ℝ) : ℂ) * (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
              W_block m q a x y * star (W_block m q (finSub m hm a k) x y) *
                vhat k x * star (vhat k y) +
              ∑ x : BlockIdx m q, (1 + Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x)) *
                vhat k x * star (vhat k x)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hdiag :
              ∑ y : BlockIdx m q,
                ((1 / 2 : ℝ) : ℂ) * (if x = y then 1 + Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x) else 0) *
                  vhat k x * star (vhat k y) =
              ((1 / 2 : ℝ) : ℂ) * ((1 + Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x)) *
                vhat k x * star (vhat k x)) := by
            rw [Finset.sum_eq_single x]
            · simp [mul_assoc]
            · intro y _ hyx; simp [Ne.symm hyx]
            · intro hmem; exact absurd (Finset.mem_univ x) hmem
          rw [← hdiag, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hpull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.re_sum]
        have hdiag_re : (∑ x : BlockIdx m q,
            ((1 + Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x)) *
              vhat k x * star (vhat k x)).re) = ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hsplit : (1 + Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x)) *
                vhat k x * star (vhat k x) =
              vhat k x * star (vhat k x) +
                Complex.I * (star (W_block m q (finSub m hm a k) x x) - W_block m q a x x) *
                  vhat k x * star (vhat k x) := by ring
          rw [hsplit, Complex.add_re, him_zero a x, add_zero]
          have hvv : vhat k x * star (vhat k x) = ((‖vhat k x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hvv, Complex.ofReal_re]
        rw [Complex.re_sum, hdiag_re]; ring
      rw [Complex.re_sum]
      simp_rw [hper_a, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hre_split]
    by_cases hk0 : k.val = 0
    · -- Case `k = 0`: `finSub m hm a k = a` and `vhat k x` is real!
      have hreal : ∀ x : BlockIdx m q, ∃ r : ℝ, vhat k x = (r : ℂ) := by
        intro x
        refine ⟨(1 / Real.sqrt (m : ℝ)) * ∑ b : Fin m, v (b, x), ?_⟩
        dsimp [vhat]
        simp only [hk0, Nat.cast_zero, zero_mul, neg_zero, fourierPhase_zero, one_mul,
          Complex.ofReal_mul, Complex.ofReal_sum]
      let u : BlockIdx m q → ℝ := fun x => (1 / Real.sqrt (m : ℝ)) * ∑ b : Fin m, v (b, x)
      have hvhat_eq : ∀ x : BlockIdx m q, vhat k x = (u x : ℂ) := by
        intro x
        dsimp [vhat, u]
        simp only [hk0, Nat.cast_zero, zero_mul, neg_zero, fourierPhase_zero, one_mul,
          Complex.ofReal_mul, Complex.ofReal_sum]
      have hnorm_u : ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 = ∑ x : BlockIdx m q, u x ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => by
          rw [hvhat_eq x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hper_a : ∀ a : Fin m,
          (-(1 / Real.sqrt (q : ℝ))) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 ≤
          (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
            W_block m q a x y * star (W_block m q (finSub m hm a k) x y) *
              vhat k x * star (vhat k y)).re := by
        intro a
        rw [(finSub_eq_self_iff m hm a k).mpr hk0, hnorm_u]
        have hP : (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
              W_block m q a x y * star (W_block m q a x y) * vhat k x * star (vhat k y)).re =
            ∑ x : BlockIdx m q, u x * ∑ y : BlockIdx m q, P_block m q a x y * u y := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hw : W_block m q a x y * star (W_block m q a x y) = ((P_block m q a x y : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              norm_sq_W_block_eq_P_block]
          rw [hw, hvhat_eq x, hvhat_eq y, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        rw [hP]
        simpa [Matrix.mulVec, dotProduct] using quad_P_block_ge m q a u
      have hsum_a : ∑ a : Fin m, (-(1 / Real.sqrt (q : ℝ))) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 ≤
          ∑ a : Fin m, (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
            W_block m q a x y * star (W_block m q (finSub m hm a k) x y) *
              vhat k x * star (vhat k y)).re :=
        Finset.sum_le_sum fun a _ => hper_a a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_a
      have hmul_eq : (m : ℝ) * ((1 - 1 / Real.sqrt (q : ℝ)) / 2) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 =
          (1 / 2 : ℝ) * ((m : ℝ) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 +
            (m : ℝ) * (-(1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2)) := by ring
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hsum_a) (by norm_num)
    · -- Case `k ≠ 0`: `finSub m hm a k ≠ a`, apply Schur test!
      have hper_a : ∀ a : Fin m,
          (-(1 / Real.sqrt (q : ℝ))) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 ≤
          (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
            W_block m q a x y * star (W_block m q (finSub m hm a k) x y) *
              vhat k x * star (vhat k y)).re := by
        intro a
        have hne : a ≠ finSub m hm a k := fun h => hk0 ((finSub_eq_self_iff m hm a k).mp h.symm)
        let M : Matrix (BlockIdx m q) (BlockIdx m q) ℂ :=
          Matrix.of fun x y => W_block m q a x y * star (W_block m q (finSub m hm a k) x y)
        have hschur := schur_quad_re_ge M (1 / (q : ℝ))
          (fun x => hadamard_W_block_row_sum_le m q hm hne x)
          (fun y => hadamard_W_block_col_sum_le m q hm hne y)
          (vhat k)
        have hnn : 0 ≤ ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hle : (1 / (q : ℝ)) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 ≤
            (1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1q_le_sqrt hnn
        dsimp [M] at hschur
        simp only [← Complex.star_def] at hschur
        linarith
      have hsum_a : ∑ a : Fin m, (-(1 / Real.sqrt (q : ℝ))) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 ≤
          ∑ a : Fin m, (∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
            W_block m q a x y * star (W_block m q (finSub m hm a k) x y) *
              vhat k x * star (vhat k y)).re :=
        Finset.sum_le_sum fun a _ => hper_a a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_a
      have hmul_eq : (m : ℝ) * ((1 - 1 / Real.sqrt (q : ℝ)) / 2) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 =
          (1 / 2 : ℝ) * ((m : ℝ) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 +
            (m : ℝ) * (-(1 / Real.sqrt (q : ℝ)) * ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2)) := by ring
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hsum_a) (by norm_num)
  -- Sum `hmode` over `k : Fin m` and divide by `m`
  rw [hquad_eq, ← hparseval]
  have hsum_k : ∑ k : Fin m, ((m : ℝ) * ((1 - 1 / Real.sqrt (q : ℝ)) / 2)) *
        ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 ≤
      ∑ k : Fin m, (∑ a : Fin m, ∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
        K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
          vhat k x * star (vhat k y)).re :=
    Finset.sum_le_sum fun k _ => hmode k
  rw [← Finset.mul_sum] at hsum_k
  have hmul_pos : 0 ≤ 1 / (m : ℝ) := by positivity
  have hdiv := mul_le_mul_of_nonneg_left hsum_k hmul_pos
  have hcancel : (1 / (m : ℝ)) * ((m : ℝ) * ((1 - 1 / Real.sqrt (q : ℝ)) / 2) *
      ∑ k : Fin m, ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2) =
      ((1 - 1 / Real.sqrt (q : ℝ)) / 2) * ∑ k : Fin m, ∑ x : BlockIdx m q, ‖vhat k x‖ ^ 2 := by
    field_simp [hm_pos.ne']
  have hre_div : (((1 / (m : ℝ) : ℝ) : ℂ) * ∑ k : Fin m, ∑ a : Fin m, ∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
        K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
          vhat k x * star (vhat k y)).re =
      (1 / (m : ℝ)) * ∑ k : Fin m, (∑ a : Fin m, ∑ x : BlockIdx m q, ∑ y : BlockIdx m q,
        K_entry m q a x y * star (K_entry m q (finSub m hm a k) x y) *
          vhat k x * star (vhat k y)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  rw [show (1 / ((m : ℝ) : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) by simp, hre_div, ← hcancel]
  exact hdiv

/-! ### Section 5: Main Upper-Bound Theorem -/

/-- Commuting-MASA Fourier multiscale repair upper bound:
`repairDist (U m q) (B m q) (C m q) ^ 2 ≤ 1 - (1 - 1 / √q)^2 / 4`,
independent of the scale count `m ≥ 1`. -/
theorem fourier_multiscale_repair_upper (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    repairDist (U m q) (B m q) (C m q) ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hq_pos.le]; linarith
  have hc0 : 0 ≤ (1 - 1 / Real.sqrt (q : ℝ)) / 2 := by
    have : 1 / Real.sqrt (q : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt_ge1 (Real.sqrt_nonneg _)
    linarith
  have hc1 : (1 - 1 / Real.sqrt (q : ℝ)) / 2 ≤ 1 := by
    have : 0 ≤ 1 / Real.sqrt (q : ℝ) := by positivity
    linarith
  have hbound := repairDist_sq_le_of_quad_ge (U m q) (B m q) (C m q)
    (U_unitary m q hm) (B_unitary m q) (C_unitary m q hm) hc0 hc1
    (norm_sq_B_symm m q) (quad_B_ge m q) (norm_sq_UC_symm m q hm) (quad_UC_ge m q hm)
  calc repairDist (U m q) (B m q) (C m q) ^ 2
      ≤ 1 - ((1 - 1 / Real.sqrt (q : ℝ)) / 2) ^ 2 := hbound
    _ = 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by ring

end MultiscaleMASARepair
