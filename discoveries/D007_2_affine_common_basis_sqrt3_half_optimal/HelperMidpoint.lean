import HelperExact
import HelperUnitary

namespace HelperMidpoint

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperExact HelperGram HelperUnitary

/-! ### Core definitions -/

/-- Entrywise squared-modulus matrix `M_X(i, j) = ‖X i j‖ ^ 2`. -/
noncomputable def sqModMat {ι : Type*} (X : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j => ‖X i j‖ ^ 2

/-- The Hermitian midpoint unitary `B = (I + i W) / √2`. -/
noncomputable def midpointUnitary {ι : Type*} [DecidableEq ι] (W : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • ((1 : Matrix ι ι ℂ) + Complex.I • W)

/-- The midpoint upper bound function `f(ρ) = √(1 - ((1 - ρ) / 2) ^ 2)`. -/
noncomputable def midpointBound (ρ : ℝ) : ℝ :=
  Real.sqrt (1 - ((1 - ρ) / 2) ^ 2)

lemma midpointBound_lt_one {ρ : ℝ} (hρ1 : ρ < 1) : midpointBound ρ < 1 := by
  unfold midpointBound
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
  have hpos : 0 < (1 - ρ) / 2 := by linarith
  nlinarith [sq_pos_of_pos hpos]

/-! ### Unitarity and squared-modulus overlap identities for `B = (I + i W) / √2` -/

private lemma one_div_sqrt_two_mul_self :
    ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = (1 : ℂ) / 2 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  rw [sq]
  exact hsq.symm

lemma midpointUnitary_conjTranspose {ι : Type*} [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) :
    (midpointUnitary W)ᴴ =
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • ((1 : Matrix ι ι ℂ) - Complex.I • W) := by
  unfold midpointUnitary
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hWherm]
  have hstar_s : star ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = (1 : ℂ) / (Real.sqrt 2 : ℂ) := by
    simp
  have hstar_I : star Complex.I = -Complex.I := by
    simp
  rw [hstar_s, hstar_I, neg_smul, sub_eq_add_neg]

theorem midpointUnitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1) :
    (midpointUnitary W)ᴴ * midpointUnitary W = 1 := by
  have hWsq : W * W = 1 := by rwa [hWherm] at hWunit
  rw [midpointUnitary_conjTranspose W hWherm]
  unfold midpointUnitary
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_sqrt_two_mul_self]
  have hprod :
      ((1 : Matrix ι ι ℂ) - Complex.I • W) * ((1 : Matrix ι ι ℂ) + Complex.I • W) =
        (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [sub_mul, mul_add, mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, hWsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hprod, smul_smul]
  norm_num

lemma conjTranspose_mul_midpointUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1) :
    Wᴴ * midpointUnitary W = Complex.I • (midpointUnitary W)ᴴ := by
  have hWsq : W * W = 1 := by rwa [hWherm] at hWunit
  rw [midpointUnitary_conjTranspose W hWherm, hWherm]
  unfold midpointUnitary
  rw [Matrix.mul_smul, smul_comm Complex.I ((1 : ℂ) / (Real.sqrt 2 : ℂ))]
  congr 1
  rw [mul_add, Matrix.mul_one, Matrix.mul_smul, hWsq, smul_sub, smul_smul, Complex.I_mul_I]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma norm_sq_one_div_sqrt_two :
    ‖((1 : ℂ) / (Real.sqrt 2 : ℂ))‖ ^ 2 = (1 : ℝ) / 2 := by
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem sqModMat_midpointUnitary {ι : Type*} [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) :
    sqModMat (midpointUnitary W) = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) := by
  ext i j
  simp only [sqModMat, midpointUnitary, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [norm_mul, mul_pow, norm_sq_one_div_sqrt_two]
  by_cases hij : i = j
  · subst hij
    have hdiag_star : star (W i i) = W i i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hWherm i) i
    have him : (W i i).im = 0 := Complex.conj_eq_iff_im.mp hdiag_star
    have hnorm : ‖(1 : ℂ) + Complex.I * W i i‖ ^ 2 = 1 + ‖W i i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, him]
    simp only [Matrix.one_apply_eq]
    rw [hnorm]
  · simp only [Matrix.one_apply_ne hij, zero_add]
    rw [norm_mul, Complex.norm_I, one_mul]

theorem sqModMat_conjTranspose_mul_midpointUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1) :
    sqModMat (Wᴴ * midpointUnitary W) = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) := by
  rw [conjTranspose_mul_midpointUnitary W hWherm hWunit]
  ext i j
  have hB : sqModMat (midpointUnitary W) j i =
      ((1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W)) j i :=
    congrFun (congrFun (sqModMat_midpointUnitary W hWherm) j) i
  have hWsymm : ‖W j i‖ = ‖W i j‖ := by
    have h := congrFun (congrFun hWherm i) j
    simp only [Matrix.conjTranspose_apply] at h
    rw [← h, norm_star]
  have h1symm : (1 : Matrix ι ι ℝ) j i = (1 : Matrix ι ι ℝ) i j := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  simp only [sqModMat, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    smul_eq_mul] at hB ⊢
  rw [norm_mul, Complex.norm_I, one_mul, norm_star, hB, h1symm, hWsymm]

/-! ### General Hilbert-space projection difference bound from two-sided frame bounds -/

private lemma inner_proj_compl_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : E →L[ℂ] E} (hR_sa : IsSelfAdjoint R) (hR_idem : R * R = R) (u : E) :
    ⟪R u, ((1 : E →L[ℂ] E) - R) u⟫_ℂ = 0 := by
  have hsymm : ∀ x y : E, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hR_sa.star_eq]
  change ⟪R u, u - R u⟫_ℂ = 0
  rw [inner_sub_right, ← hsymm (R u) u]
  have hRR : R (R u) = R u := by
    exact congrFun (congrArg DFunLike.coe hR_idem) u
  rw [hRR, sub_self]

private lemma norm_sq_proj_add_compl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : E →L[ℂ] E} (hR_sa : IsSelfAdjoint R) (hR_idem : R * R = R) (u : E) :
    ‖R u‖ ^ 2 + ‖((1 : E →L[ℂ] E) - R) u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hsum : R u + ((1 : E →L[ℂ] E) - R) u = u := by
    change R u + (u - R u) = u
    abel
  have horth : ⟪R u, ((1 : E →L[ℂ] E) - R) u⟫_ℂ = 0 :=
    inner_proj_compl_zero hR_sa hR_idem u
  calc
    ‖R u‖ ^ 2 + ‖((1 : E →L[ℂ] E) - R) u‖ ^ 2
        = ‖R u‖ ^ 2 + 2 * RCLike.re ⟪R u, ((1 : E →L[ℂ] E) - R) u⟫_ℂ +
            ‖((1 : E →L[ℂ] E) - R) u‖ ^ 2 := by
          rw [horth, map_zero, mul_zero, add_zero]
    _ = ‖R u + ((1 : E →L[ℂ] E) - R) u‖ ^ 2 := (norm_add_sq (𝕜 := ℂ) _ _).symm
    _ = ‖u‖ ^ 2 := by rw [hsum]

/-- If two orthogonal projections `P, Q` satisfy two-sided frame lower bounds
`c ‖P v‖ ≤ ‖Q (P v)‖` and `c ‖Q v‖ ≤ ‖P (Q v)‖` with `0 ≤ c ≤ 1`, then
`‖P - Q‖ ≤ √(1 - c²)`. -/
theorem norm_sub_le_of_projection_frame_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P Q : E →L[ℂ] E}
    (hP_sa : IsSelfAdjoint P) (hQ_sa : IsSelfAdjoint Q)
    (hP_idem : P * P = P) (hQ_idem : Q * Q = Q)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hQP : ∀ v : E, c * ‖P v‖ ≤ ‖Q (P v)‖)
    (hPQ : ∀ v : E, c * ‖Q v‖ ≤ ‖P (Q v)‖) :
    ‖P - Q‖ ≤ Real.sqrt (1 - c ^ 2) := by
  have h1c_nonneg : 0 ≤ 1 - c ^ 2 := by nlinarith
  -- Step 1: `‖(1 - Q) (P v)‖^2 ≤ (1 - c^2) ‖P v‖^2`.
  have h_complQ_P : ∀ v : E, ‖((1 : E →L[ℂ] E) - Q) (P v)‖ ^ 2 ≤ (1 - c ^ 2) * ‖P v‖ ^ 2 := by
    intro v
    have hpyth := norm_sq_proj_add_compl hQ_sa hQ_idem (P v)
    have hsq : c ^ 2 * ‖P v‖ ^ 2 ≤ ‖Q (P v)‖ ^ 2 := by
      have := mul_self_le_mul_self (mul_nonneg hc0 (norm_nonneg _)) (hQP v)
      nlinarith
    linarith
  -- Step 2: `‖(1 - P) * Q‖ ≤ √(1 - c^2)`.
  have h_complP_Q_op : ‖((1 : E →L[ℂ] E) - P) * Q‖ ≤ Real.sqrt (1 - c ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hpythP := norm_sq_proj_add_compl hP_sa hP_idem (Q v)
    have hpythQ := norm_sq_proj_add_compl hQ_sa hQ_idem v
    have hsq : c ^ 2 * ‖Q v‖ ^ 2 ≤ ‖P (Q v)‖ ^ 2 := by
      have := mul_self_le_mul_self (mul_nonneg hc0 (norm_nonneg _)) (hPQ v)
      nlinarith
    have hQv_le : ‖Q v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖((1 : E →L[ℂ] E) - Q) v‖]
    have hbound_sq : ‖(((1 : E →L[ℂ] E) - P) * Q) v‖ ^ 2 ≤ (1 - c ^ 2) * ‖v‖ ^ 2 := by
      change ‖((1 : E →L[ℂ] E) - P) (Q v)‖ ^ 2 ≤ (1 - c ^ 2) * ‖v‖ ^ 2
      nlinarith
    have hrhs_sq : (Real.sqrt (1 - c ^ 2) * ‖v‖) ^ 2 = (1 - c ^ 2) * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1c_nonneg]
    nlinarith [sq_nonneg (‖(((1 : E →L[ℂ] E) - P) * Q) v‖ - Real.sqrt (1 - c ^ 2) * ‖v‖),
      norm_nonneg ((((1 : E →L[ℂ] E) - P) * Q) v),
      mul_nonneg (Real.sqrt_nonneg (1 - c ^ 2)) (norm_nonneg v)]
  -- Step 3: By adjoint norm invariance, `‖Q * (1 - P)‖ = ‖(1 - P) * Q‖ ≤ √(1 - c^2)`.
  have h_Q_complP_op : ‖Q * ((1 : E →L[ℂ] E) - P)‖ ≤ Real.sqrt (1 - c ^ 2) := by
    have hstar : star (((1 : E →L[ℂ] E) - P) * Q) = Q * ((1 : E →L[ℂ] E) - P) := by
      rw [star_mul, star_sub, star_one, hP_sa.star_eq, hQ_sa.star_eq]
    rw [← hstar, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    exact h_complP_Q_op
  -- Step 4: For every `v`, `‖Q ((1 - P) v)‖^2 ≤ (1 - c^2) ‖(1 - P) v‖^2`.
  have h_Q_complP : ∀ v : E, ‖Q (((1 : E →L[ℂ] E) - P) v)‖ ^ 2 ≤
      (1 - c ^ 2) * ‖((1 : E →L[ℂ] E) - P) v‖ ^ 2 := by
    intro v
    have hcompl_idem : ((1 : E →L[ℂ] E) - P) * ((1 : E →L[ℂ] E) - P) = (1 : E →L[ℂ] E) - P := by
      simp [sub_mul, mul_sub, hP_idem]
    have happ : Q (((1 : E →L[ℂ] E) - P) v) =
        (Q * ((1 : E →L[ℂ] E) - P)) (((1 : E →L[ℂ] E) - P) v) := by
      change Q (((1 : E →L[ℂ] E) - P) v) =
        Q ((((1 : E →L[ℂ] E) - P) * ((1 : E →L[ℂ] E) - P)) v)
      rw [hcompl_idem]
    have hle : ‖Q (((1 : E →L[ℂ] E) - P) v)‖ ≤
        Real.sqrt (1 - c ^ 2) * ‖((1 : E →L[ℂ] E) - P) v‖ := by
      rw [happ]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h_Q_complP_op (norm_nonneg _))
    have hsq := mul_self_le_mul_self (norm_nonneg _) hle
    have hrhs_sq : (Real.sqrt (1 - c ^ 2) * ‖((1 : E →L[ℂ] E) - P) v‖) ^ 2 =
        (1 - c ^ 2) * ‖((1 : E →L[ℂ] E) - P) v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1c_nonneg]
    nlinarith
  -- Step 5: Orthogonal decomposition `(P - Q) v = (1 - Q)(P v) - Q((1 - P) v)`.
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have hdecomp : (P - Q) v =
      ((1 : E →L[ℂ] E) - Q) (P v) - Q (((1 : E →L[ℂ] E) - P) v) := by
    change P v - Q v = (P v - Q (P v)) - Q (v - P v)
    rw [map_sub]
    abel
  have horth : ⟪((1 : E →L[ℂ] E) - Q) (P v), Q (((1 : E →L[ℂ] E) - P) v)⟫_ℂ = 0 := by
    have hsymmQ : ∀ x y : E, ⟪x, Q y⟫_ℂ = ⟪Q x, y⟫_ℂ := by
      intro x y
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hQ_sa.star_eq]
    rw [hsymmQ]
    have hQcompl : Q (((1 : E →L[ℂ] E) - Q) (P v)) = 0 := by
      change Q (P v - Q (P v)) = 0
      rw [map_sub]
      have hQQ : Q (Q (P v)) = Q (P v) := congrFun (congrArg DFunLike.coe hQ_idem) (P v)
      rw [hQQ, sub_self]
    rw [hQcompl, inner_zero_left]
  have hnorm_sq : ‖(P - Q) v‖ ^ 2 =
      ‖((1 : E →L[ℂ] E) - Q) (P v)‖ ^ 2 + ‖Q (((1 : E →L[ℂ] E) - P) v)‖ ^ 2 := by
    rw [hdecomp, norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero]
  have hpythP := norm_sq_proj_add_compl hP_sa hP_idem v
  have htotal : ‖(P - Q) v‖ ^ 2 ≤ (1 - c ^ 2) * ‖v‖ ^ 2 := by
    calc
      ‖(P - Q) v‖ ^ 2
          = ‖((1 : E →L[ℂ] E) - Q) (P v)‖ ^ 2 + ‖Q (((1 : E →L[ℂ] E) - P) v)‖ ^ 2 := hnorm_sq
      _ ≤ (1 - c ^ 2) * ‖P v‖ ^ 2 + (1 - c ^ 2) * ‖((1 : E →L[ℂ] E) - P) v‖ ^ 2 :=
            add_le_add (h_complQ_P v) (h_Q_complP v)
      _ = (1 - c ^ 2) * (‖P v‖ ^ 2 + ‖((1 : E →L[ℂ] E) - P) v‖ ^ 2) := by ring
      _ = (1 - c ^ 2) * ‖v‖ ^ 2 := by rw [hpythP]
  have hrhs_sq : (Real.sqrt (1 - c ^ 2) * ‖v‖) ^ 2 = (1 - c ^ 2) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1c_nonneg]
  nlinarith [sq_nonneg (‖(P - Q) v‖ - Real.sqrt (1 - c ^ 2) * ‖v‖),
    norm_nonneg ((P - Q) v), mul_nonneg (Real.sqrt_nonneg (1 - c ^ 2)) (norm_nonneg v)]

/-! ### Atom synthesis isometry and midpoint discriminating bridge -/

/-- Synthesis map `T_A x = ∑ i, x i • atom A i` in Hilbert-Schmidt space. -/
noncomputable def synth {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    EuclideanSpace ℂ (ι × ι) :=
  ∑ i : ι, x i • atom A i

lemma pinchOp_synth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : ι → ℂ) :
    pinchOp A (synth A x) = synth A x := by
  unfold synth
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, pinchOp_apply_atom_self A hA i]

lemma pinchOp_eq_synth {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A v = synth A (fun i => ⟪atom A i, v⟫_ℂ) :=
  pinchOp_apply A v

lemma inner_synth_synth {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    ⟪synth A x, synth B x⟫_ℂ =
      ∑ i : ι, ∑ j : ι, star (x i) * x j * ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) := by
  unfold synth
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_atom_atom A B i j]
  simp only [Complex.star_def]
  ring

lemma inner_synth_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : ι → ℂ) :
    ⟪synth A x, synth A x⟫_ℂ = ∑ i : ι, ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_synth_synth, hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.one_apply_eq, norm_one, one_pow, Complex.ofReal_one, mul_one,
      Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  · intro j _ hji
    simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

lemma norm_synth_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : ι → ℂ) :
    ‖synth A x‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := by
  have h := inner_synth_self A hA x
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (synth A x), h]
  simp [RCLike.re_to_complex, -Complex.ofReal_pow]

lemma inner_idVec_synth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : ι → ℂ) :
    ⟪(idVec : EuclideanSpace ℂ (ι × ι)), synth A x⟫_ℂ = ∑ i : ι, x i := by
  unfold synth
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_idVec_atom A hA i, mul_one]

lemma re_inner_synth_one_W_ge {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWunit : Wᴴ * W = 1) {ρ : ℝ}
    (hρ : ‖centered (1 : Matrix ι ι ℂ) * centered W‖ ≤ ρ) (x : ι → ℂ) :
    -ρ * (∑ i : ι, ‖x i‖ ^ 2) ≤ (⟪synth (1 : Matrix ι ι ℂ) x, synth W x⟫_ℂ).re := by
  have hI : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
  set u := synth (1 : Matrix ι ι ℂ) x
  set w := synth W x
  have hu_norm_sq : ‖u‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := norm_synth_sq 1 hI x
  have hw_norm_sq : ‖w‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := norm_synth_sq W hWunit x
  have huw_norm : ‖u‖ * ‖w‖ = ∑ i : ι, ‖x i‖ ^ 2 := by
    have heq : ‖u‖ = ‖w‖ := by
      nlinarith [sq_nonneg (‖u‖ - ‖w‖), norm_nonneg u, norm_nonneg w, hu_norm_sq, hw_norm_sq]
    rw [← heq, ← sq, hu_norm_sq]
  have hdecomp : ⟪u, w⟫_ℂ =
      ⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w⟫_ℂ + ⟪u, depol w⟫_ℂ := by
    have hmul : pinchOp (1 : Matrix ι ι ℂ) * pinchOp W =
        centered (1 : Matrix ι ι ℂ) * centered W + depol := by
      rw [centered_mul_centered 1 W hI hWunit, sub_add_cancel]
    calc
      ⟪u, w⟫_ℂ
          = ⟪pinchOp (1 : Matrix ι ι ℂ) u, pinchOp W w⟫_ℂ := by
            rw [pinchOp_synth 1 hI x, pinchOp_synth W hWunit x]
      _ = ⟪u, (pinchOp (1 : Matrix ι ι ℂ) * pinchOp W) w⟫_ℂ := by
            rw [inner_pinchOp_symm]
            rfl
      _ = ⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w + depol w⟫_ℂ := by
            rw [hmul, add_apply]
      _ = ⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w⟫_ℂ + ⟪u, depol w⟫_ℂ := by
            rw [inner_add_right]
  have hdepol_nonneg : 0 ≤ (⟪u, depol w⟫_ℂ).re := by
    rw [depol_apply, inner_smul_right, inner_idVec_synth W hWunit x]
    have hu_id : ⟪u, (idVec : EuclideanSpace ℂ (ι × ι))⟫_ℂ = star (∑ i : ι, x i) := by
      rw [← inner_conj_symm, inner_idVec_synth 1 hI x]
      rfl
    rw [hu_id]
    have hval : ((∑ i : ι, x i) / (Fintype.card ι : ℂ)) * star (∑ i : ι, x i) =
        (((‖∑ i : ι, x i‖ ^ 2 / (Fintype.card ι : ℝ)) : ℝ) : ℂ) := by
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [hval, Complex.ofReal_re]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hcent_bound : ‖⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w⟫_ℂ‖ ≤
      ρ * (∑ i : ι, ‖x i‖ ^ 2) := by
    calc
      ‖⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w⟫_ℂ‖
          ≤ ‖u‖ * ‖(centered (1 : Matrix ι ι ℂ) * centered W) w‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖centered (1 : Matrix ι ι ℂ) * centered W‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖u‖ * (ρ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ (norm_nonneg _)) (norm_nonneg _)
      _ = ρ * (‖u‖ * ‖w‖) := by ring
      _ = ρ * (∑ i : ι, ‖x i‖ ^ 2) := by rw [huw_norm]
  have hre_ge : -‖⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w⟫_ℂ‖ ≤
      (⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w⟫_ℂ).re := by
    have h := Complex.abs_re_le_norm ⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w⟫_ℂ
    linarith [neg_abs_le (⟪u, (centered (1 : Matrix ι ι ℂ) * centered W) w⟫_ℂ).re]
  rw [hdecomp, Complex.add_re]
  linarith

lemma frame_bounds_of_sqModMat_midpoint {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B W : Matrix ι ι ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hWunit : Wᴴ * W = 1)
    (hM : sqModMat (Aᴴ * B) = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W))
    {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : ‖centered (1 : Matrix ι ι ℂ) * centered W‖ ≤ ρ) :
    (∀ v : EuclideanSpace ℂ (ι × ι),
      ((1 - ρ) / 2) * ‖pinchOp A v‖ ≤ ‖pinchOp B (pinchOp A v)‖) ∧
    (∀ v : EuclideanSpace ℂ (ι × ι),
      ((1 - ρ) / 2) * ‖pinchOp B v‖ ≤ ‖pinchOp A (pinchOp B v)‖) := by
  have hI : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
  have hpair : ∀ x : ι → ℂ,
      ((1 - ρ) / 2) * (∑ i : ι, ‖x i‖ ^ 2) ≤ (⟪synth A x, synth B x⟫_ℂ).re := by
    intro x
    have hinner : ⟪synth A x, synth B x⟫_ℂ =
        ((1 / 2 : ℝ) : ℂ) *
          (⟪synth (1 : Matrix ι ι ℂ) x, synth (1 : Matrix ι ι ℂ) x⟫_ℂ +
            ⟪synth (1 : Matrix ι ι ℂ) x, synth W x⟫_ℂ) := by
      rw [inner_synth_synth A B x, inner_synth_self 1 hI x, inner_synth_synth 1 W x]
      have hterm : ∀ i j : ι,
          ‖(Aᴴ * B) i j‖ ^ 2 = (1 / 2 : ℝ) * ((1 : Matrix ι ι ℝ) i j + ‖W i j‖ ^ 2) := by
        intro i j
        simpa [sqModMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using
          congrFun (congrFun hM i) j
      simp_rw [hterm]
      have h1 : ∀ i : ι,
          ∑ j : ι, star (x i) * x j * (((1 : Matrix ι ι ℝ) i j : ℝ) : ℂ) =
            ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply_eq, Complex.conj_mul']
        · intro j _ hji
          simp [Matrix.one_apply_ne (Ne.symm hji)]
        · intro hmem
          exact absurd (Finset.mem_univ i) hmem
      have hW1 : ∀ i j : ι, ‖((1 : Matrix ι ι ℂ)ᴴ * W) i j‖ ^ 2 = ‖W i j‖ ^ 2 := by
        intro i j; simp
      simp_rw [hW1]
      calc
        ∑ i : ι, ∑ j : ι, star (x i) * x j *
            (((1 / 2 : ℝ) * ((1 : Matrix ι ι ℝ) i j + ‖W i j‖ ^ 2) : ℝ) : ℂ)
            = ((1 / 2 : ℝ) : ℂ) *
                (∑ i : ι, ∑ j : ι, star (x i) * x j * (((1 : Matrix ι ι ℝ) i j : ℝ) : ℂ) +
                  ∑ i : ι, ∑ j : ι, star (x i) * x j * ((‖W i j‖ ^ 2 : ℝ) : ℂ)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              push_cast
              ring
        _ = ((1 / 2 : ℝ) : ℂ) *
              (∑ i : ι, ((‖x i‖ ^ 2 : ℝ) : ℂ) +
                ∑ i : ι, ∑ j : ι, star (x i) * x j * ((‖W i j‖ ^ 2 : ℝ) : ℂ)) := by
              simp_rw [h1]
    have hre_self : (⟪synth (1 : Matrix ι ι ℂ) x, synth (1 : Matrix ι ι ℂ) x⟫_ℂ).re =
        ∑ i : ι, ‖x i‖ ^ 2 := by
      rw [inner_synth_self 1 hI x]
      simp [-Complex.ofReal_pow]
    have hre_W := re_inner_synth_one_W_ge W hWunit hρ x
    rw [hinner, Complex.re_ofReal_mul, Complex.add_re, hre_self]
    linarith
  have hc0 : 0 ≤ (1 - ρ) / 2 := by linarith
  constructor
  · intro v
    let x : ι → ℂ := fun i => ⟪atom A i, v⟫_ℂ
    have hPv : pinchOp A v = synth A x := pinchOp_eq_synth A v
    have hnormA : ‖synth A x‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := norm_synth_sq A hA x
    have hnormB : ‖synth B x‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := norm_synth_sq B hB x
    have hnorm_eq : ‖synth B x‖ = ‖synth A x‖ := by
      nlinarith [sq_nonneg (‖synth B x‖ - ‖synth A x‖),
        norm_nonneg (synth B x), norm_nonneg (synth A x), hnormA, hnormB]
    have hcs : ((1 - ρ) / 2) * ‖synth A x‖ ^ 2 ≤ ‖pinchOp B (synth A x)‖ * ‖synth A x‖ := by
      have h1 : ⟪synth A x, synth B x⟫_ℂ = ⟪pinchOp B (synth A x), synth B x⟫_ℂ := by
        calc
          ⟪synth A x, synth B x⟫_ℂ
              = ⟪synth A x, pinchOp B (synth B x)⟫_ℂ := by rw [pinchOp_synth B hB x]
          _ = ⟪pinchOp B (synth A x), synth B x⟫_ℂ := (inner_pinchOp_symm B _ _).symm
      have h2 : (⟪pinchOp B (synth A x), synth B x⟫_ℂ).re ≤
          ‖pinchOp B (synth A x)‖ * ‖synth B x‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      rw [hnormA]
      have h3 := hpair x
      rw [h1] at h3
      rw [← hnorm_eq]
      exact h3.trans h2
    rw [hPv]
    by_cases h0 : ‖synth A x‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖synth A x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  · intro v
    let y : ι → ℂ := fun i => ⟪atom B i, v⟫_ℂ
    have hQv : pinchOp B v = synth B y := pinchOp_eq_synth B v
    have hnormA : ‖synth A y‖ ^ 2 = ∑ i : ι, ‖y i‖ ^ 2 := norm_synth_sq A hA y
    have hnormB : ‖synth B y‖ ^ 2 = ∑ i : ι, ‖y i‖ ^ 2 := norm_synth_sq B hB y
    have hnorm_eq : ‖synth A y‖ = ‖synth B y‖ := by
      nlinarith [sq_nonneg (‖synth A y‖ - ‖synth B y‖),
        norm_nonneg (synth A y), norm_nonneg (synth B y), hnormA, hnormB]
    have hcs : ((1 - ρ) / 2) * ‖synth B y‖ ^ 2 ≤ ‖pinchOp A (synth B y)‖ * ‖synth B y‖ := by
      have h1 : ⟪synth A y, synth B y⟫_ℂ = ⟪synth A y, pinchOp A (synth B y)⟫_ℂ := by
        calc
          ⟪synth A y, synth B y⟫_ℂ
              = ⟪pinchOp A (synth A y), synth B y⟫_ℂ := by rw [pinchOp_synth A hA y]
          _ = ⟪synth A y, pinchOp A (synth B y)⟫_ℂ := inner_pinchOp_symm A _ _
      have h2 : (⟪synth A y, pinchOp A (synth B y)⟫_ℂ).re ≤
          ‖synth A y‖ * ‖pinchOp A (synth B y)‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      rw [hnormB]
      have h3 := hpair y
      rw [h1] at h3
      rw [← hnorm_eq, mul_comm ‖pinchOp A (synth B y)‖ ‖synth A y‖]
      exact h3.trans h2
    rw [hQv]
    by_cases h0 : ‖synth B y‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖synth B y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith

/-! ### Abstract Hermitian midpoint repair theorem -/

/-- For any finite nonempty index type `ι`, Hermitian complex unitary `W`, and `0 ≤ ρ < 1`
with `‖(E_I - D)(E_W - D)‖_{HS→HS} ≤ ρ`, the midpoint `B = (I + i W) / √2` is unitary,
satisfies `M_B = M_{Wᴴ B} = (I + M_W) / 2`, and gives a strictly-less-than-1 two-sided
Hilbert-Schmidt operator-norm repair bound
`max ‖E_I - E_B‖ ‖E_W - E_B‖ ≤ √(1 - ((1 - ρ) / 2)²) < 1`. -/
theorem hermitian_midpoint_repair
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : ‖centered (1 : Matrix ι ι ℂ) * centered W‖ ≤ ρ) :
    let B := midpointUnitary W
    Bᴴ * B = 1 ∧
    sqModMat B = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) ∧
    sqModMat (Wᴴ * B) = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) ∧
    max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp W - pinchOp B‖ ≤ midpointBound ρ ∧
    midpointBound ρ < 1 := by
  dsimp only
  set B := midpointUnitary W
  have hI : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
  have hB : Bᴴ * B = 1 := midpointUnitary_conjTranspose_mul W hWherm hWunit
  have hMB : sqModMat B = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) :=
    sqModMat_midpointUnitary W hWherm
  have hMWB : sqModMat (Wᴴ * B) = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) :=
    sqModMat_conjTranspose_mul_midpointUnitary W hWherm hWunit
  have hc0 : 0 ≤ (1 - ρ) / 2 := by linarith
  have hc1 : (1 - ρ) / 2 ≤ 1 := by linarith
  have h1B : sqModMat ((1 : Matrix ι ι ℂ)ᴴ * B) =
      (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) := by
    simpa using hMB
  obtain ⟨hBI, hIB⟩ := frame_bounds_of_sqModMat_midpoint 1 B W hI hB hWunit h1B hρ0 hρ1 hρ
  obtain ⟨hBW, hWB⟩ := frame_bounds_of_sqModMat_midpoint W B W hWunit hB hWunit hMWB hρ0 hρ1 hρ
  have hdistI : ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ≤ midpointBound ρ :=
    norm_sub_le_of_projection_frame_bounds
      (pinchOp_isSelfAdjoint 1) (pinchOp_isSelfAdjoint B)
      (pinchOp_mul_self 1 hI) (pinchOp_mul_self B hB)
      hc0 hc1 hBI hIB
  have hdistW : ‖pinchOp W - pinchOp B‖ ≤ midpointBound ρ :=
    norm_sub_le_of_projection_frame_bounds
      (pinchOp_isSelfAdjoint W) (pinchOp_isSelfAdjoint B)
      (pinchOp_mul_self W hWunit) (pinchOp_mul_self B hB)
      hc0 hc1 hBW hWB
  exact ⟨hB, hMB, hMWB, max_le hdistI hdistW, midpointBound_lt_one hρ1⟩

/-! ### Prime affine-plane family Hermitianization `W_q` and asymptotic bound -/

/-- Column involution `σ(m, b, k) = (m, -b, -k)` on `Idx q = ZMod q × ZMod q × ZMod q`. -/
def flipEquiv (q : ℕ) : Idx q ≃ Idx q where
  toFun p := (p.1, -p.2.1, -p.2.2)
  invFun p := (p.1, -p.2.1, -p.2.2)
  left_inv p := by rcases p with ⟨m, b, k⟩; simp
  right_inv p := by rcases p with ⟨m, b, k⟩; simp

/-- Column-permuted affine-plane unitary `W_q(a, b) = U_q(a, σ(b))`. -/
noncomputable def Wq (q : ℕ) [Fact q.Prime] : Matrix (Idx q) (Idx q) ℂ :=
  fun a b => U q a (flipEquiv q b)

private lemma conj_stdAddChar' {q : ℕ} [Fact q.Prime] (a : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar (N := q) a) = ZMod.stdAddChar (N := q) (-a) := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  have hnorm : ‖ZMod.stdAddChar (N := q) a‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact (ZMod.toCircle a).norm_coe
  rw [← Complex.inv_eq_conj hnorm, ← AddChar.map_neg_eq_inv]

theorem Wq_isHermitian (q : ℕ) [Fact q.Prime] : (Wq q)ᴴ = Wq q := by
  ext a b
  rcases a with ⟨x, y, z⟩
  rcases b with ⟨m, b₀, k⟩
  change star (if b₀ = x * m + -y then ZMod.stdAddChar (N := q) (k * x + -z * m) / (q : ℂ) else 0) =
    if y = m * x + -b₀ then ZMod.stdAddChar (N := q) (z * m + -k * x) / (q : ℂ) else 0
  have hsupp : (b₀ = x * m + -y) ↔ (y = m * x + -b₀) := by
    constructor <;> intro h
    · calc y = -(b₀ - x * m) := by rw [h]; ring
        _ = m * x + -b₀ := by ring
    · calc b₀ = -(y - m * x) := by rw [h]; ring
        _ = x * m + -y := by ring
  by_cases h1 : b₀ = x * m + -y
  · have h2 : y = m * x + -b₀ := hsupp.mp h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      Complex.star_def, map_div₀, map_natCast, conj_stdAddChar']
    congr 2
    ring
  · have h2 : y ≠ m * x + -b₀ := fun hc => h1 (hsupp.mpr hc)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      star_zero]

theorem Wq_conjTranspose_mul (q : ℕ) [Fact q.Prime] : (Wq q)ᴴ * Wq q = 1 := by
  ext i j
  have hU := congrFun (congrFun (U_conjTranspose_mul q) (flipEquiv q i)) (flipEquiv q j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wq] at hU ⊢
  rw [hU]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : flipEquiv q i ≠ flipEquiv q j := fun h => hij ((flipEquiv q).injective h)
    simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]

theorem pinchOp_Wq (q : ℕ) [Fact q.Prime] : pinchOp (Wq q) = pinchOp (U q) := by
  unfold pinchOp
  have hatom : ∀ b : Idx q, atom (Wq q) b = atom (U q) (flipEquiv q b) := fun _ => rfl
  simp_rw [hatom]
  exact Equiv.sum_comp (flipEquiv q) (fun b => (innerSL ℂ (atom (U q) b)).smulRight (atom (U q) b))

theorem centered_Wq (q : ℕ) [Fact q.Prime] : centered (Wq q) = centered (U q) := by
  unfold centered
  rw [pinchOp_Wq q]

theorem norm_centered_one_mul_Wq (q : ℕ) [Fact q.Prime] :
    ‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (Wq q)‖ = 1 / Real.sqrt (q : ℝ) := by
  rw [centered_Wq q]
  exact norm_centered_one_mul_U q

/-- For every prime `q`, `W_q` is Hermitian unitary with `E_{W_q} = E_{U_q}`, and
`B_q = midpointUnitary (W_q)` yields an exactly commuting repair `(E_{B_q}, E_{B_q})` with
`max ‖E_I - E_{B_q}‖ ‖E_{U_q} - E_{B_q}‖ ≤ midpointBound (1 / √q) < 1`. -/
theorem affine_two_sided_midpoint_bound (q : ℕ) [Fact q.Prime] :
    let B := midpointUnitary (Wq q)
    (Wq q)ᴴ = Wq q ∧
    (Wq q)ᴴ * Wq q = 1 ∧
    pinchOp (Wq q) = pinchOp (U q) ∧
    Bᴴ * B = 1 ∧
    sqModMat B = (1 / 2 : ℝ) • ((1 : Matrix (Idx q) (Idx q) ℝ) + sqModMat (Wq q)) ∧
    sqModMat ((Wq q)ᴴ * B) = (1 / 2 : ℝ) • ((1 : Matrix (Idx q) (Idx q) ℝ) + sqModMat (Wq q)) ∧
    Commute (pinchOp B) (pinchOp B) ∧
    max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖ ‖pinchOp (U q) - pinchOp B‖ ≤
      midpointBound (1 / Real.sqrt (q : ℝ)) ∧
    midpointBound (1 / Real.sqrt (q : ℝ)) < 1 := by
  dsimp only
  have hq_prime : q.Prime := Fact.out
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.one_lt
  have hsqrt_gt_one : 1 < Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hq_gt_one
  have hρ0 : 0 ≤ 1 / Real.sqrt (q : ℝ) := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hρ1 : 1 / Real.sqrt (q : ℝ) < 1 := (div_lt_one (by linarith)).mpr hsqrt_gt_one
  have hρ : ‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (Wq q)‖ ≤
      1 / Real.sqrt (q : ℝ) := (norm_centered_one_mul_Wq q).le
  have hWherm : (Wq q)ᴴ = Wq q := Wq_isHermitian q
  have hWunit : (Wq q)ᴴ * Wq q = 1 := Wq_conjTranspose_mul q
  have hpinch : pinchOp (Wq q) = pinchOp (U q) := pinchOp_Wq q
  obtain ⟨hB, hMB, hMWB, hmax, hlt⟩ :=
    hermitian_midpoint_repair (Wq q) hWherm hWunit hρ0 hρ1 hρ
  rw [hpinch] at hmax
  exact ⟨hWherm, hWunit, hpinch, hB, hMB, hMWB, Commute.refl _, hmax, hlt⟩

/-- Asymptotic bound: for every `ε > 0` and all sufficiently large primes `q`,
`max ‖E_I - E_{B_q}‖ ‖E_{U_q} - E_{B_q}‖ ≤ √3 / 2 + ε`. -/
theorem affine_midpoint_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp (midpointUnitary (Wq q))‖
          ‖pinchOp (U q) - pinchOp (midpointUnitary (Wq q))‖ ≤
        Real.sqrt 3 / 2 + ε := by
  refine ⟨Nat.ceil (1 / (4 * ε ^ 2)) + 1, ?_⟩
  intro q _ hqQ
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_ge : 1 / (4 * ε ^ 2) ≤ (q : ℝ) := by
    have h1 : (Nat.ceil (1 / (4 * ε ^ 2)) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hqQ
    exact (Nat.le_ceil _).trans h1
  have h4q : 1 ≤ 4 * ε ^ 2 * (q : ℝ) := by
    have hpos : 0 < 4 * ε ^ 2 := by positivity
    linarith [(div_le_iff₀ hpos).mp hq_ge]
  have h2esqrt : 1 ≤ 2 * ε * Real.sqrt (q : ℝ) := by
    have hsq : (2 * ε * Real.sqrt (q : ℝ)) ^ 2 = 4 * ε ^ 2 * (q : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
      ring
    have hnn : 0 ≤ 2 * ε * Real.sqrt (q : ℝ) := by positivity
    nlinarith [sq_nonneg (2 * ε * Real.sqrt (q : ℝ) - 1)]
  set r : ℝ := 1 / Real.sqrt (q : ℝ)
  have hr_half : r / 2 ≤ ε := by
    have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    have hden_pos : 0 < 2 * Real.sqrt (q : ℝ) := by positivity
    have hrew : r / 2 = 1 / (2 * Real.sqrt (q : ℝ)) := by
      dsimp [r]; ring
    rw [hrew, div_le_iff₀ hden_pos]
    linarith
  have hsqrt3_gt_one : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hbound_le : midpointBound r ≤ Real.sqrt 3 / 2 + ε := by
    unfold midpointBound
    have hrhs_nn : 0 ≤ Real.sqrt 3 / 2 + ε := by positivity
    rw [Real.sqrt_le_left hrhs_nn]
    have hsq3 : (Real.sqrt 3 / 2 + ε) ^ 2 = 3 / 4 + Real.sqrt 3 * ε + ε ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    rw [hsq3]
    have h1 : 1 - ((1 - r) / 2) ^ 2 = 3 / 4 + r / 2 - r ^ 2 / 4 := by ring
    rw [h1]
    nlinarith [sq_nonneg r, sq_nonneg ε]
  exact (affine_two_sided_midpoint_bound q).2.2.2.2.2.2.2.1.trans hbound_le

end HelperMidpoint
