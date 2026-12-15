import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace HelperMidpoint

open scoped BigOperators Matrix InnerProductSpace

/-! ### Complex helper -/

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Rank-one atoms and pinching operator on `EuclideanSpace ℂ (ι × ι)` -/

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

lemma pinchOp_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A x = ∑ i : ι, ⟪atom A i, x⟫_ℂ • atom A i := by
  simp [pinchOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Cross inner product of two atoms: `⟪a_i, b_j⟫ = ‖(Aᴴ * B) i j‖ ^ 2`. -/
theorem inner_atom_atom {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (i j : ι) :
    ⟪atom A i, atom B j⟫_ℂ = ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (∑ k : ι, star (A k i) * B k j) = (Aᴴ * B) i j := by
    rw [Matrix.mul_apply]
    rfl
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

lemma inner_atom_atom_symm {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (i j : ι) :
    ⟪atom B j, atom A i⟫_ℂ = ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_atom_atom]
  have h : (Bᴴ * A) j i = star ((Aᴴ * B) i j) := by
    have hconj : (Aᴴ * B)ᴴ = Bᴴ * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← hconj, Matrix.conjTranspose_apply]
  rw [h, norm_star]

theorem inner_atom_self_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (i j : ι) :
    ⟪atom A i, atom A j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_atom_atom, hA]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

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

lemma pinchOp_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ (ι × ι)) :
    pinchOp A (pinchOp A x) = pinchOp A x := by
  rw [pinchOp_apply A x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, pinchOp_apply_atom_self A hA i]

lemma inner_pinchOp_left {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪pinchOp A x, y⟫_ℂ = ∑ i : ι, star ⟪atom A i, x⟫_ℂ * ⟪atom A i, y⟫_ℂ := by
  rw [pinchOp_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left]
  simp

lemma inner_pinchOp_right {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪x, pinchOp A y⟫_ℂ = ∑ i : ι, ⟪x, atom A i⟫_ℂ * ⟪atom A i, y⟫_ℂ := by
  rw [pinchOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, mul_comm]

lemma inner_pinchOp_symm {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ (ι × ι)) :
    ⟪pinchOp A x, y⟫_ℂ = ⟪x, pinchOp A y⟫_ℂ := by
  rw [inner_pinchOp_left, inner_pinchOp_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (atom A i) x]
  simp

lemma pinchOp_isSymmetric {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) :
    (pinchOp A : EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] EuclideanSpace ℂ (ι × ι)).IsSymmetric := by
  intro x y
  exact inner_pinchOp_symm A x y

lemma pinchOp_isSelfAdjoint {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) :
    IsSelfAdjoint (pinchOp A) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact pinchOp_isSymmetric A x y

lemma pinchOp_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    pinchOp A * pinchOp A = pinchOp A := by
  refine ContinuousLinearMap.ext fun z => ?_
  exact pinchOp_idem A hA z

/-! ### Entrywise squared-modulus matrix -/

/-- Entrywise squared-modulus matrix `M_X(i, j) = ‖X i j‖ ^ 2`. -/
noncomputable def sqModMat {ι : Type*} (X : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j => ‖X i j‖ ^ 2

/-! ### General Hilbert-space projection difference bound from two-sided frame bounds -/

lemma inner_proj_compl_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {R : E →L[ℂ] E} (hR_sa : IsSelfAdjoint R) (hR_idem : R * R = R) (u : E) :
    ⟪R u, ((1 : E →L[ℂ] E) - R) u⟫_ℂ = 0 := by
  have hsymm : ∀ x y : E, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hR_sa.star_eq]
  change ⟪R u, u - R u⟫_ℂ = 0
  rw [inner_sub_right, ← hsymm (R u) u]
  have hRR : R (R u) = R u := congrFun (congrArg DFunLike.coe hR_idem) u
  rw [hRR, sub_self]

lemma norm_sq_proj_add_compl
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
  have h_complQ_P : ∀ v : E, ‖((1 : E →L[ℂ] E) - Q) (P v)‖ ^ 2 ≤ (1 - c ^ 2) * ‖P v‖ ^ 2 := by
    intro v
    have hpyth := norm_sq_proj_add_compl hQ_sa hQ_idem (P v)
    have hsq : c ^ 2 * ‖P v‖ ^ 2 ≤ ‖Q (P v)‖ ^ 2 := by
      have := mul_self_le_mul_self (mul_nonneg hc0 (norm_nonneg _)) (hQP v)
      nlinarith
    linarith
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
  have h_Q_complP_op : ‖Q * ((1 : E →L[ℂ] E) - P)‖ ≤ Real.sqrt (1 - c ^ 2) := by
    have hstar : star (((1 : E →L[ℂ] E) - P) * Q) = Q * ((1 : E →L[ℂ] E) - P) := by
      rw [star_mul, star_sub, star_one, hP_sa.star_eq, hQ_sa.star_eq]
    rw [← hstar, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    exact h_complP_Q_op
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

/-! ### Atom synthesis isometry -/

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

end HelperMidpoint
