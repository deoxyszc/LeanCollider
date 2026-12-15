import HelperMidpoint
import Mathlib.Analysis.Matrix.Spectrum

namespace HelperAdaptive

open scoped BigOperators Matrix InnerProductSpace
open HelperMidpoint

/-! ### Adaptive parameters, spectral set, and uniform spectral certificate score -/

/-- Lower spectral gap radius `a(ε) = √((1 - √(1 - 4ε²)) / 2)` for `0 ≤ ε < 1/2`. -/
noncomputable def adaptiveA (ε : ℝ) : ℝ :=
  Real.sqrt ((1 - Real.sqrt (1 - 4 * ε ^ 2)) / 2)

/-- Upper spectral gap radius `b(ε) = √((1 + √(1 - 4ε²)) / 2)` for `0 ≤ ε < 1/2`. -/
noncomputable def adaptiveB (ε : ℝ) : ℝ :=
  Real.sqrt ((1 + Real.sqrt (1 - 4 * ε ^ 2)) / 2)

/-- Optimal adaptive interpolation weight `t(ε) = 2 / (2 + a(ε) + b(ε))`. -/
noncomputable def adaptiveWeight (ε : ℝ) : ℝ :=
  2 / (2 + adaptiveA ε + adaptiveB ε)

/-- Optimal uniform spectral margin `c(ε) = (b(ε) - a(ε)) / (2 + a(ε) + b(ε))`. -/
noncomputable def adaptiveMargin (ε : ℝ) : ℝ :=
  (adaptiveB ε - adaptiveA ε) / (2 + adaptiveA ε + adaptiveB ε)

/-- Spectral set `S(ε) = {x ∈ [-1, 1] : x²(1 - x²) ≤ ε²}` cut out by the commutator bound. -/
def spectralSet (ε : ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧ x ^ 2 * (1 - x ^ 2) ≤ ε ^ 2}

/-- Uniform spectral frame score `f(u, x) = min(|u + (1 - u)x|, |1 - u + ux|)`. -/
noncomputable def angleScore (u x : ℝ) : ℝ :=
  min |u + (1 - u) * x| |1 - u + u * x|

/-- Adaptive asymmetric unitary interpolation `B(ε, W) = √t • I + i √(1 - t) • W`. -/
noncomputable def adaptiveUnitary {ι : Type*} [DecidableEq ι] (ε : ℝ) (W : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (Real.sqrt (adaptiveWeight ε) : ℂ) • (1 : Matrix ι ι ℂ) +
    (Complex.I * (Real.sqrt (1 - adaptiveWeight ε) : ℂ)) • W

/-! ### Algebraic properties of `a(ε), b(ε), t(ε), c(ε)` -/

private lemma sqrt_disc_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    0 < Real.sqrt (1 - 4 * ε ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  nlinarith

private lemma sqrt_disc_le_one {ε : ℝ} :
    Real.sqrt (1 - 4 * ε ^ 2) ≤ 1 := by
  rw [Real.sqrt_le_one]
  nlinarith [sq_nonneg ε]

lemma adaptiveA_sq {ε : ℝ} :
    (adaptiveA ε) ^ 2 = (1 - Real.sqrt (1 - 4 * ε ^ 2)) / 2 := by
  unfold adaptiveA
  exact Real.sq_sqrt (by linarith [sqrt_disc_le_one (ε := ε)])

lemma adaptiveB_sq {ε : ℝ} :
    (adaptiveB ε) ^ 2 = (1 + Real.sqrt (1 - 4 * ε ^ 2)) / 2 := by
  unfold adaptiveB
  exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg (1 - 4 * ε ^ 2)])

lemma adaptiveA_sq_add_adaptiveB_sq {ε : ℝ} :
    (adaptiveA ε) ^ 2 + (adaptiveB ε) ^ 2 = 1 := by
  rw [adaptiveA_sq, adaptiveB_sq]
  ring

lemma adaptiveA_sq_mul_adaptiveB_sq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    (adaptiveA ε) ^ 2 * (adaptiveB ε) ^ 2 = ε ^ 2 := by
  rw [adaptiveA_sq, adaptiveB_sq]
  have hsq : (Real.sqrt (1 - 4 * ε ^ 2)) ^ 2 = 1 - 4 * ε ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  nlinarith

lemma adaptiveA_nonneg (ε : ℝ) : 0 ≤ adaptiveA ε := Real.sqrt_nonneg _

lemma adaptiveB_nonneg (ε : ℝ) : 0 ≤ adaptiveB ε := Real.sqrt_nonneg _

lemma adaptiveA_lt_adaptiveB {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    adaptiveA ε < adaptiveB ε := by
  have hr : 0 < Real.sqrt (1 - 4 * ε ^ 2) := sqrt_disc_pos hε0 hε1
  have hsq : (adaptiveA ε) ^ 2 < (adaptiveB ε) ^ 2 := by
    rw [adaptiveA_sq, adaptiveB_sq]
    linarith
  nlinarith [adaptiveA_nonneg ε, adaptiveB_nonneg ε]

lemma adaptiveB_le_one {ε : ℝ} : adaptiveB ε ≤ 1 := by
  unfold adaptiveB
  rw [Real.sqrt_le_one]
  linarith [sqrt_disc_le_one (ε := ε)]

lemma adaptive_denom_pos {ε : ℝ} : 0 < 2 + adaptiveA ε + adaptiveB ε := by
  linarith [adaptiveA_nonneg ε, adaptiveB_nonneg ε]

lemma adaptiveWeight_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    0 < adaptiveWeight ε ∧ adaptiveWeight ε < 1 := by
  have hd : 0 < 2 + adaptiveA ε + adaptiveB ε := adaptive_denom_pos
  have hab : 0 < adaptiveA ε + adaptiveB ε := by
    linarith [adaptiveA_nonneg ε, adaptiveA_lt_adaptiveB hε0 hε1]
  constructor
  · exact div_pos (by norm_num) hd
  · rw [adaptiveWeight, div_lt_one hd]
    linarith

lemma adaptiveMargin_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    0 < adaptiveMargin ε ∧ adaptiveMargin ε < 1 := by
  have hd : 0 < 2 + adaptiveA ε + adaptiveB ε := adaptive_denom_pos
  have hlt : adaptiveA ε < adaptiveB ε := adaptiveA_lt_adaptiveB hε0 hε1
  have hb1 : adaptiveB ε ≤ 1 := adaptiveB_le_one
  have ha0 : 0 ≤ adaptiveA ε := adaptiveA_nonneg ε
  constructor
  · exact div_pos (by linarith) hd
  · rw [adaptiveMargin, div_lt_one hd]
    linarith

private lemma adaptive_identities {ε : ℝ} :
    let a := adaptiveA ε
    let b := adaptiveB ε
    let t := adaptiveWeight ε
    let c := adaptiveMargin ε
    1 - t - t * a = c ∧ t * b - (1 - t) = c ∧ c ≤ 2 * t - 1 := by
  dsimp only
  have hd : (2 + adaptiveA ε + adaptiveB ε) ≠ 0 := ne_of_gt adaptive_denom_pos
  have hd_pos : 0 < 2 + adaptiveA ε + adaptiveB ε := adaptive_denom_pos
  have hb1 : adaptiveB ε ≤ 1 := adaptiveB_le_one
  refine ⟨?_, ?_, ?_⟩
  · unfold adaptiveWeight adaptiveMargin
    field_simp [hd]
    ring
  · unfold adaptiveWeight adaptiveMargin
    field_simp [hd]
    ring
  · unfold adaptiveWeight adaptiveMargin
    have hnum : (adaptiveB ε - adaptiveA ε) ≤ 2 - adaptiveA ε - adaptiveB ε := by linarith
    have hrewrite : 2 * (2 / (2 + adaptiveA ε + adaptiveB ε)) - 1 =
        (2 - adaptiveA ε - adaptiveB ε) / (2 + adaptiveA ε + adaptiveB ε) := by
      field_simp [hd]
      ring
    rw [hrewrite]
    exact div_le_div_of_nonneg_right hnum hd_pos.le

private lemma spectralSet_iff_sq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {x : ℝ} :
    x ∈ spectralSet ε ↔
      x ∈ Set.Icc (-1 : ℝ) 1 ∧ (x ^ 2 ≤ (adaptiveA ε) ^ 2 ∨ (adaptiveB ε) ^ 2 ≤ x ^ 2) := by
  have hsum : (adaptiveA ε) ^ 2 + (adaptiveB ε) ^ 2 = 1 := adaptiveA_sq_add_adaptiveB_sq
  have hprod : (adaptiveA ε) ^ 2 * (adaptiveB ε) ^ 2 = ε ^ 2 :=
    adaptiveA_sq_mul_adaptiveB_sq hε0 hε1
  have hfactor : x ^ 2 * (1 - x ^ 2) - ε ^ 2 =
      -((x ^ 2 - (adaptiveA ε) ^ 2) * (x ^ 2 - (adaptiveB ε) ^ 2)) := by
    nlinarith [hsum, hprod]
  have hab : (adaptiveA ε) ^ 2 < (adaptiveB ε) ^ 2 := by
    have hlt := adaptiveA_lt_adaptiveB hε0 hε1
    nlinarith [adaptiveA_nonneg ε, adaptiveB_nonneg ε]
  constructor
  · rintro ⟨hxIcc, hgap⟩
    refine ⟨hxIcc, ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    have hneg : (x ^ 2 - (adaptiveA ε) ^ 2) * (x ^ 2 - (adaptiveB ε) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · rintro ⟨hxIcc, hsq⟩
    refine ⟨hxIcc, ?_⟩
    have hnonneg : 0 ≤ (x ^ 2 - (adaptiveA ε) ^ 2) * (x ^ 2 - (adaptiveB ε) ^ 2) := by
      rcases hsq with h1 | h2
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    linarith

private lemma neg_adaptiveA_mem_spectralSet {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    -adaptiveA ε ∈ spectralSet ε := by
  rw [spectralSet_iff_sq hε0 hε1]
  have ha0 : 0 ≤ adaptiveA ε := adaptiveA_nonneg ε
  have ha1 : adaptiveA ε ≤ 1 := (adaptiveA_lt_adaptiveB hε0 hε1).le.trans adaptiveB_le_one
  exact ⟨⟨by linarith, by linarith⟩, Or.inl (by ring_nf; exact le_rfl)⟩

private lemma neg_adaptiveB_mem_spectralSet {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    -adaptiveB ε ∈ spectralSet ε := by
  rw [spectralSet_iff_sq hε0 hε1]
  have hb0 : 0 ≤ adaptiveB ε := adaptiveB_nonneg ε
  have hb1 : adaptiveB ε ≤ 1 := adaptiveB_le_one
  exact ⟨⟨by linarith, by linarith⟩, Or.inr (by ring_nf; exact le_rfl)⟩

private lemma angleScore_symm (u x : ℝ) : angleScore (1 - u) x = angleScore u x := by
  unfold angleScore
  have h1 : 1 - (1 - u) = u := by ring
  rw [h1, min_comm]

/-! ### Theorem 1: Uniform spectral minimax optimality of the adaptive angle -/

/-- For every `0 ≤ ε < 1/2`, the adaptive weight `t = 2 / (2 + a + b)` and margin
`c = (b - a) / (2 + a + b)` satisfy `0 < c < 1`, `0 < t < 1`, the uniform lower bound
`∀ x ∈ S(ε), c ≤ angleScore t x`, and the matching minimax upper bound
`∀ u ∈ [0, 1], ∃ x ∈ S(ε), angleScore u x ≤ c`.
Note: this optimality is specifically for this uniform spectral certificate over `S(ε)`,
not a claim of global cross-basis optimality. -/
theorem adaptive_angle_spectral_minimax
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    let t := adaptiveWeight ε
    let c := adaptiveMargin ε
    ((0 < c ∧ c < 1) ∧ (0 < t ∧ t < 1)) ∧
    (∀ x ∈ spectralSet ε, c ≤ angleScore t x) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ spectralSet ε, angleScore u x ≤ c) := by
  dsimp only
  set a := adaptiveA ε
  set b := adaptiveB ε
  set t := adaptiveWeight ε
  set c := adaptiveMargin ε
  have hc_bounds : 0 < c ∧ c < 1 := adaptiveMargin_bounds hε0 hε1
  have ht_bounds : 0 < t ∧ t < 1 := adaptiveWeight_bounds hε0 hε1
  obtain ⟨hid1, hid2, hid3⟩ := adaptive_identities (ε := ε)
  refine ⟨⟨hc_bounds, ht_bounds⟩, ?_, ?_⟩
  · -- Lower bound: `∀ x ∈ S(ε), c ≤ angleScore t x`
    intro x hx
    rw [spectralSet_iff_sq hε0 hε1] at hx
    rcases hx with ⟨⟨hx_lo, _hx_hi⟩, hsq⟩
    have h1 : c ≤ |t + (1 - t) * x| := by
      have hpos : c ≤ t + (1 - t) * x := by
        nlinarith [ht_bounds.2, hx_lo, hid3]
      exact hpos.trans (le_abs_self _)
    have h2 : c ≤ |1 - t + t * x| := by
      have ha0 : 0 ≤ a := adaptiveA_nonneg ε
      have hb0 : 0 ≤ b := adaptiveB_nonneg ε
      have hsplit : x ≤ -b ∨ -a ≤ x := by
        rcases hsq with hle | hge
        · right
          nlinarith [sq_nonneg (x + a)]
        · by_cases hneg : x ≤ 0
          · left
            nlinarith [sq_nonneg (x + b)]
          · right
            linarith
      rcases hsplit with hxb | hxa
      · have hle_negc : 1 - t + t * x ≤ -c := by nlinarith [ht_bounds.1, hxb, hid2]
        have habs : -(1 - t + t * x) ≤ |1 - t + t * x| := neg_le_abs _
        linarith
      · have hge_c : c ≤ 1 - t + t * x := by nlinarith [ht_bounds.1, hxa, hid1]
        exact hge_c.trans (le_abs_self _)
    exact le_min h1 h2
  · -- Upper bound (minimax): `∀ u ∈ [0, 1], ∃ x ∈ S(ε), angleScore u x ≤ c`
    have h_half : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 1 → ∃ x ∈ spectralSet ε, angleScore u x ≤ c := by
      intro u hu_lo hu_hi
      have hu_pos : 0 < u := by linarith
      set y := (1 - u) / u
      have hy0 : 0 ≤ y := div_nonneg (by linarith) hu_pos.le
      have hy1 : y ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
      by_cases hgap : y ≤ a ∨ b ≤ y
      · refine ⟨-y, ?_, ?_⟩
        · rw [spectralSet_iff_sq hε0 hε1]
          refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rcases hgap with hya | hyb
          · left; nlinarith [adaptiveA_nonneg ε]
          · right; nlinarith [adaptiveB_nonneg ε]
        · have hzero : 1 - u + u * (-y) = 0 := by
            have huy : u * y = 1 - u := mul_div_cancel₀ (1 - u) (ne_of_gt hu_pos)
            linarith
          have hle : angleScore u (-y) ≤ |1 - u + u * (-y)| := min_le_right _ _
          rw [hzero, abs_zero] at hle
          exact hle.trans hc_bounds.1.le
      · push Not at hgap
        rcases hgap with ⟨hay, hyb⟩
        have hua : u * a < 1 - u := by
          have := (lt_div_iff₀ hu_pos).mp hay
          linarith
        have hub : 1 - u < u * b := by
          have := (div_lt_iff₀ hu_pos).mp hyb
          linarith
        by_cases hut : u ≤ t
        · refine ⟨-b, neg_adaptiveB_mem_spectralSet hε0 hε1, ?_⟩
          have hle : angleScore u (-b) ≤ |1 - u + u * (-b)| := min_le_right _ _
          have hneg : 1 - u + u * (-b) < 0 := by linarith
          rw [abs_of_neg hneg] at hle
          have hbound : -(1 - u + u * (-b)) ≤ c := by
            nlinarith [adaptiveB_nonneg ε, hut, hid2]
          exact hle.trans hbound
        · push Not at hut
          refine ⟨-a, neg_adaptiveA_mem_spectralSet hε0 hε1, ?_⟩
          have hle : angleScore u (-a) ≤ |1 - u + u * (-a)| := min_le_right _ _
          have hpos : 0 < 1 - u + u * (-a) := by linarith
          rw [abs_of_pos hpos] at hle
          have hbound : 1 - u + u * (-a) ≤ c := by
            nlinarith [adaptiveA_nonneg ε, hut, hid1]
          exact hle.trans hbound
    intro u ⟨hu0, hu1⟩
    by_cases hhalf : 1 / 2 ≤ u
    · exact h_half u hhalf hu1
    · obtain ⟨x, hxS, hxle⟩ := h_half (1 - u) (by linarith) (by linarith)
      rw [angleScore_symm] at hxle
      exact ⟨x, hxS, hxle⟩

/-! ### Unitarity and transition-matrix identities for `adaptiveUnitary` -/

lemma adaptiveUnitary_conjTranspose {ι : Type*} [DecidableEq ι]
    {ε : ℝ} (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) :
    (adaptiveUnitary ε W)ᴴ =
      (Real.sqrt (adaptiveWeight ε) : ℂ) • (1 : Matrix ι ι ℂ) -
        (Complex.I * (Real.sqrt (1 - adaptiveWeight ε) : ℂ)) • W := by
  unfold adaptiveUnitary
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hWherm]
  have hstar_r : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by simp
  have hstar_ir : ∀ r : ℝ, star (Complex.I * (r : ℂ)) = -(Complex.I * (r : ℂ)) := fun r => by
    simp [star_mul, mul_comm]
  rw [hstar_r, hstar_ir, neg_smul, ← sub_eq_add_neg]

theorem adaptiveUnitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1) :
    (adaptiveUnitary ε W)ᴴ * adaptiveUnitary ε W = 1 := by
  obtain ⟨ht0, ht1⟩ := adaptiveWeight_bounds hε0 hε1
  have hWsq : W * W = 1 := by rwa [hWherm] at hWunit
  have hst : ((Real.sqrt (adaptiveWeight ε) : ℝ) : ℂ) * ((Real.sqrt (adaptiveWeight ε) : ℝ) : ℂ) =
      (adaptiveWeight ε : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht0.le
  have hs1t : ((Real.sqrt (1 - adaptiveWeight ε) : ℝ) : ℂ) *
      ((Real.sqrt (1 - adaptiveWeight ε) : ℝ) : ℂ) = ((1 - adaptiveWeight ε : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  rw [adaptiveUnitary_conjTranspose W hWherm]
  unfold adaptiveUnitary
  rw [sub_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hWsq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    (Real.sqrt (adaptiveWeight ε) : ℂ) * (Real.sqrt (adaptiveWeight ε) : ℂ) * (1 : Matrix ι ι ℂ) i j +
      Complex.I * (Real.sqrt (1 - adaptiveWeight ε) : ℂ) * (Real.sqrt (adaptiveWeight ε) : ℂ) * W i j -
      ((Real.sqrt (adaptiveWeight ε) : ℂ) * (Complex.I * (Real.sqrt (1 - adaptiveWeight ε) : ℂ)) * W i j +
        Complex.I * (Real.sqrt (1 - adaptiveWeight ε) : ℂ) *
          (Complex.I * (Real.sqrt (1 - adaptiveWeight ε) : ℂ)) * (1 : Matrix ι ι ℂ) i j)
      = ((Real.sqrt (adaptiveWeight ε) : ℂ) * (Real.sqrt (adaptiveWeight ε) : ℂ) -
          (Complex.I * Complex.I) *
            ((Real.sqrt (1 - adaptiveWeight ε) : ℂ) * (Real.sqrt (1 - adaptiveWeight ε) : ℂ))) *
          (1 : Matrix ι ι ℂ) i j := by ring
    _ = ((adaptiveWeight ε : ℂ) - (-1) * ((1 - adaptiveWeight ε : ℝ) : ℂ)) *
          (1 : Matrix ι ι ℂ) i j := by rw [hst, hs1t, hI2]
    _ = (1 : Matrix ι ι ℂ) i j := by push_cast; ring

theorem sqModMat_adaptiveUnitary {ι : Type*} [DecidableEq ι]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) :
    sqModMat (adaptiveUnitary ε W) =
      adaptiveWeight ε • (1 : Matrix ι ι ℝ) + (1 - adaptiveWeight ε) • sqModMat W := by
  obtain ⟨ht0, ht1⟩ := adaptiveWeight_bounds hε0 hε1
  ext i j
  simp only [sqModMat, adaptiveUnitary, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hdiag_star : star (W i i) = W i i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hWherm i) i
    have him : (W i i).im = 0 := Complex.conj_eq_iff_im.mp hdiag_star
    simp only [Matrix.one_apply_eq, mul_one]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, him]
    have hst : Real.sqrt (adaptiveWeight ε) * Real.sqrt (adaptiveWeight ε) = adaptiveWeight ε :=
      Real.mul_self_sqrt ht0.le
    have hs1t : Real.sqrt (1 - adaptiveWeight ε) * Real.sqrt (1 - adaptiveWeight ε) =
        1 - adaptiveWeight ε := Real.mul_self_sqrt (by linarith)
    nlinarith [hst, hs1t]
  · simp only [Matrix.one_apply_ne hij, mul_zero, zero_add]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by linarith)]

theorem sqModMat_conjTranspose_mul_adaptiveUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1) :
    sqModMat (Wᴴ * adaptiveUnitary ε W) =
      (1 - adaptiveWeight ε) • (1 : Matrix ι ι ℝ) + adaptiveWeight ε • sqModMat W := by
  obtain ⟨ht0, ht1⟩ := adaptiveWeight_bounds hε0 hε1
  have hWsq : W * W = 1 := by rwa [hWherm] at hWunit
  have hWB : Wᴴ * adaptiveUnitary ε W =
      (Real.sqrt (adaptiveWeight ε) : ℂ) • W +
        (Complex.I * (Real.sqrt (1 - adaptiveWeight ε) : ℂ)) • (1 : Matrix ι ι ℂ) := by
    rw [hWherm]
    unfold adaptiveUnitary
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hWsq]
  rw [hWB]
  ext i j
  simp only [sqModMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hdiag_star : star (W i i) = W i i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hWherm i) i
    have him : (W i i).im = 0 := Complex.conj_eq_iff_im.mp hdiag_star
    simp only [Matrix.one_apply_eq, mul_one]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, him]
    have hst : Real.sqrt (adaptiveWeight ε) * Real.sqrt (adaptiveWeight ε) = adaptiveWeight ε :=
      Real.mul_self_sqrt ht0.le
    have hs1t : Real.sqrt (1 - adaptiveWeight ε) * Real.sqrt (1 - adaptiveWeight ε) =
        1 - adaptiveWeight ε := Real.mul_self_sqrt (by linarith)
    nlinarith [hst, hs1t]
  · simp only [Matrix.one_apply_ne hij, mul_zero, add_zero, zero_add]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt ht0.le]

/-! ### Complexified squared-modulus matrix and commutator spectral bridge -/

/-- Complexification of `sqModMat W`. -/
noncomputable def sqModMatC {ι : Type*} (W : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => ((sqModMat W i j : ℝ) : ℂ)

lemma sqModMatC_isHermitian {ι : Type*} (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) :
    (sqModMatC W).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, sqModMatC, sqModMat, RCLike.star_def, Complex.conj_ofReal]
  have hsymm : ‖W j i‖ = ‖W i j‖ := by
    have h := congrFun (congrFun hWherm i) j
    simp only [Matrix.conjTranspose_apply] at h
    rw [← h, norm_star]
  rw [hsymm]

private lemma pinchOp_synth_of_symm_sqModMat {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (M : Matrix ι ι ℂ)
    (hM_eq : ∀ i j : ι, M i j = ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ))
    (hM_symm : ∀ i j : ι, M j i = M i j)
    (x : ι → ℂ) :
    pinchOp B (synth A x) = synth B (M *ᵥ x) ∧
    pinchOp A (synth B x) = synth A (M *ᵥ x) := by
  constructor
  · rw [pinchOp_eq_synth B]
    congr 1
    ext j
    unfold synth
    rw [inner_sum]
    simp only [inner_smul_right, inner_atom_atom_symm A B, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM_symm i j, hM_eq i j, mul_comm]
  · rw [pinchOp_eq_synth A]
    congr 1
    ext i
    unfold synth
    rw [inner_sum]
    simp only [inner_smul_right, inner_atom_atom A B, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM_eq i j, mul_comm]

private lemma synth_smul {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (c : ℂ) (x : ι → ℂ) :
    synth A (c • x) = c • synth A x := by
  unfold synth
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_smul]

/-- Commutator spectral bridge: every eigenvalue `λ` of `sqModMatC W` automatically lies in
`spectralSet ε = {x ∈ [-1, 1] : x²(1 - x²) ≤ ε²}`, with no mixing or extra spectral assumptions. -/
theorem sqModMatC_eigenvalue_mem_spectralSet
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1)
    {ε : ℝ} (_hε0 : 0 ≤ ε)
    (hcomm : ‖pinchOp (1 : Matrix ι ι ℂ) * pinchOp W - pinchOp W * pinchOp (1 : Matrix ι ι ℂ)‖ ≤ ε)
    (k : ι) :
    (sqModMatC_isHermitian W hWherm).eigenvalues k ∈ spectralSet ε := by
  have hI : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
  set hMC := sqModMatC_isHermitian W hWherm
  set b := hMC.eigenvectorBasis
  set lam : ℝ := hMC.eigenvalues k
  set x : ι → ℂ := ⇑(b k)
  set v := synth (1 : Matrix ι ι ℂ) x
  have hM_eq : ∀ i j : ι, sqModMatC W i j = ((‖((1 : Matrix ι ι ℂ)ᴴ * W) i j‖ ^ 2 : ℝ) : ℂ) := by
    intro i j
    simp [sqModMatC, sqModMat]
  have hM_symm : ∀ i j : ι, sqModMatC W j i = sqModMatC W i j := by
    intro i j
    have h := congrFun (congrFun hMC.eq i) j
    simpa [Matrix.conjTranspose_apply, sqModMatC, RCLike.star_def, Complex.conj_ofReal] using h
  have hx_norm_sq : ∑ i : ι, ‖x i‖ ^ 2 = 1 := by
    have hbk : ‖b k‖ = 1 := b.orthonormal.1 k
    have hsq : ‖b k‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := by
      simpa [x] using EuclideanSpace.norm_sq_eq (b k)
    rw [hbk, one_pow] at hsq
    exact hsq.symm
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
    rw [norm_synth_sq 1 hI x, hx_norm_sq]
  have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v, hv_norm_sq]
  have heig : sqModMatC W *ᵥ x = (lam : ℂ) • x := by
    have h := hMC.mulVec_eigenvectorBasis k
    ext i
    have hi := congrFun h i
    simpa [x, lam, Complex.real_smul] using hi
  have hEW_v : pinchOp W v = (lam : ℂ) • synth W x := by
    rw [(pinchOp_synth_of_symm_sqModMat 1 W (sqModMatC W) hM_eq hM_symm x).1, heig, synth_smul]
  have hE1_EW_v : pinchOp (1 : Matrix ι ι ℂ) (pinchOp W v) = ((lam : ℂ) * (lam : ℂ)) • v := by
    rw [hEW_v, map_smul, (pinchOp_synth_of_symm_sqModMat 1 W (sqModMatC W) hM_eq hM_symm x).2,
      heig, synth_smul, smul_smul]
  have hnorm_EW : ‖pinchOp W v‖ ^ 2 = lam ^ 2 := by
    rw [hEW_v, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_synth_sq W hWunit x, hx_norm_sq, mul_one]
  have hnorm_E1EW : ‖pinchOp (1 : Matrix ι ι ℂ) (pinchOp W v)‖ ^ 2 = lam ^ 4 := by
    rw [hE1_EW_v, norm_smul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hv_norm_sq, mul_one]
    ring
  have hcomm_v : (pinchOp (1 : Matrix ι ι ℂ) * pinchOp W - pinchOp W * pinchOp (1 : Matrix ι ι ℂ)) v =
      -(((1 : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι)) -
        pinchOp (1 : Matrix ι ι ℂ)) (pinchOp W v)) := by
    change pinchOp (1 : Matrix ι ι ℂ) (pinchOp W v) - pinchOp W (pinchOp (1 : Matrix ι ι ℂ) v) =
      -(pinchOp W v - pinchOp (1 : Matrix ι ι ℂ) (pinchOp W v))
    rw [pinchOp_synth 1 hI x]
    abel
  have hpyth := norm_sq_proj_add_compl (pinchOp_isSelfAdjoint (1 : Matrix ι ι ℂ))
    (pinchOp_mul_self 1 hI) (pinchOp W v)
  have hcomm_norm_sq :
      ‖(pinchOp (1 : Matrix ι ι ℂ) * pinchOp W - pinchOp W * pinchOp (1 : Matrix ι ι ℂ)) v‖ ^ 2 =
        lam ^ 2 * (1 - lam ^ 2) := by
    rw [hcomm_v, norm_neg]
    linarith [hpyth, hnorm_EW, hnorm_E1EW]
  have hnonneg : 0 ≤ lam ^ 2 * (1 - lam ^ 2) := by
    rw [← hcomm_norm_sq]
    exact sq_nonneg _
  have hlam_sq_le : lam ^ 2 ≤ 1 := by
    by_cases h0 : lam = 0
    · rw [h0]; norm_num
    · have hpos : 0 < lam ^ 2 := sq_pos_of_ne_zero h0
      nlinarith
  have hlam_Icc : lam ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (lam + 1), sq_nonneg (lam - 1)]
  have hle_eps : ‖(pinchOp (1 : Matrix ι ι ℂ) * pinchOp W -
      pinchOp W * pinchOp (1 : Matrix ι ι ℂ)) v‖ ≤ ε := by
    calc
      ‖(pinchOp (1 : Matrix ι ι ℂ) * pinchOp W -
          pinchOp W * pinchOp (1 : Matrix ι ι ℂ)) v‖
          ≤ ‖pinchOp (1 : Matrix ι ι ℂ) * pinchOp W -
              pinchOp W * pinchOp (1 : Matrix ι ι ℂ)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖pinchOp (1 : Matrix ι ι ℂ) * pinchOp W -
              pinchOp W * pinchOp (1 : Matrix ι ι ℂ)‖ := by rw [hv_norm, mul_one]
      _ ≤ ε := hcomm
  have hgap : lam ^ 2 * (1 - lam ^ 2) ≤ ε ^ 2 := by
    rw [← hcomm_norm_sq]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hle_eps]
  exact ⟨hlam_Icc, hgap⟩

/-! ### Eigenbasis ℓ² singular-value lower bound -/

private lemma norm_mulVec_affine_ge
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W)
    (α β c : ℝ) (hc0 : 0 ≤ c)
    (hspec : ∀ k : ι, c ≤ |α + β * (sqModMatC_isHermitian W hWherm).eigenvalues k|)
    (x : ι → ℂ) :
    c ^ 2 * (∑ i : ι, ‖x i‖ ^ 2) ≤
      ∑ i : ι, ‖(((α : ℂ) • (1 : Matrix ι ι ℂ) + (β : ℂ) • sqModMatC W) *ᵥ x) i‖ ^ 2 := by
  set hMC := sqModMatC_isHermitian W hWherm
  set b := hMC.eigenvectorBasis
  set N : Matrix ι ι ℂ := (α : ℂ) • (1 : Matrix ι ι ℂ) + (β : ℂ) • sqModMatC W
  set u : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  set w : EuclideanSpace ℂ ι := WithLp.toLp 2 (N *ᵥ x)
  have hNHerm : Nᴴ = N := by
    simp only [N, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hMC.eq, RCLike.star_def, Complex.conj_ofReal]
  have hinner : ∀ k : ι,
      ⟪b k, w⟫_ℂ = ((α + β * hMC.eigenvalues k : ℝ) : ℂ) * ⟪b k, u⟫_ℂ := by
    intro k
    have heigN : N *ᵥ ⇑(b k) = ((α + β * hMC.eigenvalues k : ℝ) : ℂ) • ⇑(b k) := by
      have heigM : sqModMatC W *ᵥ ⇑(b k) = (hMC.eigenvalues k : ℂ) • ⇑(b k) := by
        have h := hMC.mulVec_eigenvectorBasis k
        ext i
        have hi := congrFun h i
        simpa [Complex.real_smul] using hi
      simp only [N, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heigM, smul_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hdot : ⟪b k, w⟫_ℂ = dotProduct (star ⇑(b k)) (N *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hdot2 : dotProduct (star ⇑(b k)) (N *ᵥ x) = dotProduct (star (N *ᵥ ⇑(b k))) x := by
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hNHerm]
    have hdot3 : dotProduct (star ⇑(b k)) x = ⟪b k, u⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hdot, hdot2, heigN, star_smul, RCLike.star_def, Complex.conj_ofReal, smul_dotProduct,
      smul_eq_mul, hdot3]
  have hu_parseval : ∑ k : ι, ‖⟪b k, u⟫_ℂ‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right u
    have h2 : ‖u‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := by
      simpa [u] using EuclideanSpace.norm_sq_eq u
    linarith
  have hw_parseval : ∑ k : ι, ‖⟪b k, w⟫_ℂ‖ ^ 2 = ∑ i : ι, ‖(N *ᵥ x) i‖ ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right w
    have h2 : ‖w‖ ^ 2 = ∑ i : ι, ‖(N *ᵥ x) i‖ ^ 2 := by
      simpa [w] using EuclideanSpace.norm_sq_eq w
    linarith
  rw [← hu_parseval, ← hw_parseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hinner k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  have hsq : c ^ 2 ≤ |α + β * hMC.eigenvalues k| ^ 2 := by
    nlinarith [mul_self_le_mul_self hc0 (hspec k)]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

private lemma frame_bounds_of_affine_sqModMat
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B W : Matrix ι ι ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hWherm : Wᴴ = W)
    (α β c : ℝ) (hc0 : 0 ≤ c)
    (hM : sqModMat (Aᴴ * B) = α • (1 : Matrix ι ι ℝ) + β • sqModMat W)
    (hspec : ∀ k : ι, c ≤ |α + β * (sqModMatC_isHermitian W hWherm).eigenvalues k|) :
    (∀ v : EuclideanSpace ℂ (ι × ι), c * ‖pinchOp A v‖ ≤ ‖pinchOp B (pinchOp A v)‖) ∧
    (∀ v : EuclideanSpace ℂ (ι × ι), c * ‖pinchOp B v‖ ≤ ‖pinchOp A (pinchOp B v)‖) := by
  set N : Matrix ι ι ℂ := (α : ℂ) • (1 : Matrix ι ι ℂ) + (β : ℂ) • sqModMatC W
  have hN_eq : ∀ i j : ι, N i j = ((‖(Aᴴ * B) i j‖ ^ 2 : ℝ) : ℂ) := by
    intro i j
    have hij := congrFun (congrFun hM i) j
    simp only [sqModMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
    simp only [N, sqModMatC, sqModMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hij]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  have hN_symm : ∀ i j : ι, N j i = N i j := by
    intro i j
    have hMC := sqModMatC_isHermitian W hWherm
    have h := congrFun (congrFun hMC.eq i) j
    have hMji : sqModMatC W j i = sqModMatC W i j := by
      simpa [Matrix.conjTranspose_apply, sqModMatC, RCLike.star_def, Complex.conj_ofReal] using h
    simp only [N, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hMji]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  constructor
  · intro v
    set x : ι → ℂ := fun i => ⟪atom A i, v⟫_ℂ
    have hAv : pinchOp A v = synth A x := pinchOp_eq_synth A v
    rw [hAv, (pinchOp_synth_of_symm_sqModMat A B N hN_eq hN_symm x).1]
    have hsq := norm_mulVec_affine_ge W hWherm α β c hc0 hspec x
    rw [← norm_synth_sq A hA x, ← norm_synth_sq B hB (N *ᵥ x)] at hsq
    nlinarith [sq_nonneg (‖synth B (N *ᵥ x)‖ - c * ‖synth A x‖),
      norm_nonneg (synth B (N *ᵥ x)), mul_nonneg hc0 (norm_nonneg (synth A x))]
  · intro v
    set y : ι → ℂ := fun i => ⟪atom B i, v⟫_ℂ
    have hBv : pinchOp B v = synth B y := pinchOp_eq_synth B v
    rw [hBv, (pinchOp_synth_of_symm_sqModMat A B N hN_eq hN_symm y).2]
    have hsq := norm_mulVec_affine_ge W hWherm α β c hc0 hspec y
    rw [← norm_synth_sq B hB y, ← norm_synth_sq A hA (N *ᵥ y)] at hsq
    nlinarith [sq_nonneg (‖synth A (N *ᵥ y)‖ - c * ‖synth B y‖),
      norm_nonneg (synth A (N *ᵥ y)), mul_nonneg hc0 (norm_nonneg (synth B y))]

/-! ### Theorem 2: Commutator-only adaptive Hermitian pinching repair -/

/-- For every finite nonempty index type `ι`, every complex Hermitian unitary `W`
(`Wᴴ = W`, `Wᴴ * W = 1`), and every `0 ≤ ε < 1/2`, assuming **only** the Hilbert-Schmidt
commutator bound `‖E_I E_W - E_W E_I‖ ≤ ε` (with no mixing, connectivity, or extra spectral
hypotheses), the adaptive asymmetric unitary interpolation
`B = √t • I + i √(1 - t) • W` is unitary and achieves the strict `< 1` two-sided repair bound
`max ‖E_I - E_B‖ ‖E_W - E_B‖ ≤ √(1 - c²) < 1`. -/
theorem adaptive_hermitian_pinching_repair
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hcomm : ‖pinchOp (1 : Matrix ι ι ℂ) * pinchOp W -
      pinchOp W * pinchOp (1 : Matrix ι ι ℂ)‖ ≤ ε) :
    let B := adaptiveUnitary ε W
    let c := adaptiveMargin ε
    Bᴴ * B = 1 ∧
    max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp W - pinchOp B‖ ≤
      Real.sqrt (1 - c ^ 2) ∧
    Real.sqrt (1 - c ^ 2) < 1 := by
  dsimp only
  set B := adaptiveUnitary ε W
  set t := adaptiveWeight ε
  set c := adaptiveMargin ε
  have hI : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
  have hB : Bᴴ * B = 1 := adaptiveUnitary_conjTranspose_mul hε0 hε1 W hWherm hWunit
  obtain ⟨⟨⟨hc0, hc1⟩, _ht⟩, hminimax_lo, _hminimax_hi⟩ :=
    adaptive_angle_spectral_minimax hε0 hε1
  have hspec1 : ∀ k : ι, c ≤ |t + (1 - t) * (sqModMatC_isHermitian W hWherm).eigenvalues k| := by
    intro k
    have hmem := sqModMatC_eigenvalue_mem_spectralSet W hWherm hWunit hε0 hcomm k
    exact (hminimax_lo _ hmem).trans (min_le_left _ _)
  have hspec2 : ∀ k : ι, c ≤ |(1 - t) + t * (sqModMatC_isHermitian W hWherm).eigenvalues k| := by
    intro k
    have hmem := sqModMatC_eigenvalue_mem_spectralSet W hWherm hWunit hε0 hcomm k
    have hle := (hminimax_lo _ hmem).trans (min_le_right _ _)
    simpa only [add_assoc] using hle
  have hM1B : sqModMat ((1 : Matrix ι ι ℂ)ᴴ * B) =
      t • (1 : Matrix ι ι ℝ) + (1 - t) • sqModMat W := by
    simpa using sqModMat_adaptiveUnitary hε0 hε1 W hWherm
  have hMWB : sqModMat (Wᴴ * B) =
      (1 - t) • (1 : Matrix ι ι ℝ) + t • sqModMat W :=
    sqModMat_conjTranspose_mul_adaptiveUnitary hε0 hε1 W hWherm hWunit
  obtain ⟨hB1, h1B⟩ := frame_bounds_of_affine_sqModMat 1 B W hI hB hWherm t (1 - t) c hc0.le
    hM1B hspec1
  obtain ⟨hBW, hWB⟩ := frame_bounds_of_affine_sqModMat W B W hWunit hB hWherm (1 - t) t c hc0.le
    hMWB hspec2
  have hdist1 : ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ≤ Real.sqrt (1 - c ^ 2) :=
    norm_sub_le_of_projection_frame_bounds
      (pinchOp_isSelfAdjoint 1) (pinchOp_isSelfAdjoint B)
      (pinchOp_mul_self 1 hI) (pinchOp_mul_self B hB)
      hc0.le hc1.le hB1 h1B
  have hdistW : ‖pinchOp W - pinchOp B‖ ≤ Real.sqrt (1 - c ^ 2) :=
    norm_sub_le_of_projection_frame_bounds
      (pinchOp_isSelfAdjoint W) (pinchOp_isSelfAdjoint B)
      (pinchOp_mul_self W hWunit) (pinchOp_mul_self B hB)
      hc0.le hc1.le hBW hWB
  have hlt1 : Real.sqrt (1 - c ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    nlinarith [sq_pos_of_pos hc0]
  exact ⟨hB, max_le hdist1 hdistW, hlt1⟩

end HelperAdaptive
