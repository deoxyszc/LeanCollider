import HelperResiduesCvx
import HelperResiduesLower
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Main Theorems 4 & 5: Pole-Hyperplane Irredundancy & Classical Selberg Specialization

This module builds on the precompiled Theorems 1–3 (`HelperCore`, `HelperCartesian`,
`HelperResiduesBase`, `HelperResiduesLower`, `HelperResiduesCvx`) to prove:

1. **Main Theorem 4 (`posetSelberg_poleHyperplanes_irredundant`)**:
   Every wall `w : Wall P` (upper, lower, or order-convex collision) admits an explicit real
   interior point `p₀` with `wallFunctional w p₀ = 0`, `∀ w' ≠ w, 0 < (wallFunctional w' p₀).re`,
   strictly positive real residue `0 < (wallResidueValue w p₀).re`, `posetSelbergEntire P p₀ ≠ 0`,
   and a genuine unremovable simple pole along every transverse complex direction `v`
   (`Tendsto (fun z ↦ ‖posetSelbergExt P (p₀ + z • v)‖) (𝓝[≠] 0) atTop` and `¬ ContinuousAt`).

2. **Main Theorem 5 (`selberg_entire_regularization` & `selberg2_collision_residue`)**:
   Specializing `P` to the discrete antichain `AntichainPoset n` recovers the global entire
   regularization of the classical complex Selberg integral, and at `n = 2`, `θ = -1/2`
   (`Re σ > 1/2`, `Re τ > 1/2`), proves the exact collision-wall residue
   `lim_{z → 0, z ≠ 0} (2 * z) * selbergExt 2 σ τ (-1/2 + z) = 2 * Complex.betaIntegral (2σ - 1) (2τ - 1) = 2 * Γ(2σ - 1) * Γ(2τ - 1) / Γ(2σ + 2τ - 2)`.
-/

open MeasureTheory Filter Topology Set
open scoped BigOperators Classical

namespace PosetSelbergMeromorphic

/-! ### Part 1: Strict positivity of real-parameter `posetSelbergIntegralℂ` -/

/-- A parameter `p : ParamSpace P` is real-valued if all its coordinates have zero imaginary part. -/
def IsRealParam {P : Type*} (p : ParamSpace P) : Prop :=
  (∀ x, (p.1 x).im = 0) ∧ (∀ x, (p.2.1 x).im = 0) ∧ (∀ x y, (p.2.2 x y).im = 0)

lemma IsRealParam.upperOuter {P : Type*} [Fintype P] [DecidableEq P]
    {U : Finset P} {p : ParamSpace P} (hp : IsRealParam p) :
    IsRealParam (upperOuterParam U p) := by
  refine ⟨fun v ↦ ?_, fun v ↦ hp.2.1 v.1, fun v₁ v₂ ↦ hp.2.2 v₁.1 v₂.1⟩
  simp [upperOuterParam, hp.1 v.1, hp.2.2]

lemma IsRealParam.upperInner {P : Type*} [Fintype P] [DecidableEq P]
    {U : Finset P} {m : P} {p : ParamSpace P} (hp : IsRealParam p) :
    IsRealParam (upperInnerParam U m p) := by
  refine ⟨fun u ↦ hp.1 u.1, fun u ↦ ?_, fun u₁ u₂ ↦ hp.2.2 u₁.1 u₂.1⟩
  simp [upperInnerParam, hp.2.2]

lemma IsRealParam.lowerOuter {P : Type*} [Fintype P] [DecidableEq P]
    {D : Finset P} {p : ParamSpace P} (hp : IsRealParam p) :
    IsRealParam (lowerOuterParam D p) := by
  refine ⟨fun v ↦ hp.1 v.1, fun v ↦ ?_, fun v₁ v₂ ↦ hp.2.2 v₁.1 v₂.1⟩
  simp [lowerOuterParam, hp.2.1 v.1, hp.2.2]

lemma IsRealParam.lowerInner {P : Type*} [Fintype P] [DecidableEq P]
    {D : Finset P} {m : P} {p : ParamSpace P} (hp : IsRealParam p) :
    IsRealParam (lowerInnerParam D m p) := by
  refine ⟨fun d ↦ ?_, fun d ↦ hp.2.1 d.1, fun d₁ d₂ ↦ hp.2.2 d₁.1 d₂.1⟩
  simp [lowerInnerParam, hp.2.2]

lemma IsRealParam.cvxOuter {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) {p : ParamSpace P} (hp : IsRealParam p) :
    IsRealParam (cvxOuterParam K hK p) := by
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q₁ q₂ ↦ ?_⟩
  · rcases q with ⟨_ | v⟩
    · simp [cvxOuterParam, hp.1, hp.2.2]
    · simp [cvxOuterParam, hp.1 v.1]
  · rcases q with ⟨_ | v⟩
    · simp [cvxOuterParam, hp.2.1, hp.2.2]
    · simp [cvxOuterParam, hp.2.1 v.1]
  · rcases q₁ with ⟨_ | v₁⟩ <;> rcases q₂ with ⟨_ | v₂⟩ <;>
      simp [cvxOuterParam, hp.2.2]

lemma IsRealParam.cvxInner {P : Type*} [Fintype P] [DecidableEq P]
    {K : Finset P} {m M : P} {p : ParamSpace P} (hp : IsRealParam p) :
    IsRealParam (cvxInnerParam K m M p) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x₁ x₂ ↦ hp.2.2 x₁.1 x₂.1⟩
  · simp [cvxInnerParam, hp.2.2]
  · simp [cvxInnerParam, hp.2.2]

/-- The order polytope of any finite partial order is open and nonempty, hence has strictly
positive Lebesgue measure. -/
lemma orderPolytope_isOpen {P : Type*} [Fintype P] [PartialOrder P] :
    IsOpen (MultipleZeta.orderPolytope P) := by
  have heq : MultipleZeta.orderPolytope P =
      (⋂ x : P, {t : P → ℝ | 0 < t x}) ∩ (⋂ x : P, {t : P → ℝ | t x < 1}) ∩
      (⋂ x : P, ⋂ y : P, if x < y then {t : P → ℝ | t y < t x} else Set.univ) := by
    ext t
    simp only [MultipleZeta.mem_orderPolytope_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun x ↦ (h1 x).1, fun x ↦ (h1 x).2⟩, fun x y ↦ ?_⟩
      split_ifs with hxy
      · exact h2 y x hxy
      · trivial
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun x ↦ ⟨h1 x, h2 x⟩, fun x y hxy ↦ ?_⟩
      have h := h3 y x
      simp only [hxy, ↓reduceIte] at h
      exact h
  rw [heq]
  refine ((isOpen_iInter_of_finite fun x ↦ isOpen_lt continuous_const (continuous_apply x)).inter
    (isOpen_iInter_of_finite fun x ↦ isOpen_lt (continuous_apply x) continuous_const)).inter
    (isOpen_iInter_of_finite fun x ↦ isOpen_iInter_of_finite fun y ↦ ?_)
  split_ifs
  · exact isOpen_lt (continuous_apply y) (continuous_apply x)
  · exact isOpen_univ

lemma orderPolytope_nonempty {P : Type*} [Fintype P] [PartialOrder P] :
    (MultipleZeta.orderPolytope P).Nonempty := by
  classical
  let f : P → ℝ := fun x ↦
    ((Finset.univ.filter (fun y : P ↦ x ≤ y)).card : ℝ) / ((Fintype.card P : ℝ) + 1)
  refine ⟨f, MultipleZeta.mem_orderPolytope_iff.mpr ⟨fun x ↦ ?_, fun {x y} hxy ↦ ?_⟩⟩
  · have hpos : (0 : ℝ) < (Fintype.card P : ℝ) + 1 := by positivity
    have hcard_pos : 0 < (Finset.univ.filter (fun y : P ↦ x ≤ y)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩⟩
    have hcard_le : (Finset.univ.filter (fun y : P ↦ x ≤ y)).card ≤ Fintype.card P :=
      Finset.card_le_univ _
    refine ⟨div_pos (Nat.cast_pos.mpr hcard_pos) hpos, ?_⟩
    rw [div_lt_one hpos]
    have : ((Finset.univ.filter (fun y : P ↦ x ≤ y)).card : ℝ) ≤ (Fintype.card P : ℝ) :=
      Nat.cast_le.mpr hcard_le
    linarith
  · have hpos : (0 : ℝ) < (Fintype.card P : ℝ) + 1 := by positivity
    refine div_lt_div_of_pos_right (Nat.cast_lt.mpr ?_) hpos
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact le_trans hxy.le hz
    · have hy : y ∈ Finset.univ.filter (fun z : P ↦ y ≤ z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl⟩
      rw [← heq] at hy
      have hle : x ≤ y := (Finset.mem_filter.mp hy).2
      exact hxy.not_ge hle

lemma volume_orderPolytope_pos {P : Type*} [Fintype P] [PartialOrder P] :
    0 < volume (MultipleZeta.orderPolytope P) :=
  orderPolytope_isOpen.measure_pos volume orderPolytope_nonempty

/-- For a real-valued parameter `p ∈ posetSelbergTube P`, `posetSelbergIntegralℂ P p` is a
strictly positive real number (zero imaginary part and strictly positive real part). -/
lemma posetSelbergIntegralℂ_pos_of_real {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {p : ParamSpace P} (hreal : IsRealParam p) (htube : p ∈ posetSelbergTube P) :
    (posetSelbergIntegralℂ P p).im = 0 ∧ 0 < (posetSelbergIntegralℂ P p).re := by
  have hintℂ : IntegrableOn (posetSelbergKernelℂ P p) (MultipleZeta.orderPolytope P) volume :=
    (integrableOn_orderPolytope_selbergℂ_iff p).mpr htube
  have hae_ne : ∀ᵐ t ∂(volume.restrict (MultipleZeta.orderPolytope P)),
      ∀ x y : P, x ≠ y → t x ≠ t y := by
    have hnull : volume (⋃ pq ∈ (Finset.univ : Finset P).offDiag,
        {t : P → ℝ | t pq.1 = t pq.2}) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun pq hpq ↦
        MultipleZeta.measure_diag_eq_zero (Finset.mem_offDiag.mp hpq).2.2
    exact ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull) |>.mono fun t ht x y hxy hEq ↦
      ht (Set.mem_biUnion (x := (x, y))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩) hEq)
  have hofReal_cpow : ∀ {r : ℝ} (_hr : 0 < r) {z : ℂ} (_hz : z.im = 0),
      (r : ℂ) ^ z = ((r ^ z.re : ℝ) : ℂ) := fun {r} hr {z} hz ↦ by
    have hzeq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
    rw [hzeq, ← Complex.ofReal_cpow hr.le]; simp
  let aR : P → ℝ := fun x ↦ (p.1 x).re
  let bR : P → ℝ := fun x ↦ (p.2.1 x).re
  let cR : P → P → ℝ := fun x y ↦ (p.2.2 x y).re
  have hkernel_eq : ∀ᵐ t ∂(volume.restrict (MultipleZeta.orderPolytope P)),
      posetSelbergKernelℂ P p t = ((posetSelbergKernelℝ P aR bR cR t : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem (measurableSet_orderPolytope P), hae_ne] with t ht hne
    have h01 := (MultipleZeta.mem_orderPolytope_iff.mp ht).1
    have hA : (∏ x : P, (t x : ℂ) ^ (p.1 x - 1) * ((1 - t x : ℝ) : ℂ) ^ (p.2.1 x - 1)) =
        (((∏ x : P, (t x) ^ (aR x - 1) * (1 - t x) ^ (bR x - 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [Complex.ofReal_mul]
      have h1 : (t x : ℂ) ^ (p.1 x - 1) = (((t x) ^ (aR x - 1) : ℝ) : ℂ) := by
        have him : (p.1 x - 1).im = 0 := by simp [hreal.1 x]
        have hre : (p.1 x - 1).re = aR x - 1 := by simp [aR]
        rw [← hre]; exact hofReal_cpow (h01 x).1 him
      have h2 : ((1 - t x : ℝ) : ℂ) ^ (p.2.1 x - 1) = (((1 - t x) ^ (bR x - 1) : ℝ) : ℂ) := by
        have him : (p.2.1 x - 1).im = 0 := by simp [hreal.2.1 x]
        have hre : (p.2.1 x - 1).re = bR x - 1 := by simp [bR]
        rw [← hre]; exact hofReal_cpow (sub_pos.mpr (h01 x).2) him
      rw [h1, h2]
    have hB : (∏ pq ∈ (Finset.univ : Finset P).offDiag,
          ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ p.2.2 pq.1 pq.2) =
        (((∏ pq ∈ (Finset.univ : Finset P).offDiag,
          |t pq.1 - t pq.2| ^ cR pq.1 pq.2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun pq hpq ↦ ?_
      have hpos : 0 < |t pq.1 - t pq.2| :=
        abs_pos.mpr (sub_ne_zero.mpr (hne pq.1 pq.2 (Finset.mem_offDiag.mp hpq).2.2))
      exact hofReal_cpow hpos (hreal.2.2 pq.1 pq.2)
    unfold posetSelbergKernelℂ posetSelbergKernelℝ
    rw [hA, hB, ← Complex.ofReal_mul]
  have hint_eq : posetSelbergIntegralℂ P p =
      ((∫ t in MultipleZeta.orderPolytope P, posetSelbergKernelℝ P aR bR cR t : ℝ) : ℂ) := by
    unfold posetSelbergIntegralℂ
    rw [MeasureTheory.integral_congr_ae hkernel_eq]
    exact integral_ofReal
  rw [hint_eq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hintℝ : IntegrableOn (posetSelbergKernelℝ P aR bR cR)
      (MultipleZeta.orderPolytope P) volume := by
    have hnorm : Integrable (fun t ↦ ‖posetSelbergKernelℂ P p t‖)
        (volume.restrict (MultipleZeta.orderPolytope P)) := hintℂ.norm
    refine hnorm.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_orderPolytope P), hkernel_eq] with t ht hkeq
    have h01 := (MultipleZeta.mem_orderPolytope_iff.mp ht).1
    have hpos_k : 0 ≤ posetSelbergKernelℝ P aR bR cR t := by
      unfold posetSelbergKernelℝ
      exact mul_nonneg (Finset.prod_nonneg fun x _ ↦ mul_nonneg
        (Real.rpow_nonneg (h01 x).1.le _) (Real.rpow_nonneg (sub_pos.mpr (h01 x).2).le _))
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    rw [hkeq, Complex.norm_real, Real.norm_of_nonneg hpos_k]
  have hpos_ae : ∀ᵐ t ∂(volume.restrict (MultipleZeta.orderPolytope P)),
      0 < posetSelbergKernelℝ P aR bR cR t := by
    filter_upwards [ae_restrict_mem (measurableSet_orderPolytope P), hae_ne] with t ht hne
    have h01 := (MultipleZeta.mem_orderPolytope_iff.mp ht).1
    unfold posetSelbergKernelℝ
    refine mul_pos (Finset.prod_pos fun x _ ↦ mul_pos
      (Real.rpow_pos_of_pos (h01 x).1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr (h01 x).2) _))
      (Finset.prod_pos fun pq hpq ↦ Real.rpow_pos_of_pos
        (abs_pos.mpr (sub_ne_zero.mpr (hne pq.1 pq.2 (Finset.mem_offDiag.mp hpq).2.2))) _)
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (MultipleZeta.orderPolytope P)]
      posetSelbergKernelℝ P aR bR cR := hpos_ae.mono fun _ h ↦ h.le
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg_ae hintℝ]
  have hsupp : Function.support (posetSelbergKernelℝ P aR bR cR) =ᵐ[
      volume.restrict (MultipleZeta.orderPolytope P)] Set.univ := by
    filter_upwards [hpos_ae] with t ht
    simp [Function.mem_support, ht.ne']
  rw [MeasureTheory.measure_congr hsupp, Measure.restrict_apply_univ]
  exact volume_orderPolytope_pos

/-! ### Part 2: Nonemptiness of minimal/maximal index sets and explicit wall interior points -/

lemma upperMinFinset_nonempty {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {U : Finset P} (hU : U.Nonempty) : (upperMinFinset U).Nonempty := by
  obtain ⟨m, hmU, hmin⟩ := U.exists_min_image (fun x ↦ (U.filter (· ≤ x)).card) hU
  refine ⟨m, ?_⟩
  simp only [upperMinFinset, Finset.mem_filter]
  refine ⟨hmU, fun x hx hle ↦ ?_⟩
  by_contra hne
  have hss : U.filter (· ≤ x) ⊂ U.filter (· ≤ m) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
      le_trans (Finset.mem_filter.mp hz).2 hle⟩, fun heq ↦ ?_⟩
    have hm_in : m ∈ U.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hmU, le_rfl⟩
    rw [← heq] at hm_in
    exact hne (le_antisymm hle (Finset.mem_filter.mp hm_in).2)
  exact absurd (Finset.card_lt_card hss) (not_lt.mpr (hmin x hx))

lemma lowerMaxFinset_nonempty {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {D : Finset P} (hD : D.Nonempty) : (lowerMaxFinset D).Nonempty := by
  obtain ⟨M, hMD, hmax⟩ := D.exists_min_image (fun x ↦ (D.filter (x ≤ ·)).card) hD
  refine ⟨M, ?_⟩
  simp only [lowerMaxFinset, Finset.mem_filter]
  refine ⟨hMD, fun x hx hle ↦ ?_⟩
  by_contra hne
  have hss : D.filter (x ≤ ·) ⊂ D.filter (M ≤ ·) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
      le_trans hle (Finset.mem_filter.mp hz).2⟩, fun heq ↦ ?_⟩
    have hM_in : M ∈ D.filter (M ≤ ·) := Finset.mem_filter.mpr ⟨hMD, le_rfl⟩
    rw [← heq] at hM_in
    exact hne (le_antisymm (Finset.mem_filter.mp hM_in).2 hle)
  exact absurd (Finset.card_lt_card hss) (not_lt.mpr (hmax x hx))

lemma cvxMinMaxFinset_nonempty {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {K : Finset P} (hK : 2 ≤ K.card) : (cvxMinMaxFinset K).Nonempty := by
  by_cases hcomp : ∃ x ∈ K, ∃ y ∈ K, x < y
  · obtain ⟨x, hxK, y, hyK, hxy⟩ := hcomp
    let Smin := K.filter (fun z ↦ z ≤ x)
    have hSmin : Smin.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxK, le_rfl⟩⟩
    obtain ⟨m, hmS⟩ := upperMinFinset_nonempty hSmin
    simp only [upperMinFinset, Finset.mem_filter] at hmS
    have hmS_mem : m ∈ Smin := hmS.1
    have hm_min := hmS.2
    have hmK : m ∈ K := (Finset.mem_filter.mp hmS_mem).1
    have hmx : m ≤ x := (Finset.mem_filter.mp hmS_mem).2
    let Smax := K.filter (fun z ↦ y ≤ z)
    have hSmax : Smax.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyK, le_rfl⟩⟩
    obtain ⟨M, hMS⟩ := lowerMaxFinset_nonempty hSmax
    simp only [lowerMaxFinset, Finset.mem_filter] at hMS
    have hMS_mem : M ∈ Smax := hMS.1
    have hM_max := hMS.2
    have hMK : M ∈ K := (Finset.mem_filter.mp hMS_mem).1
    have hyM : y ≤ M := (Finset.mem_filter.mp hMS_mem).2
    have hmM : m ≠ M := (lt_of_le_of_lt hmx (lt_of_lt_of_le hxy hyM)).ne
    refine ⟨(m, M), ?_⟩
    simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hmK, hMK⟩, hmM,
      fun z hzK hzm ↦ hm_min z (Finset.mem_filter.mpr ⟨hzK, le_trans hzm hmx⟩) hzm,
      fun z hzK hMz ↦ hM_max z (Finset.mem_filter.mpr ⟨hzK, le_trans hyM hMz⟩) hMz⟩
  · push_neg at hcomp
    obtain ⟨m, hmK, M, hMK, hmM⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    refine ⟨(m, M), ?_⟩
    simp only [cvxMinMaxFinset, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hmK, hMK⟩, hmM, fun z hzK hzm ↦ ?_, fun z hzK hMz ↦ ?_⟩
    · rcases eq_or_lt_of_le hzm with rfl | hlt
      · rfl
      · exact absurd hlt (hcomp z hzK m hmK)
    · rcases eq_or_lt_of_le hMz with rfl | hlt
      · rfl
      · exact absurd hlt (hcomp M hMK z hzK)

/-- Sum of an indicator `if x ∈ S ∧ y ∈ S ∧ x ≠ y then α else 0` over `T.offDiag`. -/
lemma sum_offDiag_indicator {P : Type*} [DecidableEq P] (S T : Finset P) (α : ℂ) :
    ∑ pq ∈ T.offDiag, (if pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ≠ pq.2 then α else 0) =
      (((T ∩ S).card * ((T ∩ S).card - 1) : ℕ) : ℂ) * α := by
  have hfilt : T.offDiag.filter (fun pq ↦ pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ≠ pq.2) =
      (T ∩ S).offDiag := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_inter]
    tauto
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
  have h : (T ∩ S).card * (T ∩ S).card - (T ∩ S).card =
      (T ∩ S).card * ((T ∩ S).card - 1) := by
    cases hcard : (T ∩ S).card with
    | zero => simp
    | succ k => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [h]

/-- Explicit real interior point for an upper wall `U ∈ upperWalls P`. -/
noncomputable def upperWallInteriorPoint {P : Type*} [DecidableEq P] (U : Finset P) :
    ParamSpace P :=
  if U.card = 1 then
    (fun x ↦ if x ∈ U then 0 else 1, fun _ ↦ 1, fun _ _ ↦ 0)
  else
    let m : ℂ := (U.card : ℂ)
    (fun x ↦ if x ∈ U then (2 * m)⁻¹ else 10,
     fun _ ↦ 10,
     fun x y ↦ if x ∈ U ∧ y ∈ U ∧ x ≠ y then -(2 * m * (m - 1))⁻¹ else 0)

lemma upperWallInteriorPoint_isReal {P : Type*} [DecidableEq P] (U : Finset P) :
    IsRealParam (upperWallInteriorPoint U) := by
  by_cases h1 : U.card = 1
  · simp only [IsRealParam, upperWallInteriorPoint, h1, ↓reduceIte]
    refine ⟨fun x ↦ ?_, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
    split_ifs <;> simp
  · simp only [IsRealParam, upperWallInteriorPoint, h1, ↓reduceIte]
    refine ⟨fun x ↦ ?_, fun _ ↦ by simp, fun x y ↦ ?_⟩
    · split_ifs
      · rw [show (2 * (U.card : ℂ))⁻¹ = (((2 * (U.card : ℝ))⁻¹ : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_im _
      · simp
    · split_ifs
      · rw [show -(2 * (U.card : ℂ) * ((U.card : ℂ) - 1))⁻¹ =
            ((-(2 * (U.card : ℝ) * ((U.card : ℝ) - 1))⁻¹ : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_im _
      · simp

lemma upperWallInteriorPoint_spec {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P) :
    wallFunctional (Wall.upper U hU) (upperWallInteriorPoint U) = 0 ∧
      ∀ w : Wall P, w ≠ Wall.upper U hU →
        0 < (wallFunctional w (upperWallInteriorPoint U)).re := by
  have hUne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
  have hUcard : 1 ≤ U.card := Finset.card_pos.mpr hUne
  by_cases h1 : U.card = 1
  · have hdef : upperWallInteriorPoint U =
        (fun x ↦ if x ∈ U then (0 : ℂ) else 1, fun _ ↦ 1, fun _ _ ↦ 0) := by
      simp [upperWallInteriorPoint, h1]
    rw [hdef]
    refine ⟨?_, ?_⟩
    · simp only [wallFunctional, upperFunctional, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun x hx ↦ by simp [hx]
    · intro w hw
      cases w with
      | upper U' hU' =>
        have hne : U' ≠ U := fun h ↦ hw (by subst h; rfl)
        have hU'ne : U'.Nonempty := (Finset.mem_filter.mp hU').2.1
        have hex : ∃ x ∈ U', x ∉ U := by
          by_contra hall; push_neg at hall
          have hle : U'.card ≤ U.card := Finset.card_le_card hall
          have heq : U' = U := Finset.eq_of_subset_of_card_le hall (by
            have := Finset.card_pos.mpr hU'ne; omega)
          exact hne heq
        obtain ⟨x₀, hx₀U', hx₀nU⟩ := hex
        simp only [wallFunctional, upperFunctional, Finset.sum_const_zero, add_zero, Complex.re_sum]
        have hnonneg : ∀ x ∈ U', 0 ≤ (if x ∈ U then (0 : ℂ) else 1).re := fun x _ ↦ by
          split_ifs <;> norm_num
        have hpos : 0 < (if x₀ ∈ U then (0 : ℂ) else 1).re := by simp [hx₀nU]
        exact Finset.sum_pos' hnonneg ⟨x₀, hx₀U', hpos⟩
      | lower D hD =>
        have hDne : D.Nonempty := (Finset.mem_filter.mp hD).2.1
        simp only [wallFunctional, lowerFunctional, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr hDne)
      | cvx K hK =>
        have hKcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
        simp only [wallFunctional, cvxFunctional, Finset.sum_const_zero, add_zero, Complex.sub_re,
          Complex.natCast_re, Complex.one_re]
        have : (2 : ℝ) ≤ (K.card : ℝ) := Nat.cast_le.mpr hKcard
        linarith
  · have hm2 : 2 ≤ U.card := by omega
    have hm_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (U.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr hm2; linarith
    have hm_ne : (U.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (U.card : ℂ) - 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre; linarith
    have hdef : upperWallInteriorPoint U =
        (fun x ↦ if x ∈ U then (2 * (U.card : ℂ))⁻¹ else 10,
         fun _ ↦ 10,
         fun x y ↦ if x ∈ U ∧ y ∈ U ∧ x ≠ y then -(2 * (U.card : ℂ) * ((U.card : ℂ) - 1))⁻¹ else 0) := by
      simp [upperWallInteriorPoint, h1]
    rw [hdef]
    have hc_sum_re : ∀ T : Finset P,
        (∑ pq ∈ T.offDiag,
          (if pq.1 ∈ U ∧ pq.2 ∈ U ∧ pq.1 ≠ pq.2 then
            -(2 * (U.card : ℂ) * ((U.card : ℂ) - 1))⁻¹ else 0)).re =
          -(((T ∩ U).card : ℝ) * (((T ∩ U).card : ℝ) - 1)) / (2 * (U.card : ℝ) * ((U.card : ℝ) - 1)) := by
      intro T
      rw [sum_offDiag_indicator U T]
      set k := (T ∩ U).card
      have hk : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        cases k with
        | zero => simp
        | succ n => simp [Nat.add_sub_cancel]
      have heq : (((k * (k - 1) : ℕ) : ℂ) * -(2 * (U.card : ℂ) * ((U.card : ℂ) - 1))⁻¹) =
          ((-(((k : ℝ) * ((k : ℝ) - 1)) / (2 * (U.card : ℝ) * ((U.card : ℝ) - 1))) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, hk]
        push_cast
        rw [div_eq_mul_inv]
        ring
      rw [heq, Complex.ofReal_re, neg_div]
    have hc_lower : ∀ T : Finset P,
        -(1 / 2 : ℝ) ≤ (∑ pq ∈ T.offDiag,
          (if pq.1 ∈ U ∧ pq.2 ∈ U ∧ pq.1 ≠ pq.2 then
            -(2 * (U.card : ℂ) * ((U.card : ℂ) - 1))⁻¹ else 0)).re := by
      intro T
      rw [hc_sum_re T]
      have hk_le : ((T ∩ U).card : ℝ) ≤ (U.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      have hprod_le : ((T ∩ U).card : ℝ) * (((T ∩ U).card : ℝ) - 1) ≤
          (U.card : ℝ) * ((U.card : ℝ) - 1) := by
        cases h0 : (T ∩ U).card with
        | zero => simp; positivity
        | succ n =>
          have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
          rw [h0] at hk_le
          nlinarith
      have hden : 0 < 2 * (U.card : ℝ) * ((U.card : ℝ) - 1) := by positivity
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hden]
      nlinarith
    refine ⟨?_, ?_⟩
    · simp only [wallFunctional, upperFunctional]
      have hsum_a : ∑ u ∈ U, (if u ∈ U then (2 * (U.card : ℂ))⁻¹ else 10) =
          (U.card : ℂ) * (2 * (U.card : ℂ))⁻¹ := by
        rw [Finset.sum_congr rfl (fun u hu ↦ by rw [if_pos hu]), Finset.sum_const, nsmul_eq_mul]
      rw [hsum_a, sum_offDiag_indicator U U, Finset.inter_self]
      have hnat : ((U.card * (U.card - 1) : ℕ) : ℂ) = (U.card : ℂ) * ((U.card : ℂ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hUcard, Nat.cast_one]
      rw [hnat]
      field_simp [hm_ne, hm1_ne]
      ring
    · intro w hw
      cases w with
      | upper U' hU' =>
        have hne : U' ≠ U := fun h ↦ hw (by subst h; rfl)
        have hU'ne : U'.Nonempty := (Finset.mem_filter.mp hU').2.1
        simp only [wallFunctional, upperFunctional, Complex.add_re]
        by_cases hsub : U' ⊆ U
        · have hU'card_lt : U'.card < U.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          have hsum_a : (∑ u ∈ U', (if u ∈ U then (2 * (U.card : ℂ))⁻¹ else 10)).re =
              (U'.card : ℝ) / (2 * (U.card : ℝ)) := by
            rw [Finset.sum_congr rfl (fun u hu ↦ by rw [if_pos (hsub hu)]), Finset.sum_const, nsmul_eq_mul]
            have : (U'.card : ℂ) * (2 * (U.card : ℂ))⁻¹ =
                (((U'.card : ℝ) / (2 * (U.card : ℝ)) : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.ofReal_re]
          rw [hsum_a, hc_sum_re U', Finset.inter_eq_left.mpr hsub]
          have hU'pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU'ne)
          have hU'lt : (U'.card : ℝ) < (U.card : ℝ) := Nat.cast_lt.mpr hU'card_lt
          have hden : 0 < 2 * (U.card : ℝ) * ((U.card : ℝ) - 1) := by positivity
          have heq : (U'.card : ℝ) / (2 * (U.card : ℝ)) +
              -((U'.card : ℝ) * ((U'.card : ℝ) - 1)) / (2 * (U.card : ℝ) * ((U.card : ℝ) - 1)) =
              (U'.card : ℝ) * ((U.card : ℝ) - (U'.card : ℝ)) /
                (2 * (U.card : ℝ) * ((U.card : ℝ) - 1)) := by
            field_simp [hm_pos.ne', hm1_pos.ne']
            ring
          rw [heq]
          exact div_pos (mul_pos hU'pos (sub_pos.mpr hU'lt)) hden
        · rw [Finset.not_subset] at hsub
          obtain ⟨x₀, hx₀U', hx₀nU⟩ := hsub
          have ha_ge : (10 : ℝ) ≤ (∑ u ∈ U', (if u ∈ U then (2 * (U.card : ℂ))⁻¹ else 10)).re := by
            rw [Complex.re_sum]
            have hnonneg : ∀ u ∈ U', 0 ≤ (if u ∈ U then (2 * (U.card : ℂ))⁻¹ else 10).re := by
              intro u _; split_ifs
              · have : (2 * (U.card : ℂ))⁻¹ = (((2 * (U.card : ℝ))⁻¹ : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [this, Complex.ofReal_re]; positivity
              · norm_num
            have hle := Finset.single_le_sum hnonneg hx₀U'
            simp only [hx₀nU, ↓reduceIte, Complex.re_ofNat] at hle
            exact hle
          linarith [hc_lower U']
      | lower D hD =>
        have hDne : D.Nonempty := (Finset.mem_filter.mp hD).2.1
        simp only [wallFunctional, lowerFunctional, Complex.add_re, Finset.sum_const, nsmul_eq_mul]
        have hb : ((D.card : ℂ) * 10).re = (D.card : ℝ) * 10 := by
          have : (D.card : ℂ) * 10 = (((D.card : ℝ) * 10 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        rw [hb]
        have hD1 : (1 : ℝ) ≤ (D.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hDne)
        linarith [hc_lower D]
      | cvx K hK =>
        have hKcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
        simp only [wallFunctional, cvxFunctional, Complex.add_re, Complex.sub_re,
          Complex.natCast_re, Complex.one_re]
        have hK2 : (2 : ℝ) ≤ (K.card : ℝ) := Nat.cast_le.mpr hKcard
        linarith [hc_lower K]

/-- Explicit real interior point for a lower wall `D ∈ lowerWalls P` (dual of upper wall). -/
noncomputable def lowerWallInteriorPoint {P : Type*} [DecidableEq P] (D : Finset P) :
    ParamSpace P :=
  let p := upperWallInteriorPoint D
  (p.2.1, p.1, p.2.2)

lemma lowerWallInteriorPoint_isReal {P : Type*} [DecidableEq P] (D : Finset P) :
    IsRealParam (lowerWallInteriorPoint D) := by
  have hp := upperWallInteriorPoint_isReal D
  exact ⟨hp.2.1, hp.1, hp.2.2⟩

lemma lowerWallInteriorPoint_spec {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (D : Finset P) (hD : D ∈ lowerWalls P) :
    wallFunctional (Wall.lower D hD) (lowerWallInteriorPoint D) = 0 ∧
      ∀ w : Wall P, w ≠ Wall.lower D hD →
        0 < (wallFunctional w (lowerWallInteriorPoint D)).re := by
  let U : Finset Pᵒᵈ := D.map OrderDual.toDual.toEmbedding
  have hU : U ∈ upperWalls Pᵒᵈ := by
    simp only [upperWalls, Finset.mem_filter, Finset.mem_univ, true_and, U]
    have hD' := (Finset.mem_filter.mp hD).2
    refine ⟨hD'.1.map, fun x y hle hx ↦ ?_⟩
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨OrderDual.ofDual y, hD'.2 (OrderDual.ofDual_le_ofDual.mp hle) hd, by simp⟩
  have hspec := upperWallInteriorPoint_spec U hU
  have hdual_eq : dualParam (lowerWallInteriorPoint D) = upperWallInteriorPoint U := by
    refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ funext fun y ↦ ?_))
    · by_cases h1 : D.card = 1
      · simp only [dualParam, lowerWallInteriorPoint, upperWallInteriorPoint, U, Finset.card_map,
          h1, ↓reduceIte, Finset.mem_map, Equiv.coe_toEmbedding]
        have hiff : (∃ a ∈ D, OrderDual.toDual a = x) ↔ OrderDual.ofDual x ∈ D :=
          ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨OrderDual.ofDual x, hx, rfl⟩⟩
        by_cases hx : OrderDual.ofDual x ∈ D <;> simp [hx, hiff]
      · simp only [dualParam, lowerWallInteriorPoint, upperWallInteriorPoint, U, Finset.card_map,
          h1, ↓reduceIte, Finset.mem_map, Equiv.coe_toEmbedding]
        have hiff : (∃ a ∈ D, OrderDual.toDual a = x) ↔ OrderDual.ofDual x ∈ D :=
          ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨OrderDual.ofDual x, hx, rfl⟩⟩
        by_cases hx : OrderDual.ofDual x ∈ D <;> simp [hx, hiff]
    · by_cases h1 : D.card = 1 <;>
        simp [dualParam, lowerWallInteriorPoint, upperWallInteriorPoint, U, h1]
    · by_cases h1 : D.card = 1
      · simp [dualParam, lowerWallInteriorPoint, upperWallInteriorPoint, U, h1]
      · simp only [dualParam, lowerWallInteriorPoint, upperWallInteriorPoint, U, Finset.card_map,
          h1, ↓reduceIte, Finset.mem_map, Equiv.coe_toEmbedding]
        have hiff : ∀ z : Pᵒᵈ, (∃ a ∈ D, OrderDual.toDual a = z) ↔ OrderDual.ofDual z ∈ D :=
          fun z ↦ ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hz ↦ ⟨OrderDual.ofDual z, hz, rfl⟩⟩
        have hne_iff : OrderDual.ofDual x ≠ OrderDual.ofDual y ↔ x ≠ y :=
          ⟨fun h heq ↦ h (congrArg OrderDual.ofDual heq),
           fun h heq ↦ h (OrderDual.ofDual.injective heq)⟩
        by_cases hcond : OrderDual.ofDual x ∈ D ∧ OrderDual.ofDual y ∈ D ∧
            OrderDual.ofDual x ≠ OrderDual.ofDual y
        · simp [hcond, hiff, hne_iff]
        · simp [hcond, hiff, hne_iff]
  have hdw : dualWallEquiv P (Wall.lower D hD) = Wall.upper U hU := rfl
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [← wallFunctional_dualWallEquiv (Wall.lower D hD), hdw, hdual_eq]
    exact hspec.1
  · rw [← wallFunctional_dualWallEquiv w, hdual_eq]
    exact hspec.2 (dualWallEquiv P w) (fun h ↦ hw ((dualWallEquiv P).injective (h.trans hdw.symm)))

/-- Explicit real interior point for an order-convex collision wall `K ∈ cvxWalls P`. -/
noncomputable def cvxWallInteriorPoint {P : Type*} [DecidableEq P] (K : Finset P) :
    ParamSpace P :=
  let m : ℂ := (K.card : ℂ)
  (fun _ ↦ 10 * m,
   fun _ ↦ 10 * m,
   fun x y ↦ if x ∈ K ∧ y ∈ K ∧ x ≠ y then -m⁻¹ else 0)

lemma cvxWallInteriorPoint_isReal {P : Type*} [DecidableEq P] (K : Finset P) :
    IsRealParam (cvxWallInteriorPoint K) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun x y ↦ ?_⟩
  · simp [cvxWallInteriorPoint]
  · simp [cvxWallInteriorPoint]
  · unfold cvxWallInteriorPoint
    dsimp only
    split_ifs
    · rw [show -((K.card : ℂ))⁻¹ = ((-(K.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_im _
    · simp

lemma cvxWallInteriorPoint_spec {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (K : Finset P) (hK : K ∈ cvxWalls P) :
    wallFunctional (Wall.cvx K hK) (cvxWallInteriorPoint K) = 0 ∧
      ∀ w : Wall P, w ≠ Wall.cvx K hK →
        0 < (wallFunctional w (cvxWallInteriorPoint K)).re := by
  have hm2 : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
  have hm_pos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (K.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_sum_re : ∀ T : Finset P,
      (∑ pq ∈ T.offDiag,
        (if pq.1 ∈ K ∧ pq.2 ∈ K ∧ pq.1 ≠ pq.2 then -((K.card : ℂ))⁻¹ else 0)).re =
        -(((T ∩ K).card : ℝ) * (((T ∩ K).card : ℝ) - 1)) / (K.card : ℝ) := by
    intro T
    rw [sum_offDiag_indicator K T]
    set k := (T ∩ K).card
    have hk : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ n => simp [Nat.add_sub_cancel]
    have heq : (((k * (k - 1) : ℕ) : ℂ) * -((K.card : ℂ))⁻¹) =
        ((-(((k : ℝ) * ((k : ℝ) - 1)) / (K.card : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, hk]
      push_cast
      rw [div_eq_mul_inv]
      ring
    rw [heq, Complex.ofReal_re, neg_div]
  have hc_lower : ∀ T : Finset P,
      -((K.card : ℝ) - 1) ≤ (∑ pq ∈ T.offDiag,
        (if pq.1 ∈ K ∧ pq.2 ∈ K ∧ pq.1 ≠ pq.2 then -((K.card : ℂ))⁻¹ else 0)).re := by
    intro T
    rw [hc_sum_re T]
    have hk_le : ((T ∩ K).card : ℝ) ≤ (K.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have hprod_le : ((T ∩ K).card : ℝ) * (((T ∩ K).card : ℝ) - 1) ≤
        (K.card : ℝ) * ((K.card : ℝ) - 1) := by
      have hm1_pos : (0 : ℝ) < (K.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (K.card : ℝ) := Nat.cast_le.mpr hm2; linarith
      cases h0 : (T ∩ K).card with
      | zero => simp; positivity
      | succ n =>
        have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        rw [h0] at hk_le
        nlinarith
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hm_pos]
    nlinarith
  refine ⟨?_, ?_⟩
  · simp only [wallFunctional, cvxFunctional, cvxWallInteriorPoint]
    rw [sum_offDiag_indicator K K, Finset.inter_self]
    have hnat : ((K.card * (K.card - 1) : ℕ) : ℂ) = (K.card : ℂ) * ((K.card : ℂ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K.card), Nat.cast_one]
    rw [hnat]
    field_simp [hm_ne]
    ring
  · intro w hw
    cases w with
    | upper U hU =>
      have hUne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
      simp only [wallFunctional, upperFunctional, cvxWallInteriorPoint, Complex.add_re,
        Finset.sum_const, nsmul_eq_mul]
      have ha : ((U.card : ℂ) * (10 * (K.card : ℂ))).re = (U.card : ℝ) * (10 * (K.card : ℝ)) := by
        have : (U.card : ℂ) * (10 * (K.card : ℂ)) =
            (((U.card : ℝ) * (10 * (K.card : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      rw [ha]
      have hU1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hUne)
      nlinarith [hc_lower U]
    | lower D hD =>
      have hDne : D.Nonempty := (Finset.mem_filter.mp hD).2.1
      simp only [wallFunctional, lowerFunctional, cvxWallInteriorPoint, Complex.add_re,
        Finset.sum_const, nsmul_eq_mul]
      have hb : ((D.card : ℂ) * (10 * (K.card : ℂ))).re = (D.card : ℝ) * (10 * (K.card : ℝ)) := by
        have : (D.card : ℂ) * (10 * (K.card : ℂ)) =
            (((D.card : ℝ) * (10 * (K.card : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      rw [hb]
      have hD1 : (1 : ℝ) ≤ (D.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hDne)
      nlinarith [hc_lower D]
    | cvx K' hK' =>
      have hne : K' ≠ K := fun h ↦ hw (by subst h; rfl)
      have hr2 : 2 ≤ K'.card := (Finset.mem_filter.mp hK').2.1
      simp only [wallFunctional, cvxFunctional, cvxWallInteriorPoint, Complex.add_re,
        Complex.sub_re, Complex.natCast_re, Complex.one_re]
      rw [hc_sum_re K']
      set k := (K' ∩ K).card
      have hk_le_m : (k : ℝ) ≤ (K.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      have hk_le_r : (k : ℝ) ≤ (K'.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
      have hr_gt1 : (1 : ℝ) < (K'.card : ℝ) := by
        have : (2 : ℝ) ≤ (K'.card : ℝ) := Nat.cast_le.mpr hr2; linarith
      rw [neg_div, ← sub_eq_add_neg, sub_pos, div_lt_iff₀ hm_pos]
      by_cases hsub : K' ⊆ K
      · have hk_eq : k = K'.card := by simp [k, Finset.inter_eq_left.mpr hsub]
        have hr_lt_m : (K'.card : ℝ) < (K.card : ℝ) :=
          Nat.cast_lt.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
        rw [hk_eq]
        nlinarith
      · have hk_lt_r : k < K'.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun heq ↦ hsub (heq ▸ Finset.inter_subset_right)⟩)
        have hk_lt_r' : (k : ℝ) < (K'.card : ℝ) := Nat.cast_lt.mpr hk_lt_r
        cases hk0 : k with
        | zero => simp; nlinarith
        | succ n =>
          have hkn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
          rw [hk0] at hk_le_m hk_lt_r'
          nlinarith

/-! ### Part 3: Main Theorem 4 — Full Pole-Hyperplane Irredundancy & Genuine Simple Poles -/

/-- If `z ↦ L(p₀ + z • v) * F(z)` tends to a nonzero limit `R` as `z → 0` (`z ≠ 0`) while
`L(p₀) = 0` and `L(p₀ + v) ≠ 0`, then `‖F(z)‖ → +∞` and `F` is not continuous at `0`. -/
lemma simplePole_blowup_of_nonzero_residue {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] (w : Wall P) {p₀ v : ParamSpace P}
    (h0 : wallFunctional w p₀ = 0)
    (hv : wallFunctional w (p₀ + v) ≠ 0)
    {R : ℂ} (hR : R ≠ 0)
    (htend : Tendsto (fun z : ℂ ↦ wallFunctional w (p₀ + z • v) *
        posetSelbergExt P (p₀ + z • v)) (𝓝[≠] (0 : ℂ)) (𝓝 R)) :
    Tendsto (fun z : ℂ ↦ ‖posetSelbergExt P (p₀ + z • v)‖) (𝓝[≠] (0 : ℂ)) atTop ∧
      ¬ ContinuousAt (fun z : ℂ ↦ posetSelbergExt P (p₀ + z • v)) 0 := by
  set α := wallFunctional w (p₀ + v)
  have hlin : ∀ z : ℂ, wallFunctional w (p₀ + z • v) = z * α := by
    intro z
    have h1 := wallFunctional_add_smul w p₀ v z
    have h2 := wallFunctional_add_smul w p₀ v 1
    simp only [one_smul, one_mul, h0, zero_add] at h2
    rw [h1, h0, zero_add, ← h2]
  have hnorm_tend : Tendsto (fun z : ℂ ↦ ‖z * α‖ * ‖posetSelbergExt P (p₀ + z • v)‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 ‖R‖) := by
    have h := htend.norm
    refine h.congr fun z ↦ ?_
    rw [hlin z, norm_mul]
  have hinv_tend : Tendsto (fun z : ℂ ↦ ‖z * α‖⁻¹) (𝓝[≠] (0 : ℂ)) atTop := by
    have h0' : Tendsto (fun z : ℂ ↦ ‖z * α‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun z : ℂ ↦ ‖z * α‖) (𝓝 (0 : ℂ)) (𝓝 ‖(0 : ℂ) * α‖) :=
          ((continuous_id.mul continuous_const).norm).continuousAt.tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_pos_iff.mpr (mul_ne_zero hz hv)
    exact tendsto_inv_nhdsGT_zero.comp h0'
  have hblowup : Tendsto (fun z : ℂ ↦ ‖posetSelbergExt P (p₀ + z • v)‖)
      (𝓝[≠] (0 : ℂ)) atTop := by
    have hmul := Tendsto.atTop_mul_pos (norm_pos_iff.mpr hR) hinv_tend hnorm_tend
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hza : ‖z * α‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero hz hv)
    field_simp [hza]
  refine ⟨hblowup, fun hcont ↦ ?_⟩
  have hbd : Tendsto (fun z : ℂ ↦ ‖posetSelbergExt P (p₀ + z • v)‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 ‖posetSelbergExt P (p₀ + (0 : ℂ) • v)‖) :=
    (hcont.norm.tendsto).mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop hblowup _ hbd

/-- **Main Theorem 4 (Full Irredundancy of the Pole Hyperplane Arrangement)**:
For every wall `w : Wall P` (upper, lower, or order-convex collision), there exists an explicit
real interior point `p₀` with:
1. `wallFunctional w p₀ = 0` and `∀ w' ≠ w, 0 < (wallFunctional w' p₀).re`;
2. `0 < (wallResidueValue w p₀).re` and `(wallResidueValue w p₀).im = 0`, hence
   `posetSelbergEntire P p₀ ≠ 0`;
3. Along every transverse complex direction `v` (`wallFunctional w (p₀ + v) ≠ 0`),
   `z ↦ posetSelbergExt P (p₀ + z • v)` has a genuine unremovable simple pole at `z = 0`. -/
theorem posetSelberg_poleHyperplanes_irredundant {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (w : Wall P) :
    ∃ p₀ : ParamSpace P,
      IsRealParam p₀ ∧
      wallFunctional w p₀ = 0 ∧
      (∀ w' : Wall P, w' ≠ w → 0 < (wallFunctional w' p₀).re) ∧
      (wallResidueValue w p₀).im = 0 ∧
      0 < (wallResidueValue w p₀).re ∧
      posetSelbergEntire P p₀ ≠ 0 ∧
      ∀ v : ParamSpace P, wallFunctional w (p₀ + v) ≠ 0 →
        Tendsto (fun z : ℂ ↦ ‖posetSelbergExt P (p₀ + z • v)‖) (𝓝[≠] (0 : ℂ)) atTop ∧
        ¬ ContinuousAt (fun z : ℂ ↦ posetSelbergExt P (p₀ + z • v)) 0 := by
  -- Helper to finish once we have `p₀` with `hreal`, `h0`, `hpos`, `hres_im`, `hres_re`.
  have hfinish : ∀ p₀ : ParamSpace P,
      IsRealParam p₀ →
      wallFunctional w p₀ = 0 →
      (∀ w' : Wall P, w' ≠ w → 0 < (wallFunctional w' p₀).re) →
      (wallResidueValue w p₀).im = 0 →
      0 < (wallResidueValue w p₀).re →
      ∃ p₀' : ParamSpace P,
        IsRealParam p₀' ∧
        wallFunctional w p₀' = 0 ∧
        (∀ w' : Wall P, w' ≠ w → 0 < (wallFunctional w' p₀').re) ∧
        (wallResidueValue w p₀').im = 0 ∧
        0 < (wallResidueValue w p₀').re ∧
        posetSelbergEntire P p₀' ≠ 0 ∧
        ∀ v : ParamSpace P, wallFunctional w (p₀' + v) ≠ 0 →
          Tendsto (fun z : ℂ ↦ ‖posetSelbergExt P (p₀' + z • v)‖) (𝓝[≠] (0 : ℂ)) atTop ∧
          ¬ ContinuousAt (fun z : ℂ ↦ posetSelbergExt P (p₀' + z • v)) 0 := by
    intro p₀ hreal h0 hpos hres_im hres_re
    have hRne : wallResidueValue w p₀ ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hres_re; linarith
    have hent_ne : posetSelbergEntire P p₀ ≠ 0 := by
      intro h
      apply hRne
      simp [wallResidueValue, h]
    refine ⟨p₀, hreal, h0, hpos, hres_im, hres_re, hent_ne, fun v hv ↦ ?_⟩
    exact simplePole_blowup_of_nonzero_residue w h0 hv hRne
      (tendsto_wall_mul_posetSelbergExt w p₀ v h0 hpos hv)
  cases w with
  | upper U hU =>
    let p₀ := upperWallInteriorPoint U
    have hreal := upperWallInteriorPoint_isReal U
    obtain ⟨h0, hpos⟩ := upperWallInteriorPoint_spec U hU
    have hres := wallResidueValue_upper U hU h0 hpos
    have hmul : ∀ a b : ℂ, a.im = 0 → 0 < a.re → b.im = 0 → 0 < b.re →
        (a * b).im = 0 ∧ 0 < (a * b).re := fun a b hai har hbi hbr ↦
      ⟨by rw [Complex.mul_im, hai, hbi]; ring, by rw [Complex.mul_re, hai, hbi]; nlinarith⟩
    have hboth : (wallResidueValue (Wall.upper U hU) p₀).im = 0 ∧
        0 < (wallResidueValue (Wall.upper U hU) p₀).re := by
      rw [hres]
      refine hmul _ _ ?_ ?_ ?_ ?_
      · exact (posetSelbergIntegralℂ_pos_of_real hreal.upperOuter
          (upperOuterParam_mem_tube U hU p₀ h0 hpos)).1
      · exact (posetSelbergIntegralℂ_pos_of_real hreal.upperOuter
          (upperOuterParam_mem_tube U hU p₀ h0 hpos)).2
      · rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [upperMinFinset, Finset.mem_filter] at hm
        exact (posetSelbergIntegralℂ_pos_of_real hreal.upperInner
          (upperInnerParam_mem_tube U hU m hm.1 hm.2 p₀ hpos)).1
      · rw [Complex.re_sum]
        refine Finset.sum_pos (fun m hm ↦ ?_)
          (upperMinFinset_nonempty (Finset.mem_filter.mp hU).2.1)
        simp only [upperMinFinset, Finset.mem_filter] at hm
        exact (posetSelbergIntegralℂ_pos_of_real hreal.upperInner
          (upperInnerParam_mem_tube U hU m hm.1 hm.2 p₀ hpos)).2
    exact hfinish p₀ hreal h0 hpos hboth.1 hboth.2
  | lower D hD =>
    let p₀ := lowerWallInteriorPoint D
    have hreal := lowerWallInteriorPoint_isReal D
    obtain ⟨h0, hpos⟩ := lowerWallInteriorPoint_spec D hD
    -- Reduce directly to the upper wall `U = D.map toDual` on `Pᵒᵈ` via `posetSelbergExt_dual`!
    let U : Finset Pᵒᵈ := D.map OrderDual.toDual.toEmbedding
    have hU : U ∈ upperWalls Pᵒᵈ := by
      simp only [upperWalls, Finset.mem_filter, Finset.mem_univ, true_and, U]
      have hD' := (Finset.mem_filter.mp hD).2
      refine ⟨hD'.1.map, fun x y hle hx ↦ ?_⟩
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
      obtain ⟨d, hd, rfl⟩ := hx
      exact ⟨OrderDual.ofDual y, hD'.2 (OrderDual.ofDual_le_ofDual.mp hle) hd, by simp⟩
    have hdw : dualWallEquiv P (Wall.lower D hD) = Wall.upper U hU := rfl
    have h0_dual : wallFunctional (Wall.upper U hU) (dualParam p₀) = 0 := by
      rw [← hdw, wallFunctional_dualWallEquiv, h0]
    have hpos_dual : ∀ w : Wall Pᵒᵈ, w ≠ Wall.upper U hU →
        0 < (wallFunctional w (dualParam p₀)).re := by
      intro w hw
      have h := hpos ((dualWallEquiv P).symm w) (fun heq ↦ hw (by rw [← hdw, ← heq]; simp))
      rw [← wallFunctional_dualWallEquiv ((dualWallEquiv P).symm w), Equiv.apply_symm_apply] at h
      exact h
    have hres_eq : wallResidueValue (Wall.lower D hD) p₀ =
        wallResidueValue (Wall.upper U hU) (dualParam p₀) := by
      let v : ParamSpace P := (0, fun x ↦ if x ∈ D then 1 else 0, 0)
      have hv : wallFunctional (Wall.lower D hD) (p₀ + v) ≠ 0 := by
        have h1 : wallFunctional (Wall.lower D hD) (p₀ + v) =
            wallFunctional (Wall.lower D hD) p₀ + (D.card : ℂ) := by
          simp only [wallFunctional, lowerFunctional, v, Prod.fst_add, Prod.snd_add, Pi.add_apply,
            Pi.zero_apply, add_zero, Finset.sum_add_distrib]
          have : ∑ d ∈ D, (if d ∈ D then (1 : ℂ) else 0) = (D.card : ℂ) := by
            rw [Finset.sum_congr rfl (fun d hd ↦ by rw [if_pos hd]), Finset.sum_const, nsmul_eq_mul,
              mul_one]
          rw [this]; ring
        rw [h1, h0, zero_add]
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hD).2.1).ne'
      have hv_dual : wallFunctional (Wall.upper U hU) (dualParam p₀ + dualParam v) ≠ 0 := by
        rw [← dualParam_add, ← hdw, wallFunctional_dualWallEquiv]; exact hv
      have ht1 := tendsto_wall_mul_posetSelbergExt (Wall.lower D hD) p₀ v h0 hpos hv
      have ht2 := tendsto_wall_mul_posetSelbergExt (Wall.upper U hU) (dualParam p₀) (dualParam v)
        h0_dual hpos_dual hv_dual
      have hfun_eq : (fun z : ℂ ↦ wallFunctional (Wall.lower D hD) (p₀ + z • v) *
            posetSelbergExt P (p₀ + z • v)) =
          (fun z : ℂ ↦ wallFunctional (Wall.upper U hU) (dualParam p₀ + z • dualParam v) *
            posetSelbergExt Pᵒᵈ (dualParam p₀ + z • dualParam v)) := by
        funext z
        rw [← dualParam_smul, ← dualParam_add, ← hdw, wallFunctional_dualWallEquiv,
          posetSelbergExt_dual]
      rw [hfun_eq] at ht1
      exact tendsto_nhds_unique ht1 ht2
    have hreal_dual : IsRealParam (dualParam p₀) :=
      ⟨fun x ↦ hreal.2.1 (OrderDual.ofDual x), fun x ↦ hreal.1 (OrderDual.ofDual x),
       fun x y ↦ hreal.2.2 (OrderDual.ofDual x) (OrderDual.ofDual y)⟩
    have hres_U := wallResidueValue_upper U hU h0_dual hpos_dual
    have hmul : ∀ a b : ℂ, a.im = 0 → 0 < a.re → b.im = 0 → 0 < b.re →
        (a * b).im = 0 ∧ 0 < (a * b).re := fun a b hai har hbi hbr ↦
      ⟨by rw [Complex.mul_im, hai, hbi]; ring, by rw [Complex.mul_re, hai, hbi]; nlinarith⟩
    have hboth : (wallResidueValue (Wall.lower D hD) p₀).im = 0 ∧
        0 < (wallResidueValue (Wall.lower D hD) p₀).re := by
      rw [hres_eq, hres_U]
      refine hmul _ _ ?_ ?_ ?_ ?_
      · exact (posetSelbergIntegralℂ_pos_of_real hreal_dual.upperOuter
          (upperOuterParam_mem_tube U hU (dualParam p₀) h0_dual hpos_dual)).1
      · exact (posetSelbergIntegralℂ_pos_of_real hreal_dual.upperOuter
          (upperOuterParam_mem_tube U hU (dualParam p₀) h0_dual hpos_dual)).2
      · rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [upperMinFinset, Finset.mem_filter] at hm
        exact (posetSelbergIntegralℂ_pos_of_real hreal_dual.upperInner
          (upperInnerParam_mem_tube U hU m hm.1 hm.2 (dualParam p₀) hpos_dual)).1
      · rw [Complex.re_sum]
        refine Finset.sum_pos (fun m hm ↦ ?_)
          (upperMinFinset_nonempty (Finset.mem_filter.mp hU).2.1)
        simp only [upperMinFinset, Finset.mem_filter] at hm
        exact (posetSelbergIntegralℂ_pos_of_real hreal_dual.upperInner
          (upperInnerParam_mem_tube U hU m hm.1 hm.2 (dualParam p₀) hpos_dual)).2
    exact hfinish p₀ hreal h0 hpos hboth.1 hboth.2
  | cvx K hK =>
    let p₀ := cvxWallInteriorPoint K
    have hreal := cvxWallInteriorPoint_isReal K
    obtain ⟨h0, hpos⟩ := cvxWallInteriorPoint_spec K hK
    have hres := wallResidueValue_cvx K hK h0 hpos
    have hKord : Set.OrdConnected (K : Set P) := (Finset.mem_filter.mp hK).2.2
    have hmul : ∀ a b : ℂ, a.im = 0 → 0 < a.re → b.im = 0 → 0 < b.re →
        (a * b).im = 0 ∧ 0 < (a * b).re := fun a b hai har hbi hbr ↦
      ⟨by rw [Complex.mul_im, hai, hbi]; ring, by rw [Complex.mul_re, hai, hbi]; nlinarith⟩
    have hboth : (wallResidueValue (Wall.cvx K hK) p₀).im = 0 ∧
        0 < (wallResidueValue (Wall.cvx K hK) p₀).re := by
      rw [hres]
      refine hmul _ _ ?_ ?_ ?_ ?_
      · exact (posetSelbergIntegralℂ_pos_of_real (hreal.cvxOuter hKord)
          (cvxOuterParam_mem_tube K hK h0 hpos)).1
      · exact (posetSelbergIntegralℂ_pos_of_real (hreal.cvxOuter hKord)
          (cvxOuterParam_mem_tube K hK h0 hpos)).2
      · rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        exact (posetSelbergIntegralℂ_pos_of_real hreal.cvxInner
          (cvxInnerParam_mem_tube K hK (by convert hp) hpos)).1
      · rw [Complex.re_sum]
        refine Finset.sum_pos (fun p hp ↦ ?_)
          (by convert cvxMinMaxFinset_nonempty (Finset.mem_filter.mp hK).2.1)
        exact (posetSelbergIntegralℂ_pos_of_real hreal.cvxInner
          (cvxInnerParam_mem_tube K hK (by convert hp) hpos)).2
    exact hfinish p₀ hreal h0 hpos hboth.1 hboth.2

/-! ### Part 4: Main Theorem 5 — Classical Selberg Specialization & `n = 2` Collision Residue -/

/-- Discrete antichain poset on `Fin n` (where `x ≤ y ↔ x = y`), whose order polytope is the
open unit cube `(0, 1)^n`. -/
structure AntichainPoset (n : ℕ) where
  val : Fin n
deriving DecidableEq

instance (n : ℕ) : Fintype (AntichainPoset n) :=
  Fintype.ofEquiv (Fin n)
    { toFun := AntichainPoset.mk
      invFun := AntichainPoset.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance (n : ℕ) : PartialOrder (AntichainPoset n) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

instance (n : ℕ) : DecidableRel (· ≤ · : AntichainPoset n → AntichainPoset n → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y))

/-- Classical symmetric Selberg parameter embedding `(σ, τ, θ) ↦ ParamSpace (AntichainPoset n)`. -/
def selbergParam (n : ℕ) (σ τ θ : ℂ) : ParamSpace (AntichainPoset n) :=
  (fun _ ↦ σ, fun _ ↦ τ, fun i j ↦ if i = j then 0 else θ)

/-- Global meromorphic continuation of the classical `n`-dimensional complex Selberg integral. -/
noncomputable def selbergExt (n : ℕ) (σ τ θ : ℂ) : ℂ :=
  posetSelbergExt (AntichainPoset n) (selbergParam n σ τ θ)

/-- Global entire regularization of the classical `n`-dimensional complex Selberg integral. -/
noncomputable def selbergEntire (n : ℕ) (σ τ θ : ℂ) : ℂ :=
  posetSelbergEntire (AntichainPoset n) (selbergParam n σ τ θ)

/-- The order polytope of `AntichainPoset n` is the open unit cube `(0, 1)^n`. -/
lemma orderPolytope_antichain (n : ℕ) :
    MultipleZeta.orderPolytope (AntichainPoset n) =
      {t : AntichainPoset n → ℝ | ∀ i, 0 < t i ∧ t i < 1} := by
  ext t
  simp only [MultipleZeta.mem_orderPolytope_iff, Set.mem_ofPred_eq, Set.mem_Ioo,
    and_iff_left_iff_imp]
  intro _ x y hlt
  exact absurd hlt.le (by intro h; exact hlt.ne h)

/-- Helper: `posetSelbergIntegralℂ` on an empty poset equals `1`. -/
lemma posetSelbergIntegralℂ_of_isEmpty {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [IsEmpty P] (p : ParamSpace P) :
    posetSelbergIntegralℂ P p = 1 := by
  unfold posetSelbergIntegralℂ posetSelbergKernelℂ
  have hpoly : MultipleZeta.orderPolytope P = Set.univ := by
    ext t; simp [MultipleZeta.mem_orderPolytope_iff]
  rw [hpoly, Measure.restrict_univ]
  have hprod : ∀ t : P → ℝ, (∏ x : P, (t x : ℂ) ^ (p.1 x - 1) * ((1 - t x : ℝ) : ℂ) ^ (p.2.1 x - 1)) *
      ∏ pq ∈ (Finset.univ : Finset P).offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ p.2.2 pq.1 pq.2 = 1 := by
    intro t
    have h1 : (Finset.univ : Finset P) = ∅ := Finset.univ_eq_empty
    simp [h1]
  have hprod' : (fun t : P → ℝ ↦
      (∏ x : P, (t x : ℂ) ^ (p.1 x - 1) * ((1 - t x : ℝ) : ℂ) ^ (p.2.1 x - 1)) *
      ∏ pq ∈ (Finset.univ : Finset P).offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ p.2.2 pq.1 pq.2) =
      fun _ ↦ (1 : ℂ) := by
    funext t
    have h1 : (Finset.univ : Finset P) = ∅ := Finset.univ_eq_empty
    simp [h1]
  rw [hprod', MeasureTheory.integral_const]
  have huniv : (volume (Set.univ : Set (P → ℝ))).toReal = 1 := by
    have : volume (Set.univ : Set (P → ℝ)) = 1 := by
      rw [show (Set.univ : Set (P → ℝ)) = Set.univ.pi (fun _ : P ↦ (Set.univ : Set ℝ)) by
        ext; simp]
      change MeasureTheory.Measure.pi (fun _ : P ↦ (volume : Measure ℝ))
        (Set.univ.pi fun _ : P ↦ (Set.univ : Set ℝ)) = 1
      rw [MeasureTheory.Measure.pi_pi]
      simp
    rw [this]; simp
  simp [Measure.real, huniv]

/-- Helper: `posetSelbergIntegralℂ` on a 1-element poset equals `Complex.betaIntegral (p.1 x₀) (p.2.1 x₀)`. -/
lemma posetSelbergIntegralℂ_of_unique {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [Unique P] (p : ParamSpace P) :
    posetSelbergIntegralℂ P p = Complex.betaIntegral (p.1 default) (p.2.1 default) := by
  obtain rfl : ‹Fintype P› = Unique.fintype := Subsingleton.elim _ _
  have hbeta : Complex.betaIntegral (p.1 default) (p.2.1 default) =
      ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (p.1 default - 1) * (1 - (x : ℂ)) ^ (p.2.1 default - 1) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hbeta]
  unfold posetSelbergIntegralℂ
  have hmp := MeasureTheory.volume_preserving_funUnique P ℝ
  have hpre : (MeasurableEquiv.funUnique P ℝ) ⁻¹' Ioo (0 : ℝ) 1 = MultipleZeta.orderPolytope P := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo, MultipleZeta.mem_orderPolytope_iff,
      MeasurableEquiv.funUnique_apply]
    constructor
    · intro h
      refine ⟨fun x ↦ by rwa [Unique.eq_default x], fun {x y} hxy ↦ ?_⟩
      exact absurd (Unique.eq_default x ▸ Unique.eq_default y ▸ rfl) hxy.ne
    · intro h; exact h.1 default
  rw [← hpre]
  have hcongr : ∀ t ∈ (MeasurableEquiv.funUnique P ℝ) ⁻¹' Ioo (0 : ℝ) 1,
      posetSelbergKernelℂ P p t =
        ((MeasurableEquiv.funUnique P ℝ t : ℝ) : ℂ) ^ (p.1 default - 1) *
          (1 - (MeasurableEquiv.funUnique P ℝ t : ℂ)) ^ (p.2.1 default - 1) := by
    intro t _
    unfold posetSelbergKernelℂ
    have hcard : (Finset.univ : Finset P).offDiag = ∅ := by
      ext ⟨x, y⟩; simp [Unique.eq_default x, Unique.eq_default y]
    rw [hcard, Finset.prod_empty, mul_one, Fintype.prod_unique]
    change (t default : ℂ) ^ (p.1 default - 1) * ((1 - t default : ℝ) : ℂ) ^ (p.2.1 default - 1) =
      (t default : ℂ) ^ (p.1 default - 1) * (1 - (t default : ℂ)) ^ (p.2.1 default - 1)
    push_cast; rfl
  rw [MeasureTheory.setIntegral_congr_fun
    (measurableSet_Ioo.preimage (MeasurableEquiv.funUnique P ℝ).measurable) hcongr]
  exact hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique P ℝ).measurableEmbedding
    (fun x : ℝ ↦ (x : ℂ) ^ (p.1 default - 1) * (1 - (x : ℂ)) ^ (p.2.1 default - 1))
    (Ioo 0 1)

/-- **Main Theorem 5a (Classical Selberg Global Entire Regularization)**:
`(σ, τ, θ) ↦ selbergEntire n σ τ θ` is an entire function on `ℂ × ℂ × ℂ`, and whenever
`selbergParam n σ τ θ ∈ posetSelbergTube (AntichainPoset n)`, the meromorphic continuation
`selbergExt n σ τ θ` agrees with the classical Selberg integral over `(0, 1)^n`. -/
theorem selberg_entire_regularization (n : ℕ) :
    Differentiable ℂ (fun q : ℂ × ℂ × ℂ ↦ selbergEntire n q.1 q.2.1 q.2.2) ∧
    ∀ σ τ θ : ℂ, selbergParam n σ τ θ ∈ posetSelbergTube (AntichainPoset n) →
      selbergExt n σ τ θ = posetSelbergIntegralℂ (AntichainPoset n) (selbergParam n σ τ θ) := by
  refine ⟨?_, fun σ τ θ htube ↦ posetSelbergExt_eq_integral (AntichainPoset n) htube⟩
  have hlin : Differentiable ℂ (fun q : ℂ × ℂ × ℂ ↦ selbergParam n q.1 q.2.1 q.2.2) := by
    refine Differentiable.prodMk ?_ (Differentiable.prodMk ?_ ?_)
    · exact differentiable_pi.mpr fun _ ↦ differentiable_fst
    · exact differentiable_pi.mpr fun _ ↦ differentiable_fst.comp differentiable_snd
    · refine differentiable_pi.mpr fun i ↦ differentiable_pi.mpr fun j ↦ ?_
      split_ifs
      · exact differentiable_const 0
      · exact differentiable_snd.comp differentiable_snd
  exact (differentiable_posetSelbergEntire (AntichainPoset n)).comp hlin

/-- **Main Theorem 5b (`n = 2` Classical Selberg Collision Wall Residue at `θ = -1/2`)**:
For `1/2 < σ.re` and `1/2 < τ.re`, as `z → 0` (`z ≠ 0`),
`(2 * z) * selbergExt 2 σ τ (-1/2 + z) → 2 * Complex.betaIntegral (2 * σ - 1) (2 * τ - 1) = 2 * Γ(2σ - 1) * Γ(2τ - 1) / Γ(2σ + 2τ - 2)`. -/
theorem selberg2_collision_residue {σ τ : ℂ}
    (hσ : (1 / 2 : ℝ) < σ.re) (hτ : (1 / 2 : ℝ) < τ.re) :
    Tendsto (fun z : ℂ ↦ (2 * z) * selbergExt 2 σ τ (-1 / 2 + z))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (2 * Complex.betaIntegral (2 * σ - 1) (2 * τ - 1))) ∧
    2 * Complex.betaIntegral (2 * σ - 1) (2 * τ - 1) =
      2 * (Complex.Gamma (2 * σ - 1) * Complex.Gamma (2 * τ - 1) /
        Complex.Gamma (2 * σ + 2 * τ - 2)) := by
  let P := AntichainPoset 2
  have hPcard : Fintype.card P = 2 := by
    have e : P ≃ Fin 2 := ⟨AntichainPoset.val, AntichainPoset.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  let K : Finset P := Finset.univ
  have hKc : K.card = 2 := by simpa [K] using hPcard
  have hKcard : 2 ≤ K.card := hKc.ge
  have hKord : Set.OrdConnected (K : Set P) := by
    refine ⟨fun _ _ _ _ _ _ ↦ ?_⟩; simp [K]
  have hK : K ∈ cvxWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKcard, hKord⟩
  let p₀ : ParamSpace P := selbergParam 2 σ τ (-1 / 2)
  let v : ParamSpace P := (0, 0, fun i j ↦ if i = j then 0 else 1)
  have hp_shift : ∀ z : ℂ, p₀ + z • v = selbergParam 2 σ τ (-1 / 2 + z) := by
    intro z
    refine Prod.ext (funext fun _ ↦ by simp [p₀, v, selbergParam])
      (Prod.ext (funext fun _ ↦ by simp [p₀, v, selbergParam])
        (funext fun i ↦ funext fun j ↦ ?_))
    simp only [p₀, v, selbergParam, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hKoff_card : K.offDiag.card = 2 := by
    rw [Finset.offDiag_card, hKc]
  have h0 : wallFunctional (Wall.cvx K hK) p₀ = 0 := by
    simp only [wallFunctional, cvxFunctional, p₀, selbergParam]
    have hsum : ∑ pq ∈ K.offDiag, (if pq.1 = pq.2 then (0 : ℂ) else -1 / 2) =
        (K.offDiag.card : ℂ) * (-1 / 2) := by
      rw [Finset.sum_congr rfl (fun pq hpq ↦ by rw [if_neg (Finset.mem_offDiag.mp hpq).2.2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum, hKoff_card, hKc]; norm_num
  have hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re := by
    intro w hw
    cases w with
    | upper U hU =>
      have hUne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
      have hUle : U.card ≤ 2 := hPcard ▸ Finset.card_le_univ U
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
      simp only [wallFunctional, upperFunctional, p₀, selbergParam]
      have hsum_a : ∑ _u ∈ U, σ = (U.card : ℂ) * σ := by simp
      have hsum_c : ∑ pq ∈ U.offDiag, (if pq.1 = pq.2 then (0 : ℂ) else -1 / 2) =
          (U.offDiag.card : ℂ) * (-1 / 2) := by
        rw [Finset.sum_congr rfl (fun pq hpq ↦ by rw [if_neg (Finset.mem_offDiag.mp hpq).2.2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum_a, hsum_c, Finset.offDiag_card]
      interval_cases hUc : U.card
      · norm_num; linarith
      · norm_num; linarith
    | lower D hD =>
      have hDne : D.Nonempty := (Finset.mem_filter.mp hD).2.1
      have hDle : D.card ≤ 2 := hPcard ▸ Finset.card_le_univ D
      have hDpos : 1 ≤ D.card := Finset.card_pos.mpr hDne
      simp only [wallFunctional, lowerFunctional, p₀, selbergParam]
      have hsum_b : ∑ _d ∈ D, τ = (D.card : ℂ) * τ := by simp
      have hsum_c : ∑ pq ∈ D.offDiag, (if pq.1 = pq.2 then (0 : ℂ) else -1 / 2) =
          (D.offDiag.card : ℂ) * (-1 / 2) := by
        rw [Finset.sum_congr rfl (fun pq hpq ↦ by rw [if_neg (Finset.mem_offDiag.mp hpq).2.2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum_b, hsum_c, Finset.offDiag_card]
      interval_cases hDc : D.card
      · norm_num; linarith
      · norm_num; linarith
    | cvx K' hK' =>
      have hK'2 : 2 ≤ K'.card := (Finset.mem_filter.mp hK').2.1
      have hK'eq : K' = K := Finset.eq_univ_of_card K' (by
        have := Finset.card_le_univ K'; omega)
      exact absurd (by subst hK'eq; rfl) hw
  have hwall_z : ∀ z : ℂ, wallFunctional (Wall.cvx K hK) (p₀ + z • v) = 2 * z := by
    intro z
    rw [hp_shift z]
    simp only [wallFunctional, cvxFunctional, selbergParam]
    have hsum : ∑ pq ∈ K.offDiag, (if pq.1 = pq.2 then (0 : ℂ) else -1 / 2 + z) =
        (K.offDiag.card : ℂ) * (-1 / 2 + z) := by
      rw [Finset.sum_congr rfl (fun pq hpq ↦ by rw [if_neg (Finset.mem_offDiag.mp hpq).2.2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum, hKoff_card, hKc]; push_cast; ring
  have hv : wallFunctional (Wall.cvx K hK) (p₀ + v) ≠ 0 := by
    have := hwall_z 1; simp only [one_smul, mul_one] at this; rw [this]; norm_num
  have hres := posetSelberg_residue_ordConnected K hK h0 hpos hv
  -- Evaluate the outer integral on `QuotientPoset P K hKord` (unique element `⟨none⟩`)
  letI : Unique (QuotientPoset P K hKord) :=
    { default := ⟨none⟩
      uniq := fun q ↦ by
        rcases q with ⟨_ | v⟩
        · rfl
        · exact absurd (Finset.mem_univ v.1) v.2 }
  have hout_eq : posetSelbergIntegralℂ (QuotientPoset P K hKord) (cvxOuterParam K hKord p₀) =
      Complex.betaIntegral (2 * σ - 1) (2 * τ - 1) := by
    rw [posetSelbergIntegralℂ_of_unique]
    congr 1
    · change (cvxOuterParam K hKord p₀).1 ⟨none⟩ = 2 * σ - 1
      simp only [cvxOuterParam, p₀, selbergParam]
      rw [Finset.sum_const, nsmul_eq_mul, hKc]; push_cast; ring
    · change (cvxOuterParam K hKord p₀).2.1 ⟨none⟩ = 2 * τ - 1
      simp only [cvxOuterParam, p₀, selbergParam]
      rw [Finset.sum_const, nsmul_eq_mul, hKc]; push_cast; ring
  -- Evaluate the inner sum: `cvxMinMaxFinset K` has 2 elements, each inner poset is empty (`= 1`)
  have hsum_eq : ∑ p ∈ cvxMinMaxFinset K,
      posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ p.1 ∧ x ≠ p.2}
        (cvxInnerParam K p.1 p.2 p₀) = 2 := by
    have heach : ∀ p ∈ cvxMinMaxFinset K,
        posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ p.1 ∧ x ≠ p.2}
          (cvxInnerParam K p.1 p.2 p₀) = 1 := by
      intro p hp
      rcases p with ⟨a, b⟩
      simp only [cvxMinMaxFinset, Finset.mem_filter] at hp
      have hne : a ≠ b := hp.2.1
      haveI : IsEmpty {x : P // x ∈ K ∧ x ≠ a ∧ x ≠ b} := ⟨fun ⟨x, _, h1, h2⟩ ↦ by
        have hx : x.val.val < 2 := x.val.isLt
        have ha : a.val.val < 2 := a.val.isLt
        have hb : b.val.val < 2 := b.val.isLt
        have h1' : x.val.val ≠ a.val.val := fun h ↦ h1 (by cases x; cases a; congr; exact Fin.ext h)
        have h2' : x.val.val ≠ b.val.val := fun h ↦ h2 (by cases x; cases b; congr; exact Fin.ext h)
        have h12 : a.val.val ≠ b.val.val := fun h ↦ hne (by cases a; cases b; congr; exact Fin.ext h)
        omega⟩
      exact posetSelbergIntegralℂ_of_isEmpty _
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_mm : (cvxMinMaxFinset K).card = 2 := by
      have heq : cvxMinMaxFinset K = {(⟨⟨0, by omega⟩⟩, ⟨⟨1, by omega⟩⟩),
          (⟨⟨1, by omega⟩⟩, ⟨⟨0, by omega⟩⟩)} := by
        ext ⟨a, b⟩
        simp only [cvxMinMaxFinset, K, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, _, _⟩
          have ha : a.val.val < 2 := a.val.isLt
          have hb : b.val.val < 2 := b.val.isLt
          have hne : a.val.val ≠ b.val.val := fun h ↦ hab (by cases a; cases b; congr; exact Fin.ext h)
          have hdisj : (a.val.val = 0 ∧ b.val.val = 1) ∨ (a.val.val = 1 ∧ b.val.val = 0) := by omega
          rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by cases a; congr; exact Fin.ext h1, by cases b; congr; exact Fin.ext h2⟩
          · right; exact ⟨by cases a; congr; exact Fin.ext h1, by cases b; congr; exact Fin.ext h2⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            refine ⟨by decide, fun x _ hle ↦ hle, fun x _ hle ↦ hle.symm⟩
      rw [heq]; decide
    rw [hcard_mm]; norm_num
  have hbeta_eq : 2 * Complex.betaIntegral (2 * σ - 1) (2 * τ - 1) =
      2 * (Complex.Gamma (2 * σ - 1) * Complex.Gamma (2 * τ - 1) /
        Complex.Gamma (2 * σ + 2 * τ - 2)) := by
    have hs : 0 < (2 * σ - 1).re := by simp; linarith
    have ht : 0 < (2 * τ - 1).re := by simp; linarith
    have hst : 0 < ((2 * σ - 1) + (2 * τ - 1)).re := by
      rw [Complex.add_re]; linarith
    have hGne : Complex.Gamma ((2 * σ - 1) + (2 * τ - 1)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hst
    have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
    have hsum_arg : (2 * σ - 1) + (2 * τ - 1) = 2 * σ + 2 * τ - 2 := by ring
    rw [hsum_arg] at hGne hbg
    congr 1
    exact (eq_div_iff hGne).mpr (by rw [mul_comm, ← hbg])
  refine ⟨?_, hbeta_eq⟩
  rw [hout_eq, hsum_eq, mul_comm] at hres
  refine hres.congr fun z ↦ ?_
  rw [hwall_z z, hp_shift z]
  rfl

end PosetSelbergMeromorphic
