import PaperLib.NumberTheory.MultipleZeta.PosetIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.Fin.Tuple.Sort

open MeasureTheory Set BigOperators
open scoped Classical

namespace PosetSelbergHelper

section Rank

noncomputable def posetRank {P : Type*} [Fintype P] [PartialOrder P] (x : P) : ℕ :=
  letI := Classical.decPred (· < x)
  (Finset.univ.filter (· < x)).card

lemma posetRank_lt_card {P : Type*} [Fintype P] [PartialOrder P] (x : P) :
    posetRank x < Fintype.card P := by
  classical
  unfold posetRank
  rw [← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro h
  have hx : x ∈ Finset.univ.filter (· < x) := by
    convert h.symm ▸ Finset.mem_univ x
  exact (Finset.mem_filter.mp hx).2.false

lemma posetRank_strictMono {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (hyx : y < x) : posetRank y < posetRank x := by
  classical
  unfold posetRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hyx
  · intro h
    have hy : y ∈ Finset.univ.filter (· < x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
    have h' : y ∈ Finset.univ.filter (· < y) := by
      convert h.symm ▸ hy
    exact (Finset.mem_filter.mp h').2.false

end Rank

section Sufficiency

def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {u | (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono u}

lemma measurableSet_simplex (m : ℕ) : MeasurableSet (simplex m) := by
  have heq : simplex m = (⋂ i : Fin m, {u : Fin m → ℝ | u i ∈ Set.Ioo (0 : ℝ) 1}) ∩
      ⋂ i : Fin m, ⋂ j : Fin m, {u : Fin m → ℝ | i < j → u i < u j} := by
    ext u
    simp only [simplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, StrictMono]
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i))
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  by_cases hij : i < j
  · simp only [hij, forall_const]
    exact (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  · simp only [hij, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

lemma abel_prod_le_one {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i < 1) (hmono : StrictMono u)
    {w : Fin (m + 1) → ℝ}
    (hw : ∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), w i) :
    ∏ i : Fin (m + 1), (u i) ^ (w i) ≤ 1 := by
  have hstep : ∀ k : ℕ, ∀ hk : k < m + 1,
      ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), (u i) ^ (w i) ≤
        (u ⟨k, hk⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ 0) = {⟨0, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.prod_singleton, Finset.sum_singleton]
    | succ k ih =>
      intro hk1
      have hk : k < m + 1 := Nat.lt_of_succ_lt hk1
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k + 1) =
          insert ⟨k + 1, hk1⟩ (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : ⟨k + 1, hk1⟩ ∉ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k) := by
        simp
      rw [hfilt, Finset.prod_insert hnot, Finset.sum_insert hnot]
      have ihk := ih hk
      have hpow_nonneg : 0 ≤ (u ⟨k + 1, hk1⟩) ^ (w ⟨k + 1, hk1⟩) :=
        Real.rpow_nonneg (hu _).1.le _
      have hr_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i := by
        have hEq : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k) =
            Finset.univ.filter (· ≤ ⟨k, hk⟩) := by
          ext i; simp [Fin.le_def]
        rw [hEq]
        exact hw ⟨k, hk⟩
      have hle_u : (u ⟨k, hk⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) ≤
          (u ⟨k + 1, hk1⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) :=
        Real.rpow_le_rpow (hu _).1.le (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le hr_nonneg
      calc (u ⟨k + 1, hk1⟩) ^ (w ⟨k + 1, hk1⟩) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), (u i) ^ (w i)
          ≤ (u ⟨k + 1, hk1⟩) ^ (w ⟨k + 1, hk1⟩) *
              (u ⟨k, hk⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) :=
            mul_le_mul_of_nonneg_left ihk hpow_nonneg
        _ ≤ (u ⟨k + 1, hk1⟩) ^ (w ⟨k + 1, hk1⟩) *
              (u ⟨k + 1, hk1⟩) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) :=
            mul_le_mul_of_nonneg_left hle_u hpow_nonneg
        _ = (u ⟨k + 1, hk1⟩) ^
              (w ⟨k + 1, hk1⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), w i) :=
            (Real.rpow_add (hu _).1 _ _).symm
  have hall : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ m) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hlast := hstep m (Nat.lt_succ_self m)
  rw [hall] at hlast
  refine hlast.trans ?_
  have hlast_r : 0 ≤ ∑ i : Fin (m + 1), w i := by
    have hEq : (Finset.univ : Finset (Fin (m + 1))) = Finset.univ.filter (· ≤ ⟨m, Nat.lt_succ_self m⟩) := by
      ext i; simp [Fin.le_def]; omega
    rw [hEq]
    exact hw ⟨m, Nat.lt_succ_self m⟩
  exact Real.rpow_le_one (hu _).1.le (hu _).2.le hlast_r

lemma integrableOn_univ_pi_Ioo {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun u : ι → ℝ ↦ ∏ i : ι, (u i) ^ (d - 1))
      (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1) := by
  let g : ι → ℝ → ℝ := fun _ r ↦ r ^ (d - 1)
  have hg : ∀ i : ι, Integrable (g i) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun _ ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith) (a := 0) (b := 1))
  change IntegrableOn (fun u : ι → ℝ ↦ ∏ i : ι, g i (u i))
    (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1)
  unfold IntegrableOn
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod hg

lemma integrableOn_simplex {m : ℕ} {c : Fin m → ℝ}
    (hc : ∀ j : Fin m, 0 < ∑ i ∈ Finset.univ.filter (· ≤ j), c i) :
    IntegrableOn (fun u : Fin m → ℝ ↦ ∏ i : Fin m, (u i) ^ (c i - 1)) (simplex m) := by
  cases m with
  | zero =>
    have : IsFiniteMeasure (volume.restrict (simplex 0)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          (by rw [volume_pi, Measure.pi_univ]; norm_num)⟩
    exact Integrable.of_finite
  | succ m =>
    let S : Fin (m + 1) → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (· ≤ j), c i
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty S
    have hδ : 0 < δ := by
      dsimp [δ]
      rw [Finset.lt_inf'_iff]
      exact fun j _ ↦ hc j
    let d : ℝ := δ / ((m + 1 : ℕ) : ℝ)
    have hd_pos : 0 < d := by positivity
    have hw : ∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), (c i - d) := fun j ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (· ≤ j)).card : ℝ) ≤ (m + 1 : ℕ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hmul : ((Finset.univ.filter (· ≤ j)).card : ℝ) * d ≤ ((m + 1 : ℕ) : ℝ) * d :=
        mul_le_mul_of_nonneg_right hcard hd_pos.le
      have hmd : ((m + 1 : ℕ) : ℝ) * d = δ := by
        dsimp [d]; field_simp
      have hδS : δ ≤ S j := Finset.inf'_le _ (Finset.mem_univ j)
      linarith
    have hcube : IntegrableOn (fun u : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (u i) ^ (d - 1))
        (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioo (0 : ℝ) 1) :=
      integrableOn_univ_pi_Ioo hd_pos
    have hdom : IntegrableOn (fun u : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (u i) ^ (d - 1))
        (simplex (m + 1)) :=
      hcube.mono_set fun u hu i _ ↦ hu.1 i
    have hmeas : AEStronglyMeasurable
        (fun u : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), (u i) ^ (c i - 1))
        (volume.restrict (simplex (m + 1))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_simplex (m + 1))
      exact continuousOn_finsetProd Finset.univ fun i _ ↦
        (continuousOn_id.rpow_const fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne').comp
          (continuous_apply i).continuousOn fun u hu ↦ hu.1 i
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplex (m + 1))] with u hu
    have hu_pos : ∀ i, 0 < u i := fun i ↦ (hu.1 i).1
    have hprod_nonneg : 0 ≤ ∏ i : Fin (m + 1), (u i) ^ (c i - 1) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu_pos i).le _
    rw [Real.norm_of_nonneg hprod_nonneg]
    have hsplit : ∏ i : Fin (m + 1), (u i) ^ (c i - 1) =
        (∏ i : Fin (m + 1), (u i) ^ (d - 1)) * ∏ i : Fin (m + 1), (u i) ^ (c i - d) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_add (hu_pos i)]
      congr 1; ring
    rw [hsplit]
    exact mul_le_of_le_one_right
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu_pos i).le _)
      (abel_prod_le_one hu.1 hu.2 hw)

def gapSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {Δ | (∀ i, 0 < Δ i) ∧ ∑ i : Fin n, Δ i < 1}

lemma measurableSet_gapSimplex (n : ℕ) : MeasurableSet (gapSimplex n) := by
  have heq : gapSimplex n = (⋂ i : Fin n, {Δ : Fin n → ℝ | 0 < Δ i}) ∩
      {Δ : Fin n → ℝ | ∑ i : Fin n, Δ i < 1} := by
    ext Δ; simp [gapSimplex]
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun i ↦ (isOpen_lt continuous_const (continuous_apply i)).measurableSet)
    (measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)

noncomputable def toU (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun Δ i := ∑ j ∈ Finset.univ.filter (· ≤ i), Δ j
  invFun u i := if h : i.1 = 0 then u i else u i - u ⟨i.1 - 1, by omega⟩
  left_inv Δ := by
    ext i
    dsimp
    split_ifs with h
    · have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
        omega
      rw [hfilt, Finset.sum_singleton]
    · have hfilt : Finset.univ.filter (· ≤ i) =
          insert i (Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n))) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.le_def]
        omega
      have hnot : i ∉ Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n)) := by
        simp [Fin.le_def]; omega
      rw [hfilt, Finset.sum_insert hnot, add_sub_cancel_right]
  right_inv u := by
    ext i
    dsimp
    have hsum : ∀ k : ℕ, ∀ hk : k < n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k),
          (if h : j.1 = 0 then u j else u j - u ⟨j.1 - 1, by omega⟩) = u ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton]
        simp only [↓reduceDIte]
      | succ k ih =>
        intro hk1
        have hk : k < n := Nat.lt_of_succ_lt hk1
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k + 1) =
            insert ⟨k + 1, hk1⟩ (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)) := by
          ext j; simp [Fin.ext_iff]; omega
        have hnot : ⟨k + 1, hk1⟩ ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k) := by
          simp
        rw [hfilt, Finset.sum_insert hnot, ih hk]
        simp
    have hEq : Finset.univ.filter (· ≤ i) = Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) := by
      ext j; simp only [Fin.le_def]
    rw [hEq]
    exact hsum i.1 i.2
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp; exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp
    by_cases h : i.1 = 0
    · simp only [h, ↓reduceDIte]; exact measurable_pi_apply i
    · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply i).sub (measurable_pi_apply _)

lemma toU_measurePreserving (n : ℕ) : MeasurePreserving (toU n) volume volume := by
  induction n with
  | zero =>
    refine ⟨(toU 0).measurable, ?_⟩
    ext s _
    rw [Measure.map_apply (toU 0).measurable (MeasurableSet.of_discrete)]
    congr 1; ext f; simp only [Set.mem_preimage]; rw [Subsingleton.elim (toU 0 f) f]
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨(toU 1).measurable, ?_⟩
      have h_id : (toU 1 : (Fin 1 → ℝ) → (Fin 1 → ℝ)) = id := by
        ext Δ i
        dsimp [toU]
        have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ ↦ Subsingleton.elim j i, fun h ↦ h ▸ le_rfl⟩
        rw [hfilt, Finset.sum_singleton]
      rw [h_id, Measure.map_id]
    | succ n' =>
      let e_succ : (Fin (n' + 2) → ℝ) ≃ᵐ ℝ × (Fin (n' + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (n' + 1)))
      have he_succ : MeasurePreserving e_succ volume volume :=
        volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (n' + 1))
      let shear : ℝ × (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin (n' + 1) → ℝ) :=
        { toFun := fun p ↦ ⟨(toU (n' + 1) p.2) ⟨n', Nat.lt_succ_self n'⟩ + p.1, toU (n' + 1) p.2⟩
          invFun := fun p ↦ ⟨p.1 - p.2 ⟨n', Nat.lt_succ_self n'⟩, (toU (n' + 1)).symm p.2⟩
          left_inv := fun ⟨d, Δ'⟩ ↦ by ext <;> simp
          right_inv := fun ⟨y, u'⟩ ↦ by ext <;> simp
          measurable_toFun := Measurable.prodMk
            (((measurable_pi_apply _).comp ((toU (n' + 1)).measurable.comp measurable_snd)).add measurable_fst)
            ((toU (n' + 1)).measurable.comp measurable_snd)
          measurable_invFun := Measurable.prodMk
            (measurable_fst.sub ((measurable_pi_apply _).comp measurable_snd))
            ((toU (n' + 1)).symm.measurable.comp measurable_snd) }
      have hshear_mp : MeasurePreserving shear volume volume := by
        let step1 : ℝ × (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin (n' + 1) → ℝ) :=
          MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (toU (n' + 1))
        have hstep1 : MeasurePreserving step1 volume volume :=
          (MeasurePreserving.id volume).prod ih
        let step2 : ℝ × (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin (n' + 1) → ℝ) :=
          { toFun := fun p ↦ ⟨p.2 ⟨n', Nat.lt_succ_self n'⟩ + p.1, p.2⟩
            invFun := fun p ↦ ⟨p.1 - p.2 ⟨n', Nat.lt_succ_self n'⟩, p.2⟩
            left_inv := fun ⟨d, u'⟩ ↦ by simp
            right_inv := fun ⟨y, u'⟩ ↦ by simp
            measurable_toFun := Measurable.prodMk
              (((measurable_pi_apply _).comp measurable_snd).add measurable_fst) measurable_snd
            measurable_invFun := Measurable.prodMk
              (measurable_fst.sub ((measurable_pi_apply _).comp measurable_snd)) measurable_snd }
        have hstep2 : MeasurePreserving step2 volume volume := by
          rw [Measure.volume_eq_prod]
          refine ⟨step2.measurable, ?_⟩
          refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
          rw [Measure.map_apply step2.measurable (hs.prod ht),
            Measure.prod_apply_symm (step2.measurable (hs.prod ht))]
          have hsec : ∀ u' : Fin (n' + 1) → ℝ,
              volume ((fun d : ℝ ↦ (d, u')) ⁻¹' (step2 ⁻¹' (s ×ˢ t))) =
                t.indicator (fun _ ↦ volume s) u' := fun u' ↦ by
            by_cases hu' : u' ∈ t
            · simp only [Set.indicator_of_mem hu']
              have hpre : (fun d : ℝ ↦ (d, u')) ⁻¹' (step2 ⁻¹' (s ×ˢ t)) =
                  (fun d : ℝ ↦ u' ⟨n', Nat.lt_succ_self n'⟩ + d) ⁻¹' s := by
                ext d; simp [step2, hu']
              rw [hpre, (measurePreserving_add_left volume _).measure_preimage hs.nullMeasurableSet]
            · simp only [Set.indicator_of_notMem hu']
              have hpre : (fun d : ℝ ↦ (d, u')) ⁻¹' (step2 ⁻¹' (s ×ˢ t)) = ∅ := by
                ext d; simp [step2, hu']
              rw [hpre, measure_empty]
          simp_rw [hsec, lintegral_indicator ht, setLIntegral_const]
        have hshear_eq : (shear : ℝ × (Fin (n' + 1) → ℝ) → ℝ × (Fin (n' + 1) → ℝ)) = step2 ∘ step1 := by
          ext ⟨d, Δ'⟩ <;> rfl
        rw [hshear_eq]
        exact hstep2.comp hstep1
      have htoU_eq : (toU (n' + 2) : (Fin (n' + 2) → ℝ) → (Fin (n' + 2) → ℝ)) =
          e_succ.symm ∘ shear ∘ e_succ := by
        ext Δ i
        by_cases hi : i = Fin.last (n' + 1)
        · subst hi
          have heq1 : (e_succ.symm (shear (e_succ Δ))) (Fin.last (n' + 1)) =
              (shear (e_succ Δ)).1 := by
            simp [e_succ]
          have hshear1 : (shear (e_succ Δ)).1 =
              ∑ j ∈ Finset.univ.filter (· ≤ (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1))), (e_succ Δ).2 j +
                (e_succ Δ).1 := rfl
          change ∑ j ∈ Finset.univ.filter (· ≤ Fin.last (n' + 1)), Δ j =
            e_succ.symm (shear (e_succ Δ)) (Fin.last (n' + 1))
          rw [heq1, hshear1]
          have hfilt : Finset.univ.filter (· ≤ Fin.last (n' + 1)) = Finset.univ := by
            ext j; simp [Fin.le_last]
          rw [hfilt]
          have hsum_init : ∑ j ∈ Finset.univ.filter (· ≤ (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1))),
              (e_succ Δ).2 j = ∑ j : Fin (n' + 1), Δ (Fin.castSucc j) := by
            have hfilt' : Finset.univ.filter (· ≤ (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1))) = Finset.univ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
              exact iff_true_intro (Nat.le_of_lt_succ j.2)
            rw [hfilt']
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change Δ ((Fin.last (n' + 1)).succAbove j) = Δ j.castSucc
            rw [Fin.succAbove_last]
          rw [hsum_init, Fin.sum_univ_castSucc]
          simp [e_succ, add_comm]
        · obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          have heq2 : (e_succ.symm (shear (e_succ Δ))) i₀.castSucc =
              (shear (e_succ Δ)).2 i₀ := by
            simp [e_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hshear2 : (shear (e_succ Δ)).2 i₀ =
              ∑ j ∈ Finset.univ.filter (· ≤ i₀), (e_succ Δ).2 j := rfl
          change ∑ j ∈ Finset.univ.filter (· ≤ i₀.castSucc), Δ j =
            e_succ.symm (shear (e_succ Δ)) i₀.castSucc
          rw [heq2, hshear2]
          symm
          refine Finset.sum_bij (fun (j : Fin (n' + 1)) _ ↦ j.castSucc) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_le_castSucc_iff] at hj ⊢
            exact hj
          · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj_ne : j ≠ Fin.last (n' + 1) := by
              intro h; subst h; exact absurd hj (not_le.mpr i₀.castSucc_lt_last)
            obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hj_ne
            exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_le_castSucc_iff.mp hj⟩, rfl⟩
          · intro j _; change Δ ((Fin.last (n' + 1)).succAbove j) = Δ j.castSucc; rw [Fin.succAbove_last]
      have htoU_eq' : (toU (n' + 2) : (Fin (n' + 2) → ℝ) → (Fin (n' + 2) → ℝ)) =
          (e_succ.trans (shear.trans e_succ.symm)) := htoU_eq
      rw [htoU_eq']
      exact he_succ.symm.comp (hshear_mp.comp he_succ)

lemma toU_mem_simplex_iff {n : ℕ} {Δ : Fin n → ℝ} :
    toU n Δ ∈ simplex n ↔ Δ ∈ gapSimplex n := by
  constructor
  · intro ⟨hIoo, hmono⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i.1 = 0
      · have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
          ext j; simp [Fin.ext_iff]; omega
        have h0 := (hIoo i).1
        dsimp [toU] at h0
        rw [hfilt, Finset.sum_singleton] at h0
        exact h0
      · have hlt : (⟨i.1 - 1, by omega⟩ : Fin n) < i := Fin.mk_lt_mk.mpr (by omega)
        have hdiff := hmono hlt
        dsimp [toU] at hdiff
        have hfilt : Finset.univ.filter (· ≤ i) =
            insert i (Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n))) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.le_def]; omega
        have hnot : i ∉ Finset.univ.filter (· ≤ (⟨i.1 - 1, by omega⟩ : Fin n)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
        rw [hfilt, Finset.sum_insert hnot] at hdiff
        linarith
    · cases n with
      | zero => simp
      | succ n =>
        have hlt := (hIoo (Fin.last n)).2
        dsimp [toU] at hlt
        have hfilt : Finset.univ.filter (· ≤ Fin.last n) = Finset.univ := by
          ext j; simp [Fin.le_last]
        rw [hfilt] at hlt
        exact hlt
  · intro ⟨hpos, hsum⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · dsimp [toU]
      exact Finset.sum_pos (fun k _ ↦ hpos k) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    · calc ∑ k ∈ Finset.univ.filter (· ≤ i), Δ k
          ≤ ∑ k : Fin n, Δ k := Finset.sum_le_univ_sum_of_nonneg fun k ↦ (hpos k).le
        _ < 1 := hsum
    · have hss : Finset.univ.filter (· ≤ i) ⊂ Finset.univ.filter (· ≤ j) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun k hk ↦ ?_, fun h ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk ⊢
          exact hk.trans hij.le
        · have hj : j ∈ Finset.univ.filter (· ≤ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          rw [← h] at hj
          exact absurd (Finset.mem_filter.mp hj).2 (not_le.mpr hij)
      exact Finset.sum_lt_sum_of_subset hss.subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
        (by simp [not_le.mpr hij]) (hpos j) (fun k _ _ ↦ (hpos k).le)

noncomputable def Δ_full {n : ℕ} (Δ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  if h : k.1 < n then Δ ⟨k.1, h⟩ else 1 - ∑ i : Fin n, Δ i

lemma Δ_full_pos {n : ℕ} {Δ : Fin n → ℝ} (hΔ : Δ ∈ gapSimplex n) (k : Fin (n + 1)) :
    0 < Δ_full Δ k := by
  dsimp [Δ_full]
  split_ifs with h
  · exact hΔ.1 ⟨k.1, h⟩
  · exact sub_pos.mpr hΔ.2

lemma Δ_full_sum {n : ℕ} (Δ : Fin n → ℝ) :
    ∑ k : Fin (n + 1), Δ_full Δ k = 1 := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ k : Fin n, Δ_full Δ k.castSucc = ∑ k : Fin n, Δ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [Δ_full]
    simp [k.2]
  have h2 : Δ_full Δ (Fin.last n) = 1 - ∑ i : Fin n, Δ i := by
    dsimp [Δ_full]
    simp
  rw [h1, h2, add_sub_cancel]

lemma toU_eq_sum_Δ_full {n : ℕ} (Δ : Fin n → ℝ) (i : Fin n) :
    toU n Δ i = ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i.1), Δ_full Δ k := by
  dsimp [toU]
  refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_lt : k.1 < n := lt_of_le_of_lt hk i.2
    refine ⟨⟨k.1, hk_lt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    exact hk
  · intro j _
    dsimp [Δ_full]
    simp [j.2]

lemma one_sub_toU_eq_sum_Δ_full {n : ℕ} (Δ : Fin n → ℝ) (i : Fin n) :
    1 - toU n Δ i = ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ i.1 < k.1), Δ_full Δ k := by
  rw [toU_eq_sum_Δ_full, ← Δ_full_sum Δ]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
    (fun k : Fin (n + 1) ↦ k.1 ≤ i.1) (Δ_full Δ)
  have hnot : Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k.1 ≤ i.1) =
      Finset.univ.filter (fun k : Fin (n + 1) ↦ i.1 < k.1) := by
    ext k; simp [not_le]
  rw [hnot] at hpart
  linarith

lemma toU_sub_toU_eq_sum_Δ_full {n : ℕ} (Δ : Fin n → ℝ) {i_q i_p : Fin n} (hqp : i_q < i_p) :
    toU n Δ i_p - toU n Δ i_q =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ i_q.1 < k.1 ∧ k.1 ≤ i_p.1), Δ_full Δ k := by
  rw [toU_eq_sum_Δ_full, toU_eq_sum_Δ_full]
  have hsplit : Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i_p.1) =
      Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i_q.1) ∪
      Finset.univ.filter (fun k : Fin (n + 1) ↦ i_q.1 < k.1 ∧ k.1 ≤ i_p.1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have : i_q.1 < i_p.1 := hqp
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ i_q.1))
      (Finset.univ.filter (fun k : Fin (n + 1) ↦ i_q.1 < k.1 ∧ k.1 ≤ i_p.1)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]

def chamber (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) : Set (Fin n → ℝ) :=
  {Δ ∈ gapSimplex n | ∀ k₁ k₂ : Fin (n + 1), k₁ < k₂ → Δ_full Δ (π k₁) < Δ_full Δ (π k₂)}

lemma measurableSet_chamber (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    MeasurableSet (chamber n π) := by
  have heq : chamber n π = gapSimplex n ∩
      ⋂ k₁ : Fin (n + 1), ⋂ k₂ : Fin (n + 1),
        {Δ : Fin n → ℝ | k₁ < k₂ → Δ_full Δ (π k₁) < Δ_full Δ (π k₂)} := by
    ext Δ; simp [chamber]
  rw [heq]
  refine MeasurableSet.inter (measurableSet_gapSimplex n)
    (MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦ ?_)
  by_cases h : k₁ < k₂
  · simp only [h, forall_const]
    have hm : ∀ k : Fin (n + 1), Measurable (fun Δ : Fin n → ℝ ↦ Δ_full Δ k) := fun k ↦ by
      dsimp [Δ_full]; by_cases h : k.1 < n
      · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [h, ↓reduceDIte]
        exact measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    exact measurableSet_lt (hm (π k₁)) (hm (π k₂))
  · simp only [h, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

noncomputable def shear_m_aux (n : ℕ) (m₀ : Fin n) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun Δ i := if i = m₀ then 1 - ∑ j : Fin n, Δ j else Δ i
  invFun Δ i := if i = m₀ then 1 - ∑ j : Fin n, Δ j else Δ i
  left_inv Δ := by
    ext i
    dsimp
    by_cases hi : i = m₀
    · subst hi
      simp only [↓reduceIte]
      have hsum : ∑ j : Fin n, (if j = i then 1 - ∑ k : Fin n, Δ k else Δ j) =
          (1 - ∑ k : Fin n, Δ k) + ∑ j ∈ Finset.univ.erase i, Δ j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [hsum]
      have hsum2 : ∑ k : Fin n, Δ k = Δ i + ∑ j ∈ Finset.univ.erase i, Δ j :=
        (Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ i)).symm
      linarith
    · simp [hi]
  right_inv Δ := by
    ext i
    dsimp
    by_cases hi : i = m₀
    · subst hi
      simp only [↓reduceIte]
      have hsum : ∑ j : Fin n, (if j = i then 1 - ∑ k : Fin n, Δ k else Δ j) =
          (1 - ∑ k : Fin n, Δ k) + ∑ j ∈ Finset.univ.erase i, Δ j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [hsum]
      have hsum2 : ∑ k : Fin n, Δ k = Δ i + ∑ j ∈ Finset.univ.erase i, Δ j :=
        (Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ i)).symm
      linarith
    · simp [hi]
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp
    by_cases hi : i = m₀
    · simp only [hi, ↓reduceIte]
      exact measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    · simp only [hi, ↓reduceIte]
      exact measurable_pi_apply i
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp
    by_cases hi : i = m₀
    · simp only [hi, ↓reduceIte]
      exact measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    · simp only [hi, ↓reduceIte]
      exact measurable_pi_apply i

noncomputable def shear_m (n : ℕ) (m : Fin (n + 1)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  if hm : m.1 < n then shear_m_aux n ⟨m.1, hm⟩ else MeasurableEquiv.refl (Fin n → ℝ)

lemma shear_m_measurePreserving (n : ℕ) (m : Fin (n + 1)) :
    MeasurePreserving (shear_m n m) volume volume := by
  cases n with
  | zero =>
    simp only [shear_m, Nat.not_lt_zero, ↓reduceDIte]
    exact MeasurePreserving.id volume
  | succ n' =>
    dsimp [shear_m]
    split_ifs with hm
    · let m₀ : Fin (n' + 1) := ⟨m.1, hm⟩
      let e_succ : (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin n' → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) m₀
      have he_succ : MeasurePreserving e_succ volume volume :=
        volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) m₀
      let flip : ℝ × (Fin n' → ℝ) ≃ᵐ ℝ × (Fin n' → ℝ) :=
        { toFun := fun p ↦ ⟨(1 - ∑ j : Fin n', p.2 j) - p.1, p.2⟩
          invFun := fun p ↦ ⟨(1 - ∑ j : Fin n', p.2 j) - p.1, p.2⟩
          left_inv := fun ⟨y, v⟩ ↦ by ext <;> [dsimp; rfl]; ring
          right_inv := fun ⟨y, v⟩ ↦ by ext <;> [dsimp; rfl]; ring
          measurable_toFun := Measurable.prodMk
            ((measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_pi_apply j).comp measurable_snd)).sub measurable_fst)
            measurable_snd
          measurable_invFun := Measurable.prodMk
            ((measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_pi_apply j).comp measurable_snd)).sub measurable_fst)
            measurable_snd }
      have hflip : MeasurePreserving flip volume volume := by
        rw [Measure.volume_eq_prod]
        refine ⟨flip.measurable, ?_⟩
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        rw [Measure.map_apply flip.measurable (hs.prod ht),
          Measure.prod_apply_symm (flip.measurable (hs.prod ht))]
        have hsec : ∀ v : Fin n' → ℝ,
            volume ((fun y : ℝ ↦ (y, v)) ⁻¹' (flip ⁻¹' (s ×ˢ t))) =
              t.indicator (fun _ ↦ volume s) v := fun v ↦ by
          by_cases hv : v ∈ t
          · simp only [Set.indicator_of_mem hv]
            have hpre : (fun y : ℝ ↦ (y, v)) ⁻¹' (flip ⁻¹' (s ×ˢ t)) =
                (fun y : ℝ ↦ (1 - ∑ j : Fin n', v j) - y) ⁻¹' s := by
              ext y; dsimp [flip]; simp [hv]
            rw [hpre, (volume.measurePreserving_sub_left (1 - ∑ j : Fin n', v j)).measure_preimage
              hs.nullMeasurableSet]
          · simp only [Set.indicator_of_notMem hv]
            have hpre : (fun y : ℝ ↦ (y, v)) ⁻¹' (flip ⁻¹' (s ×ˢ t)) = ∅ := by
              ext y; simp [flip, hv]
            rw [hpre, measure_empty]
        simp_rw [hsec, lintegral_indicator ht, setLIntegral_const]
      have h_eq : (shear_m_aux (n' + 1) m₀ : (Fin (n' + 1) → ℝ) → (Fin (n' + 1) → ℝ)) =
          (e_succ.trans (flip.trans e_succ.symm)) := by
        ext Δ i
        by_cases hi : i = m₀
        · subst hi
          have h1 : (e_succ.symm (flip (e_succ Δ))) m₀ = (flip (e_succ Δ)).1 := by simp [e_succ]
          have h2 : (flip (e_succ Δ)).1 = (1 - ∑ j : Fin n', (e_succ Δ).2 j) - (e_succ Δ).1 := rfl
          have h3 : shear_m_aux (n' + 1) m₀ Δ m₀ = 1 - ∑ j : Fin (n' + 1), Δ j := by
            simp [shear_m_aux]
          change shear_m_aux (n' + 1) m₀ Δ m₀ = e_succ.symm (flip (e_succ Δ)) m₀
          rw [h3, h1, h2]
          have hsum : ∑ j : Fin (n' + 1), Δ j = Δ m₀ + ∑ j : Fin n', Δ (m₀.succAbove j) := by
            rw [← Fin.sum_univ_succAbove _ m₀]
          have h4 : (e_succ Δ).1 = Δ m₀ := rfl
          have h5 : ∀ j : Fin n', (e_succ Δ).2 j = Δ (m₀.succAbove j) := fun j ↦ rfl
          simp_rw [h4, h5, hsum]; ring
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have h1 : shear_m_aux (n' + 1) m₀ Δ (m₀.succAbove j) = Δ (m₀.succAbove j) := by
            simp [shear_m_aux, hi]
          have h2 : (e_succ.symm (flip (e_succ Δ))) (m₀.succAbove j) = (flip (e_succ Δ)).2 j := by
            simp [e_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]
          change shear_m_aux (n' + 1) m₀ Δ (m₀.succAbove j) = e_succ.symm (flip (e_succ Δ)) (m₀.succAbove j)
          rw [h1, h2]; rfl
      rw [h_eq]
      exact he_succ.symm.comp (hflip.comp he_succ)
    · exact MeasurePreserving.id volume

noncomputable def perm_π (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) : Fin n ≃ Fin n :=
  let m := π ⟨n, Nat.lt_succ_self n⟩
  { toFun := fun k ↦
      let j := π ⟨k.1, by omega⟩
      if h : j.1 < n then ⟨j.1, h⟩ else ⟨m.1, by
        have hk_lt : k.1 < n := k.2
        have hne : j ≠ m := π.injective.ne (by simp [Fin.ext_iff]; omega)
        have hj : j.1 = n := by have := j.2; omega
        have hm : m.1 ≠ n := fun hm' ↦ hne (Fin.ext (by omega))
        have := m.2; omega⟩
    invFun := fun i ↦
      let j : Fin (n + 1) := if m.1 = i.1 then ⟨n, Nat.lt_succ_self n⟩ else ⟨i.1, by omega⟩
      ⟨(π.symm j).1, by
        have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h
          have hj : j = m := by dsimp [m]; rw [← h, Equiv.apply_symm_apply]
          dsimp [j] at hj
          split_ifs at hj with hm
          · have hm_eq : m.1 = n := by rw [← hj]
            omega
          · exact hm (congrArg Fin.val hj).symm
        have := (π.symm j).2
        have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega⟩
    left_inv := fun k ↦ by
      ext
      dsimp
      have hlt_k : k.1 < n := k.2
      have hne : π ⟨k.1, by omega⟩ ≠ m := π.injective.ne (by simp [Fin.ext_iff]; omega)
      by_cases h1 : (π ⟨k.1, by omega⟩).1 < n
      · simp only [h1, ↓reduceDIte]
        have h2 : m.1 ≠ (π ⟨k.1, by omega⟩).1 := fun h ↦ hne (Fin.ext h.symm)
        simp only [h2, ↓reduceIte]
        have heq : (⟨(π ⟨k.1, by omega⟩).1, Nat.lt_succ_of_lt h1⟩ : Fin (n + 1)) = π ⟨k.1, by omega⟩ := Fin.ext rfl
        have hk' : (π.symm ⟨(π ⟨k.1, by omega⟩).1, Nat.lt_succ_of_lt h1⟩).1 = k.1 := by
          rw [heq, Equiv.symm_apply_apply]
        exact hk'
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
        have hk_n1 : k.1 < n + 1 := Nat.lt_succ_of_lt k.2
        have hj : π ⟨k.1, hk_n1⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
          ext; exact Nat.le_antisymm (Nat.lt_succ_iff.mp (π ⟨k.1, hk_n1⟩).2) (not_lt.mp h1)
        have hk' : (π.symm ⟨n, Nat.lt_succ_self n⟩).1 = k.1 := by
          rw [← hj, Equiv.symm_apply_apply]
        exact hk'
    right_inv := fun i ↦ by
      ext
      dsimp
      by_cases h1 : m.1 = i.1
      · simp only [h1, ↓reduceIte]
        have h2 : ¬ (π ⟨(π.symm ⟨n, Nat.lt_succ_self n⟩).1, by omega⟩).1 < n := by
          have heq : (⟨(π.symm ⟨n, Nat.lt_succ_self n⟩).1, by omega⟩ : Fin (n + 1)) =
              π.symm ⟨n, Nat.lt_succ_self n⟩ := Fin.ext rfl
          rw [heq, Equiv.apply_symm_apply]
          exact lt_irrefl n
        simp only [h2, ↓reduceDIte]
      · simp only [h1, ↓reduceIte]
        have h2 : (π ⟨(π.symm ⟨i.1, by omega⟩).1, by omega⟩).1 < n := by
          have heq : (⟨(π.symm ⟨i.1, by omega⟩).1, by omega⟩ : Fin (n + 1)) =
              π.symm ⟨i.1, by omega⟩ := Fin.ext rfl
          rw [heq, Equiv.apply_symm_apply]
          exact i.2
        simp only [h2, ↓reduceDIte]
        have heq : (⟨(π.symm ⟨i.1, by omega⟩).1, by omega⟩ : Fin (n + 1)) =
            π.symm ⟨i.1, by omega⟩ := Fin.ext rfl
        have h_app : (π (π.symm ⟨i.1, by omega⟩)).1 = i.1 := by
          rw [Equiv.apply_symm_apply]
        rw [← heq] at h_app
        exact h_app }

noncomputable def Φ_π (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  (shear_m n (π ⟨n, Nat.lt_succ_self n⟩)).trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm)

lemma Φ_π_measurePreserving (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (Φ_π n π) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm).comp
    (shear_m_measurePreserving n (π ⟨n, Nat.lt_succ_self n⟩))

lemma Φ_π_apply (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (Δ : Fin n → ℝ) (k : Fin n) :
    Φ_π n π Δ k = Δ_full Δ (π ⟨k.1, by omega⟩) := by
  dsimp [Φ_π]
  have heq : MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm
      (shear_m n (π ⟨n, Nat.lt_succ_self n⟩) Δ) k =
      shear_m n (π ⟨n, Nat.lt_succ_self n⟩) Δ (perm_π n π k) := by
    have hk' : k = (perm_π n π).symm (perm_π n π k) := ((perm_π n π).symm_apply_apply k).symm
    conv_lhs => rw [hk']
    change Equiv.piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm _ ((perm_π n π).symm (perm_π n π k)) = _
    rw [Equiv.piCongrLeft_apply_apply]
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (perm_π n π).symm
      (shear_m n (π ⟨n, Nat.lt_succ_self n⟩) Δ) k = Δ_full Δ (π ⟨k.1, by omega⟩)
  rw [heq]
  by_cases hm : (π ⟨n, Nat.lt_succ_self n⟩).1 < n <;>
    by_cases hlt : (π ⟨k.1, k.2.trans (Nat.lt_succ_self n)⟩).1 < n
  · have hne : (⟨(π ⟨k.1, by omega⟩).1, hlt⟩ : Fin n) ≠ ⟨(π ⟨n, Nat.lt_succ_self n⟩).1, hm⟩ := by
      intro h
      have hval : (π ⟨k.1, by omega⟩).1 = (π ⟨n, Nat.lt_succ_self n⟩).1 := by
        simpa [Fin.ext_iff] using h
      have hinj := π.injective (Fin.ext hval)
      have : k.1 = n := congrArg Fin.val hinj
      have := k.2; omega
    simp [shear_m, shear_m_aux, perm_π, Δ_full, hm, hlt, hne]
  · simp [shear_m, shear_m_aux, perm_π, Δ_full, hm, hlt]
  · simp [shear_m, shear_m_aux, perm_π, Δ_full, hm, hlt]
  · exfalso
    have hlt_k : k.1 < n := k.2
    have hj : (π ⟨k.1, by omega⟩).1 = n := by
      have := (π ⟨k.1, by omega⟩).2; omega
    have hm_n : (π ⟨n, Nat.lt_succ_self n⟩).1 = n := by
      have := (π ⟨n, Nat.lt_succ_self n⟩).2; omega
    have hne : π ⟨k.1, by omega⟩ ≠ π ⟨n, Nat.lt_succ_self n⟩ :=
      π.injective.ne (by simp [Fin.ext_iff]; omega)
    exact hne (Fin.ext (hj.trans hm_n.symm))

lemma Φ_π_mem_simplex {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {Δ : Fin n → ℝ}
    (hΔ : Δ ∈ chamber n π) : Φ_π n π Δ ∈ simplex n := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, fun k₁ k₂ hk ↦ ?_⟩
  · rw [Φ_π_apply]; exact Δ_full_pos hΔ.1 _
  · rw [Φ_π_apply]
    calc Δ_full Δ (π ⟨k.1, by omega⟩)
        < Δ_full Δ (π ⟨n, Nat.lt_succ_self n⟩) := hΔ.2 _ _ (Fin.mk_lt_mk.mpr k.2)
      _ ≤ ∑ j : Fin (n + 1), Δ_full Δ j :=
          Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) (Finset.mem_univ _)
      _ = 1 := Δ_full_sum Δ
  · rw [Φ_π_apply, Φ_π_apply]
    exact hΔ.2 _ _ (Fin.mk_lt_mk.mpr hk)

lemma chamber_largest_ge {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {Δ : Fin n → ℝ}
    (hΔ : Δ ∈ chamber n π) :
    1 / (n + 1 : ℝ) ≤ Δ_full Δ (π ⟨n, Nat.lt_succ_self n⟩) ∧
      Δ_full Δ (π ⟨n, Nat.lt_succ_self n⟩) ≤ 1 := by
  let m := π ⟨n, Nat.lt_succ_self n⟩
  have hle : ∀ j : Fin (n + 1), Δ_full Δ j ≤ Δ_full Δ m := fun j ↦ by
    by_cases hj : j = m
    · rw [hj]
    · have hj_lt : (π.symm j).1 < n := by
        have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦
          hj (by dsimp [m]; rw [← h, Equiv.apply_symm_apply])
        have := (π.symm j).2
        have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega
      have := (hΔ.2 (π.symm j) ⟨n, Nat.lt_succ_self n⟩ (Fin.mk_lt_mk.mpr hj_lt)).le
      simpa using this
  constructor
  · have hsum : (1 : ℝ) ≤ (n + 1 : ℝ) * Δ_full Δ m := by
      calc (1 : ℝ) = ∑ j : Fin (n + 1), Δ_full Δ j := (Δ_full_sum Δ).symm
        _ ≤ ∑ _j : Fin (n + 1), Δ_full Δ m := Finset.sum_le_sum fun j _ ↦ hle j
        _ = (n + 1 : ℝ) * Δ_full Δ m := by simp
    rw [div_le_iff₀ (by positivity)]
    linarith
  · calc Δ_full Δ m ≤ ∑ j : Fin (n + 1), Δ_full Δ j :=
        Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) (Finset.mem_univ _)
      _ = 1 := Δ_full_sum Δ

noncomputable def maxIdx {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hm : π ⟨n, Nat.lt_succ_self n⟩ ∉ J) : Fin n :=
  let K : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ π ⟨k.1, by omega⟩ ∈ J
  have hK : K.Nonempty := by
    obtain ⟨j, hj⟩ := hJ
    have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦
      hm (by rw [← h, Equiv.apply_symm_apply]; exact hj)
    have hlt : (π.symm j).1 < n := by
      have := (π.symm j).2
      have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
      omega
    refine ⟨⟨(π.symm j).1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
    rw [heq, Equiv.apply_symm_apply]; exact hj
  K.max' hK

lemma maxIdx_le_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hm : π ⟨n, Nat.lt_succ_self n⟩ ∉ J) (k₀ : Fin n) :
    maxIdx π J hJ hm ≤ k₀ ↔
      J ⊆ Finset.univ.filter fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1 := by
  dsimp [maxIdx]
  rw [Finset.max'_le_iff]
  constructor
  · intro h j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun heq ↦
      hm (by rw [← heq, Equiv.apply_symm_apply]; exact hj)
    have hlt : (π.symm j).1 < n := by
      have := (π.symm j).2
      have : (π.symm j).1 ≠ n := fun heq ↦ hne (Fin.ext heq)
      omega
    have hk : (⟨(π.symm j).1, hlt⟩ : Fin n) ∈
        Finset.univ.filter fun k : Fin n ↦ π ⟨k.1, by omega⟩ ∈ J := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
      rw [heq, Equiv.apply_symm_apply]; exact hj
    exact h _ hk
  · intro h k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hmem := h hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hmem
    exact hmem

lemma sum_Δ_full_bounds {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {Δ : Fin n → ℝ}
    (hΔ : Δ ∈ chamber n π) (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hm : π ⟨n, Nat.lt_succ_self n⟩ ∉ J) :
    Φ_π n π Δ (maxIdx π J hJ hm) ≤ ∑ j ∈ J, Δ_full Δ j ∧
      ∑ j ∈ J, Δ_full Δ j ≤ (n + 1 : ℝ) * Φ_π n π Δ (maxIdx π J hJ hm) := by
  let k_max := maxIdx π J hJ hm
  have hk_mem : π ⟨k_max.1, by omega⟩ ∈ J := by
    have hmem := Finset.max'_mem (Finset.univ.filter fun k : Fin n ↦ π ⟨k.1, by omega⟩ ∈ J)
      (by
        obtain ⟨j, hj⟩ := hJ
        have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦
          hm (by rw [← h, Equiv.apply_symm_apply]; exact hj)
        have hlt : (π.symm j).1 < n := by
          have := (π.symm j).2
          have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
          omega
        refine ⟨⟨(π.symm j).1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
        rw [heq, Equiv.apply_symm_apply]; exact hj)
    exact (Finset.mem_filter.mp hmem).2
  rw [Φ_π_apply]
  constructor
  · exact Finset.single_le_sum (fun j _ ↦ (Δ_full_pos hΔ.1 j).le) hk_mem
  · have hle : ∀ j ∈ J, Δ_full Δ j ≤ Δ_full Δ (π ⟨k_max.1, by omega⟩) := fun j hj ↦ by
      have hne : π.symm j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦
        hm (by rw [← h, Equiv.apply_symm_apply]; exact hj)
      have hlt : (π.symm j).1 < n := by
        have := (π.symm j).2
        have : (π.symm j).1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega
      have hk_in : (⟨(π.symm j).1, hlt⟩ : Fin n) ∈
          Finset.univ.filter fun k : Fin n ↦ π ⟨k.1, by omega⟩ ∈ J := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
        rw [heq, Equiv.apply_symm_apply]; exact hj
      have hk_le : (⟨(π.symm j).1, hlt⟩ : Fin n) ≤ k_max := Finset.le_max' _ _ hk_in
      rcases eq_or_lt_of_le hk_le with h_eq | h_lt
      · have hval : (π.symm j).1 = k_max.1 := congrArg Fin.val h_eq
        have heq : π.symm j = ⟨k_max.1, by omega⟩ := Fin.ext hval
        rw [← heq, Equiv.apply_symm_apply]
      · have hlt' : π.symm j < ⟨k_max.1, by omega⟩ := Fin.mk_lt_mk.mpr h_lt
        have := (hΔ.2 _ _ hlt').le
        simpa using this
    have hcard : (J.card : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (Finset.card_le_univ J).trans (by simp)
    calc ∑ j ∈ J, Δ_full Δ j
        ≤ ∑ _j ∈ J, Δ_full Δ (π ⟨k_max.1, by omega⟩) := Finset.sum_le_sum hle
      _ = (J.card : ℝ) * Δ_full Δ (π ⟨k_max.1, by omega⟩) := by simp
      _ ≤ (n + 1 : ℝ) * Δ_full Δ (π ⟨k_max.1, by omega⟩) :=
          mul_le_mul_of_nonneg_right hcard (Δ_full_pos hΔ.1 _).le

lemma rpow_le_const_mul_base {x b c e : ℝ} (hx : 0 < x) (hb : 0 < b)
    (h1 : b ≤ x) (h2 : x ≤ c * b) :
    x ^ e ≤ max (1 : ℝ) (c ^ e) * b ^ e := by
  by_cases he : 0 ≤ e
  · calc x ^ e ≤ (c * b) ^ e := Real.rpow_le_rpow hx.le h2 he
      _ = c ^ e * b ^ e := Real.mul_rpow (by linarith [show 0 < c by nlinarith]) hb.le
      _ ≤ max (1 : ℝ) (c ^ e) * b ^ e :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb.le _)
  · calc x ^ e ≤ b ^ e := Real.rpow_le_rpow_of_nonpos hb h1 (le_of_not_ge he)
      _ = 1 * b ^ e := (one_mul _).symm
      _ ≤ max (1 : ℝ) (c ^ e) * b ^ e :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb.le _)

lemma sum_maxIdx_ite {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) (k₀ : Fin n) (val : ℝ) :
    (∑ k ∈ Finset.univ.filter (· ≤ k₀),
      if h : π ⟨n, Nat.lt_succ_self n⟩ ∉ J then
        if maxIdx π J hJ h = k then val else 0
      else 0) =
      if J ⊆ Finset.univ.filter (fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1) then val else 0 := by
  by_cases hm : π ⟨n, Nat.lt_succ_self n⟩ ∉ J
  · have hrew : ∀ k : Fin n,
        (if h : π ⟨n, Nat.lt_succ_self n⟩ ∉ J then
          if maxIdx π J hJ h = k then val else 0
        else 0) = if k = maxIdx π J hJ hm then val else 0 := fun k ↦ by
      simp [hm, eq_comm]
    simp_rw [hrew]
    by_cases hsub : J ⊆ Finset.univ.filter (fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1)
    · have hle : maxIdx π J hJ hm ≤ k₀ := (maxIdx_le_iff π J hJ hm k₀).mpr hsub
      rw [if_pos hsub, Finset.sum_ite_eq']
      simp [hle]
    · have hnle : ¬ maxIdx π J hJ hm ≤ k₀ := mt (maxIdx_le_iff π J hJ hm k₀).mp hsub
      rw [if_neg hsub, Finset.sum_ite_eq']
      simp [hnle]
  · have hnSub : ¬ J ⊆ Finset.univ.filter (fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1) := by
      intro hsub
      have hmem := hsub (not_not.mp hm)
      simp at hmem
      omega
    simp [hm, hnSub]

lemma measure_Δ_full_eq_zero {n : ℕ} {k₁ k₂ : Fin (n + 1)} (hne : k₁ ≠ k₂) :
    volume {Δ : Fin n → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂} = 0 := by
  cases n with
  | zero =>
    exfalso; exact hne (Fin.ext (by have := k₁.2; have := k₂.2; omega))
  | succ n' =>
    have h_diag_aux : ∀ (m₀ : Fin (n' + 1)) (c : (Fin n' → ℝ) → ℝ),
        Measurable c →
        volume {Δ : Fin (n' + 1) → ℝ | Δ m₀ = c (fun j ↦ Δ (m₀.succAbove j))} = 0 := by
      intro m₀ c hc
      let e_succ : (Fin (n' + 1) → ℝ) ≃ᵐ ℝ × (Fin n' → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) m₀
      have he_succ : MeasurePreserving e_succ.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) m₀).symm
      let A : Set (ℝ × (Fin n' → ℝ)) := {p | p.1 = c p.2}
      have hA_meas : MeasurableSet A :=
        measurableSet_eq_fun measurable_fst (hc.comp measurable_snd)
      have hpre : e_succ.symm ⁻¹' {Δ : Fin (n' + 1) → ℝ | Δ m₀ = c (fun j ↦ Δ (m₀.succAbove j))} = A := by
        ext ⟨y, v⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, A, e_succ,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [← he_succ.measure_preimage, hpre, Measure.volume_eq_prod, Measure.prod_apply_symm hA_meas]
      · refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun v ↦ ?_)
        dsimp only
        have hsec : (fun x : ℝ ↦ (x, v)) ⁻¹' A = {c v} := by ext x; simp [A]
        rw [hsec, Real.volume_singleton, Pi.zero_apply]
      · exact (measurableSet_eq_fun (measurable_pi_apply m₀)
          (hc.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _))).nullMeasurableSet
    by_cases h1 : k₁.1 < n' + 1 <;> by_cases h2 : k₂.1 < n' + 1
    · let m₁ : Fin (n' + 1) := ⟨k₁.1, h1⟩
      let m₂ : Fin (n' + 1) := ⟨k₂.1, h2⟩
      have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin (n' + 1) → ℕ) h))
      obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hm_ne.symm
      have heq : {Δ : Fin (n' + 1) → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂} =
          {Δ : Fin (n' + 1) → ℝ | Δ m₁ = (fun v : Fin n' → ℝ ↦ v j₂) (fun j ↦ Δ (m₁.succAbove j))} := by
        ext Δ; dsimp [Δ_full]; simp only [h1, h2, ↓reduceDIte]; rw [hj₂]
      rw [heq]
      exact h_diag_aux m₁ (fun v ↦ v j₂) (measurable_pi_apply j₂)
    · let m₁ : Fin (n' + 1) := ⟨k₁.1, h1⟩
      have heq : {Δ : Fin (n' + 1) → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂} =
          {Δ : Fin (n' + 1) → ℝ |
            Δ m₁ = (fun v : Fin n' → ℝ ↦ (1 - ∑ j : Fin n', v j) / 2) (fun j ↦ Δ (m₁.succAbove j))} := by
        ext Δ; dsimp only [Δ_full]; simp only [Set.mem_ofPred_eq, h1, h2, ↓reduceDIte]
        have hsum : ∑ j : Fin (n' + 1), Δ j = Δ m₁ + ∑ j : Fin n', Δ (m₁.succAbove j) := by
          rw [← Fin.sum_univ_succAbove _ m₁]
        rw [hsum]; constructor <;> intro h <;> linarith
      rw [heq]
      exact h_diag_aux m₁ (fun v : Fin n' → ℝ ↦ (1 - ∑ j : Fin n', v j) / 2) (by measurability)
    · let m₂ : Fin (n' + 1) := ⟨k₂.1, h2⟩
      have heq : {Δ : Fin (n' + 1) → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂} =
          {Δ : Fin (n' + 1) → ℝ |
            Δ m₂ = (fun v : Fin n' → ℝ ↦ (1 - ∑ j : Fin n', v j) / 2) (fun j ↦ Δ (m₂.succAbove j))} := by
        ext Δ; dsimp only [Δ_full]; simp only [Set.mem_ofPred_eq, h1, h2, ↓reduceDIte]
        have hsum : ∑ j : Fin (n' + 1), Δ j = Δ m₂ + ∑ j : Fin n', Δ (m₂.succAbove j) := by
          rw [← Fin.sum_univ_succAbove _ m₂]
        rw [hsum]; constructor <;> intro h <;> linarith
      rw [heq]
      exact h_diag_aux m₂ (fun v : Fin n' → ℝ ↦ (1 - ∑ j : Fin n', v j) / 2) (by measurability)
    · exfalso
      have : k₁.1 = n' + 1 := by have := k₁.2; omega
      have : k₂.1 = n' + 1 := by have := k₂.2; omega
      exact hne (Fin.ext (by omega))


end Sufficiency

end PosetSelbergHelper
