import HelperCartesian

open MeasureTheory Set BigOperators Filter Topology PosetSelbergCartesian PosetSelbergHelper
open scoped Classical Pointwise

namespace PosetSelbergMeromorphic

/-!
# Module 4a: Complex Transverse Residue Bridge, Tail Integrability, and Upper/Lower Wall Residues

This file establishes:
1. The complex transverse residue bridge: once `posetSelbergExt = posetSelbergEntire * posetSelbergGammaProd`,
   any real `ε → 0⁺` limit of `ε * I_P^ℂ(p₀ + ε • v₀)` pins down the exact complex transverse residue
   along every direction `v` with `wallFunctional w₀ (p₀ + v) ≠ 0`.
2. Uniform tail integrability on any measurable subset `S ⊆ orderPolytope P` where the unique
   singular BST coordinate `u j₀` (for `wallOfNode e T j₀ = w₀`) is bounded away from `0`.
3. **Theorem 3a** (`posetSelberg_residue_upper`): exact operadic residue factorization on every
   upper-set wall `U ∈ upperWalls P`.
4. **Theorem 3b** (`posetSelberg_residue_lower`): exact operadic residue factorization on every
   lower-set wall `D ∈ lowerWalls P`, deduced via order-duality `Pᵒᵈ` and `t ↦ 1 - t`.
-/

section ComplexTransverseResidue

/-- Affine decomposition of `wallFunctional w` as `L p + c` (public version for `HelperResidues`). -/
lemma wallFunctional_linear_part {P : Type*} [Fintype P] [PartialOrder P] (w : Wall P) :
    ∃ (L : ParamSpace P →L[ℂ] ℂ) (c : ℂ), wallFunctional w = fun p ↦ L p + c := by
  have ha : ∀ x : P, ∃ L : ParamSpace P →L[ℂ] ℂ, (fun p : ParamSpace P ↦ p.1 x) = L := fun x ↦
    ⟨(ContinuousLinearMap.proj (R := ℂ) x).comp
      (ContinuousLinearMap.fst ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ))), rfl⟩
  have hb : ∀ x : P, ∃ L : ParamSpace P →L[ℂ] ℂ, (fun p : ParamSpace P ↦ p.2.1 x) = L := fun x ↦
    ⟨(ContinuousLinearMap.proj (R := ℂ) x).comp
      ((ContinuousLinearMap.fst ℂ (P → ℂ) (P → P → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ)))), rfl⟩
  have hc : ∀ x y : P, ∃ L : ParamSpace P →L[ℂ] ℂ, (fun p : ParamSpace P ↦ p.2.2 x y) = L := fun x y ↦
    ⟨(ContinuousLinearMap.proj (R := ℂ) y).comp
      ((ContinuousLinearMap.proj (R := ℂ) x).comp
        ((ContinuousLinearMap.snd ℂ (P → ℂ) (P → P → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ))))), rfl⟩
  choose La hLa using ha
  choose Lb hLb using hb
  choose Lc hLc using hc
  cases w with
  | upper U _ =>
    refine ⟨(∑ u ∈ U, La u) + ∑ pq ∈ U.offDiag, Lc pq.1 pq.2, 0, ?_⟩
    ext p
    simp only [wallFunctional, upperFunctional, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply, add_zero]
    congr 1
    · exact Finset.sum_congr rfl fun u _ ↦ by rw [← hLa u]
    · exact Finset.sum_congr rfl fun pq _ ↦ by rw [← hLc pq.1 pq.2]
  | lower D _ =>
    refine ⟨(∑ d ∈ D, Lb d) + ∑ pq ∈ D.offDiag, Lc pq.1 pq.2, 0, ?_⟩
    ext p
    simp only [wallFunctional, lowerFunctional, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply, add_zero]
    congr 1
    · exact Finset.sum_congr rfl fun d _ ↦ by rw [← hLb d]
    · exact Finset.sum_congr rfl fun pq _ ↦ by rw [← hLc pq.1 pq.2]
  | cvx K _ =>
    refine ⟨∑ pq ∈ K.offDiag, Lc pq.1 pq.2, (K.card : ℂ) - 1, ?_⟩
    ext p
    simp only [wallFunctional, cvxFunctional, ContinuousLinearMap.sum_apply]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun pq _ ↦ by rw [← hLc pq.1 pq.2]

/-- Evaluating `wallFunctional w` along an affine line `p₀ + z • v`. -/
lemma wallFunctional_add_smul {P : Type*} [Fintype P] [PartialOrder P]
    (w : Wall P) (p₀ v : ParamSpace P) (z : ℂ) :
    wallFunctional w (p₀ + z • v) =
      wallFunctional w p₀ + z * (wallFunctional w (p₀ + v) - wallFunctional w p₀) := by
  obtain ⟨L, c, hL⟩ := wallFunctional_linear_part w
  rw [hL]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- The algebraic residue value `Ĩ_P(p₀) * ∏_{w ≠ w₀} Γ(L_w(p₀))` at a wall point `p₀`. -/
noncomputable def wallResidueValue {P : Type*} [Fintype P] [PartialOrder P]
    (w₀ : Wall P) (p₀ : ParamSpace P) : ℂ :=
  posetSelbergEntire P p₀ * ∏ w ∈ Finset.univ.erase w₀, Complex.Gamma (wallFunctional w p₀)

/-- Along any transverse complex direction `v` at a wall interior point `p₀`,
`L_{w₀}(p₀ + z v) * I_P^{ext}(p₀ + z v) → wallResidueValue w₀ p₀` as `z → 0, z ≠ 0`. -/
theorem tendsto_wall_mul_posetSelbergExt {P : Type*} [Fintype P] [PartialOrder P]
    (w₀ : Wall P) (p₀ v : ParamSpace P)
    (h0 : wallFunctional w₀ p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ w₀ → 0 < (wallFunctional w p₀).re)
    (htrans : wallFunctional w₀ (p₀ + v) ≠ 0) :
    Tendsto (fun z : ℂ ↦ wallFunctional w₀ (p₀ + z • v) * posetSelbergExt P (p₀ + z • v))
      (𝓝[≠] (0 : ℂ)) (𝓝 (wallResidueValue w₀ p₀)) := by
  have hline : ∀ z : ℂ, wallFunctional w₀ (p₀ + z • v) = z * wallFunctional w₀ (p₀ + v) := by
    intro z; rw [wallFunctional_add_smul, h0, zero_add, sub_zero]
  have hcont_line : Continuous (fun z : ℂ ↦ p₀ + z • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0_line : p₀ + (0 : ℂ) • v = p₀ := by simp
  -- Factor `posetSelbergExt` as `posetSelbergEntire * Γ(L_{w₀}) * ∏_{w ≠ w₀} Γ(L_w)`
  have hEq : (fun z : ℂ ↦ wallFunctional w₀ (p₀ + z • v) * posetSelbergExt P (p₀ + z • v)) =
      fun z : ℂ ↦
        (wallFunctional w₀ (p₀ + z • v) * Complex.Gamma (wallFunctional w₀ (p₀ + z • v))) *
        (posetSelbergEntire P (p₀ + z • v) *
          ∏ w ∈ Finset.univ.erase w₀, Complex.Gamma (wallFunctional w (p₀ + z • v))) := by
    ext z
    unfold posetSelbergExt
    rw [posetSelbergGammaProd_eq_prod_wall, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
    ring
  rw [hEq]
  have hlim1 : Tendsto (fun z : ℂ ↦ wallFunctional w₀ (p₀ + z • v) *
      Complex.Gamma (wallFunctional w₀ (p₀ + z • v))) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hmap : Tendsto (fun z : ℂ ↦ wallFunctional w₀ (p₀ + z • v)) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ ?_⟩
      · have hc : Continuous (fun z : ℂ ↦ wallFunctional w₀ (p₀ + z • v)) :=
          (continuous_wallFunctional w₀).comp hcont_line
        simpa [h0_line, h0] using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      · rw [hline z]; exact mul_ne_zero hz htrans
    exact Complex.tendsto_self_mul_Gamma_nhds_zero.comp hmap
  have hlim2 : Tendsto (fun z : ℂ ↦ posetSelbergEntire P (p₀ + z • v)) (𝓝[≠] (0 : ℂ))
      (𝓝 (posetSelbergEntire P p₀)) := by
    have hc : Continuous (fun z : ℂ ↦ posetSelbergEntire P (p₀ + z • v)) :=
      (differentiable_posetSelbergEntire P).continuous.comp hcont_line
    simpa [h0_line] using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hlim3 : Tendsto (fun z : ℂ ↦ ∏ w ∈ Finset.univ.erase w₀, Complex.Gamma (wallFunctional w (p₀ + z • v)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (∏ w ∈ Finset.univ.erase w₀, Complex.Gamma (wallFunctional w p₀))) := by
    have hpt : ∀ w ∈ Finset.univ.erase w₀,
        Tendsto (fun z : ℂ ↦ Complex.Gamma (wallFunctional w (p₀ + z • v)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (Complex.Gamma (wallFunctional w p₀))) := fun w hw ↦ by
      have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hre : 0 < (wallFunctional w p₀).re := hpos w hne
      have hG : ContinuousAt Complex.Gamma (wallFunctional w p₀) :=
        (Complex.differentiableAt_Gamma _ fun m hm ↦ by
          have := congrArg Complex.re hm; simp at this; linarith).continuousAt
      have harg : Tendsto (fun z : ℂ ↦ wallFunctional w (p₀ + z • v)) (𝓝[≠] (0 : ℂ))
          (𝓝 (wallFunctional w p₀)) := by
        have hc : Continuous (fun z : ℂ ↦ wallFunctional w (p₀ + z • v)) :=
          (continuous_wallFunctional w).comp hcont_line
        simpa [h0_line] using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      exact hG.tendsto.comp harg
    revert hpt
    refine Finset.induction_on (Finset.univ.erase w₀) ?_ ?_
    · intro _; simpa using tendsto_const_nhds
    · intro a s ha ih hpt
      simp only [Finset.prod_insert ha]
      exact (hpt a (Finset.mem_insert_self a s)).mul
        (ih fun w hw ↦ hpt w (Finset.mem_insert_of_mem hw))
  simpa [wallResidueValue, one_mul] using hlim1.mul (hlim2.mul hlim3)

/-- To identify `wallResidueValue w₀ p₀` with `R`, it suffices to prove the real `ε → 0⁺` limit
`ε * I_P^ℂ(p₀ + ε • v₀) → R` for one real-positive transverse direction `v₀`. -/
theorem wallResidueValue_eq_of_real_limit {P : Type*} [Fintype P] [PartialOrder P]
    (w₀ : Wall P) (p₀ v₀ : ParamSpace P) (R : ℂ)
    (h0 : wallFunctional w₀ p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ w₀ → 0 < (wallFunctional w p₀).re)
    (hv₀ : wallFunctional w₀ (p₀ + v₀) = 1)
    (hreal : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * posetSelbergIntegralℂ P (p₀ + (ε : ℂ) • v₀))
      (𝓝[>] (0 : ℝ)) (𝓝 R)) :
    wallResidueValue w₀ p₀ = R := by
  have htrans : wallFunctional w₀ (p₀ + v₀) ≠ 0 := by rw [hv₀]; exact one_ne_zero
  have hC := tendsto_wall_mul_posetSelbergExt w₀ p₀ v₀ h0 hpos htrans
  have hofR : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ Complex.ofReal_ne_zero.mpr hε.ne'⟩
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_ext : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * posetSelbergExt P (p₀ + (ε : ℂ) • v₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (wallResidueValue w₀ p₀)) := by
    have hcomp := hC.comp hofR
    refine hcomp.congr fun ε ↦ ?_
    dsimp only [Function.comp_def]
    rw [wallFunctional_add_smul, h0, hv₀, zero_add, sub_zero, mul_one]
  -- For sufficiently small `ε > 0`, `p₀ + ε • v₀ ∈ posetSelbergTube P`, so `posetSelbergExt = posetSelbergIntegralℂ`.
  have htube : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), p₀ + (ε : ℂ) • v₀ ∈ posetSelbergTube P := by
    have hcont : Continuous (fun ε : ℝ ↦ p₀ + (ε : ℂ) • v₀) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have h_other : ∀ w : Wall P, w ≠ w₀ →
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < (wallFunctional w (p₀ + (ε : ℂ) • v₀)).re := fun w hne ↦ by
      have hc : Continuous (fun ε : ℝ ↦ (wallFunctional w (p₀ + (ε : ℂ) • v₀)).re) :=
        Complex.continuous_re.comp ((continuous_wallFunctional w).comp hcont)
      have h0' : 0 < (wallFunctional w (p₀ + ((0 : ℝ) : ℂ) • v₀)).re := by simpa using hpos w hne
      exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds h0')
    have hall_other : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ w ∈ Finset.univ.erase w₀, 0 < (wallFunctional w (p₀ + (ε : ℂ) • v₀)).re :=
      Filter.eventually_all_finset _ |>.mpr fun w hw ↦ h_other w (Finset.mem_erase.mp hw).1
    filter_upwards [self_mem_nhdsWithin, hall_other] with ε (hε : 0 < ε) hrest
    rw [mem_posetSelbergTube_iff_wall]
    intro w
    by_cases hw : w = w₀
    · subst hw
      rw [wallFunctional_add_smul, h0, hv₀, zero_add, sub_zero, mul_one, Complex.ofReal_re]
      exact hε
    · exact hrest w (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)
  have hlim_int : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * posetSelbergIntegralℂ P (p₀ + (ε : ℂ) • v₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (wallResidueValue w₀ p₀)) := by
    refine hlim_ext.congr' ?_
    filter_upwards [htube] with ε hε
    rw [posetSelbergExt_eq_integral P hε]
  exact tendsto_nhds_unique hlim_int hreal

end ComplexTransverseResidue

section TailIntegrability

/-- Product of `IntegrableOn` 1D functions on `(0, 1)` is `IntegrableOn` `(0, 1)^n`. -/
lemma integrableOn_pi_Ioo_prod {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf : ∀ i : Fin n, IntegrableOn (f i) (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun u : Fin n → ℝ ↦ ∏ i : Fin n, f i (u i))
      (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
  have hpi : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) =
      Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) := by
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) = _
    exact Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun _ : Fin n ↦ Ioo (0 : ℝ) 1)
  rw [IntegrableOn, hpi]
  exact Integrable.fintype_prod hf

/-- For `α > 0`, `fun x ↦ x ^ (α - 1)` is integrable on `(0, 1)`. -/
lemma integrableOn_rpow_sub_one_Ioo {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioo (0 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

/-- **Tail Integrability via Cartesian Trees**: if `p₀` sits on the interior of a single wall `w₀`
and on a measurable subset `S ⊆ orderPolytope P` every BST chart `(e, T)` containing `w₀` at node
`i` satisfies `c ≤ u i` (for some `c > 0`), then `K_P^ℝ(Re p₀)` is integrable on `S`. -/
theorem integrableOn_tail_of_single_wall_zero {P : Type*} [Fintype P] [PartialOrder P]
    (w₀ : Wall P) (p₀ : ParamSpace P)
    (h0 : wallFunctional w₀ p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ w₀ → 0 < (wallFunctional w p₀).re)
    (S : Set (P → ℝ)) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ MultipleZeta.orderPolytope P)
    (c : ℝ) (hc : 0 < c)
    (hsep : ∀ (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1))
      (u : Fin (Fintype.card P) → ℝ),
      (∀ i, u i ∈ Ioo (0 : ℝ) 1) →
      (fun x : P ↦ toU (Fintype.card P) (treeChart (Fintype.card P) T u) (e.1.symm x)) ∈ S →
      ∀ i : Fin (Fintype.card P), wallOfNode e T i = w₀ → c ≤ u i) :
    IntegrableOn (posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re)
      (fun x ↦ (p₀.2.1 x).re) (fun x y ↦ (p₀.2.2 x y).re)) S := by
  let n := Fintype.card P
  let Kℝ : (P → ℝ) → ℝ := posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re)
    (fun x ↦ (p₀.2.1 x).re) (fun x y ↦ (p₀.2.2 x y).re)
  -- `Kℝ` is a.e. equal to `‖posetSelbergKernelℂ P p₀‖` on `S ⊆ orderPolytope P`.
  have hK_ae : Kℝ =ᵐ[volume.restrict S] fun t ↦ ‖posetSelbergKernelℂ P p₀ t‖ := by
    have hle : volume.restrict S ≤ volume.restrict (MultipleZeta.orderPolytope P) :=
      Measure.restrict_mono hS_sub le_rfl
    filter_upwards [ae_mono hle (ae_mem_orderPolytopeInj P)] with t ht
    exact (norm_posetSelbergKernelℂ_of_mem_inj p₀ ht).symm
  rw [IntegrableOn, integrable_congr hK_ae]
  -- Decompose `S` into linear-extension chambers `S ∩ chamberP e`.
  let chamberP : GoodPerm P → Set (P → ℝ) := fun e ↦
    {t : P → ℝ | (∀ x, t x ∈ Ioo (0 : ℝ) 1) ∧ ∀ i j : Fin n, i < j → t (e.1 i) < t (e.1 j)}
  have hch_sub : ∀ e : GoodPerm P, chamberP e ⊆ MultipleZeta.orderPolytope P := fun e t ⟨hIoo, hlt⟩ ↦
    ⟨hIoo, fun x y hxy ↦ by
      have := hlt (e.1.symm x) (e.1.symm y) (e.2 _ _ (by simpa using hxy))
      simpa using this⟩
  have hS_ae : S =ᵐ[volume] ⋃ e : GoodPerm P, (S ∩ chamberP e) := by
    let DiagP : Set (P → ℝ) :=
      ⋃ x : P, ⋃ y : P, ⋃ (_ : x ≠ y), {t : P → ℝ | t x = t y}
    have hDiagP : volume DiagP = 0 :=
      measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hxy ↦
        MultipleZeta.measure_diag_eq_zero hxy
    have hsub1 : (⋃ e : GoodPerm P, (S ∩ chamberP e)) ⊆ S :=
      Set.iUnion_subset fun _ ↦ Set.inter_subset_left
    have hsub2 : S \ (⋃ e : GoodPerm P, (S ∩ chamberP e)) ⊆ DiagP := by
      intro t ⟨htS, hnot⟩
      by_contra hnotD
      have ht : t ∈ MultipleZeta.orderPolytope P := hS_sub htS
      have hinj : ∀ x y : P, x ≠ y → t x ≠ t y := fun x y hxy heq ↦
        hnotD (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hxy, heq⟩⟩⟩)
      let e₀ := Fintype.equivFin P
      let π := Tuple.sort (t ∘ e₀.symm)
      let e' : Fin n ≃ P := π.trans e₀.symm
      have he' : ∀ i j : Fin n, e' j < e' i → i < j := fun i j hij ↦ by
        have ht_lt : t (e' i) < t (e' j) := ht.2 (e' i) (e' j) hij
        have ht_mono : Monotone (t ∘ e₀.symm ∘ π) := Tuple.monotone_sort (t ∘ e₀.symm)
        by_contra hji; push Not at hji
        exact absurd (ht_mono hji) (not_le.mpr ht_lt)
      refine hnot (Set.mem_iUnion.mpr ⟨⟨e', he'⟩, htS, ht.1, fun i j hij ↦ ?_⟩)
      have ht_mono : Monotone (t ∘ e₀.symm ∘ π) := Tuple.monotone_sort (t ∘ e₀.symm)
      exact lt_of_le_of_ne (ht_mono hij.le) (hinj (e' i) (e' j) (e'.injective.ne hij.ne))
    exact ae_eq_set.mpr ⟨measure_mono_null hsub2 hDiagP, by rw [Set.diff_eq_empty.mpr hsub1]; simp⟩
  rw [Measure.restrict_congr_set hS_ae]
  change IntegrableOn (fun t ↦ ‖posetSelbergKernelℂ P p₀ t‖) (⋃ e : GoodPerm P, (S ∩ chamberP e))
  rw [show (⋃ e : GoodPerm P, (S ∩ chamberP e)) =
      ⋃ e ∈ (Finset.univ : Finset (GoodPerm P)), (S ∩ chamberP e) by simp]
  refine integrableOn_finset_iUnion.mpr fun e _ ↦ ?_
  -- Pull back `S ∩ chamberP e` along `Ψ : (Fin n → ℝ) ≃ᵐ (P → ℝ)`.
  let Ψ : (Fin n → ℝ) ≃ᵐ (P → ℝ) := (toU n).trans (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.1)
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e.1).comp (toU_measurePreserving n)
  have hΨ_apply : ∀ (Δ : Fin n → ℝ) (x : P), Ψ Δ x = toU n Δ (e.1.symm x) := fun Δ x ↦ by
    have h := Equiv.piCongrLeft_apply (fun _ ↦ ℝ) e.1 (toU n Δ) x
    simpa [Ψ, MeasurableEquiv.coe_piCongrLeft] using h
  have hΨ_pre : Ψ ⁻¹' chamberP e = gapSimplex n := by
    ext Δ
    simp only [Set.mem_preimage, chamberP, Set.mem_setOf_eq, hΨ_apply]
    rw [← toU_mem_simplex_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ by simpa using h1 (e.1 i), fun {i j} hij ↦ by simpa using h2 i j hij⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun x ↦ h1 (e.1.symm x), fun i j hij ↦ by simpa using h2 hij⟩
  -- Pull back `IntegrableOn` along the measure-preserving `Ψ` to `(Ψ ⁻¹' S) ∩ gapSimplex n`.
  rw [← hΨ_mp.integrableOn_comp_preimage Ψ.measurableEmbedding, Set.preimage_inter, hΨ_pre]
  have hpre_ae : (Ψ ⁻¹' S) ∩ gapSimplex n =ᵐ[volume]
      ⋃ T : IntervalBST 0 (n + 1), ((Ψ ⁻¹' S) ∩ gapSimplexRegion n T) := by
    have h1 : (gapSimplex n : Set (Fin n → ℝ)) =ᵐ[volume]
        ⋃ T : IntervalBST 0 (n + 1), gapSimplexRegion n T := gapSimplex_ae_eq_iUnion_regions n
    filter_upwards [h1] with Δ hΔ
    simp only [Set.mem_inter_iff, Set.mem_iUnion] at hΔ ⊢
    constructor
    · rintro ⟨hS, hg⟩; obtain ⟨T, hT⟩ := hΔ.mp hg; exact ⟨T, hS, hT⟩
    · rintro ⟨T, hS, hT⟩; exact ⟨hS, hΔ.mpr ⟨T, hT⟩⟩
  rw [IntegrableOn, Measure.restrict_congr_set hpre_ae]
  change IntegrableOn (fun Δ ↦ ‖posetSelbergKernelℂ P p₀ (Ψ Δ)‖)
    (⋃ T : IntervalBST 0 (n + 1), ((Ψ ⁻¹' S) ∩ gapSimplexRegion n T))
  rw [show (⋃ T : IntervalBST 0 (n + 1), ((Ψ ⁻¹' S) ∩ gapSimplexRegion n T)) =
      ⋃ T ∈ (Finset.univ : Finset (IntervalBST 0 (n + 1))), ((Ψ ⁻¹' S) ∩ gapSimplexRegion n T) by simp]
  refine integrableOn_finset_iUnion.mpr fun T _ ↦ ?_
  -- Express `IntegrableOn g (A ∩ R)` via `indicator A g` on `volume.restrict R`, then pull back along `treeChart n T`.
  have hS_pre_meas : MeasurableSet (Ψ ⁻¹' S) := Ψ.measurable hS_meas
  let g : (Fin n → ℝ) → ℝ := (Ψ ⁻¹' S).indicator (fun Δ ↦ ‖posetSelbergKernelℂ P p₀ (Ψ Δ)‖)
  have hg_iff : IntegrableOn (fun Δ ↦ ‖posetSelbergKernelℂ P p₀ (Ψ Δ)‖)
      ((Ψ ⁻¹' S) ∩ gapSimplexRegion n T) ↔
      Integrable g (volume.restrict (gapSimplexRegion n T)) := by
    rw [IntegrableOn, ← Measure.restrict_restrict hS_pre_meas, integrable_indicator_iff hS_pre_meas]
    rfl
  rw [hg_iff, ← map_treeChart_eq_restrict_gapSimplexRegion n T]
  let box : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  -- `g` is AEStronglyMeasurable on `gapSimplexRegion n T`
  have hg_aem : AEStronglyMeasurable g
      (Measure.map (treeChart n T)
        ((volume.restrict box).withDensity fun u ↦ ENNReal.ofReal (treeChartJacReal n T u))) := by
    rw [map_treeChart_eq_restrict_gapSimplexRegion n T]
    have hK_aem : AEStronglyMeasurable (fun Δ ↦ ‖posetSelbergKernelℂ P p₀ (Ψ Δ)‖)
        (volume.restrict (gapSimplexRegion n T)) := by
      have hsub : gapSimplexRegion n T ⊆ gapSimplex n := fun _ h ↦ h.1
      have hch_aem : AEStronglyMeasurable (fun t ↦ ‖posetSelbergKernelℂ P p₀ t‖)
          (volume.restrict (chamberP e)) :=
        (aestronglyMeasurable_posetSelbergKernelℂ p₀).norm.mono_measure
          (Measure.restrict_mono (hch_sub e) le_rfl)
      have hcomp := (hΨ_mp.restrict_preimage_emb Ψ.measurableEmbedding (s := chamberP e)).aestronglyMeasurable_comp_iff
        Ψ.measurableEmbedding |>.mpr hch_aem
      rw [hΨ_pre] at hcomp
      exact hcomp.mono_measure (Measure.restrict_mono hsub le_rfl)
    exact hK_aem.indicator hS_pre_meas
  rw [integrable_map_measure hg_aem (measurable_treeChart n T).aemeasurable]
  rw [integrable_withDensity_iff_integrable_smul₀'
    (show Measurable (fun u ↦ ENNReal.ofReal (treeChartJacReal n T u)) from
      ENNReal.measurable_ofReal.comp (measurable_treeChartJacReal n T)).aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  -- Obtain uniform bound `M` for `‖chamberPhi e T p₀ u‖` on the compact set `[0, 1]^n`.
  have hPhi_cont : ContinuousOn (fun u ↦ ‖chamberPhi e T p₀ u‖)
      (Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun u ↦ chamberPhi e T p₀ u)
        (Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
      have hsub : (Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) ⊆
          Set.univ.pi fun _ : Fin n ↦ Ioo (-bstDelta n) (1 + bstDelta n) := fun u hu i _ ↦
        ⟨by linarith [(hu i trivial).1, bstDelta_pos n],
         by linarith [(hu i trivial).2, bstDelta_pos n]⟩
      -- `chamberPhi e T p₀` is a composition of `cexp` with finite sums of continuous `log (intervalRem ...)`
      refine ContinuousOn.mono ?_ hsub
      let U : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Ioo (-bstDelta n) (1 + bstDelta n)
      have hlog : ∀ (a b : ℕ), a < b → b ≤ n + 1 →
          ContinuousOn (fun u ↦ (Real.log (intervalRem T a b u) : ℂ)) U := fun a b hab hbn ↦
        Complex.continuous_ofReal.continuousOn.comp
          (contDiffOn_log_intervalRem T (a := a) (b := b) hab hbn).continuousOn
          (fun _ _ ↦ Set.mem_univ _)
      have hconst_mul : ∀ (c : ℂ) (g : (Fin n → ℝ) → ℂ),
          ContinuousOn g U → ContinuousOn (fun u ↦ c * g u) U := fun c g hg ↦
        continuousOn_const.mul hg
      have hsum_fin : ∀ (f : Fin n → (Fin n → ℝ) → ℂ),
          (∀ i : Fin n, ContinuousOn (f i) U) → ContinuousOn (fun u ↦ ∑ i : Fin n, f i u) U := by
        intro f hf
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simpa using continuousOn_const
        | cons a s has ih =>
          simp only [Finset.sum_cons]
          exact (hf a).add ih
      have hsum_pair : ∀ (s : Finset (P × P)) (f : P × P → (Fin n → ℝ) → ℂ),
          (∀ pq ∈ s, ContinuousOn (f pq) U) → ContinuousOn (fun u ↦ ∑ pq ∈ s, f pq u) U := by
        intro s f hf
        induction s using Finset.cons_induction with
        | empty => simpa using continuousOn_const
        | cons a s has ih =>
          simp only [Finset.sum_cons]
          exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))
      unfold chamberPhi
      refine ContinuousOn.cexp (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_)
      · exact hsum_fin _ fun i ↦ hconst_mul _ _ (hlog 0 (i.1 + 1) (Nat.zero_lt_succ i.1) (by omega))
      · exact hsum_fin _ fun i ↦ hconst_mul _ _ (hlog (i.1 + 1) (n + 1) (by omega) le_rfl)
      · refine hsum_pair _ _ fun pq hpq ↦ ?_
        have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
        have hlt : min (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 <
            max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 := by
          have : (e.1.symm pq.1).1 ≠ (e.1.symm pq.2).1 := fun h ↦ hne (e.1.symm.injective (Fin.ext h))
          simp only [min_def, max_def]; split_ifs <;> omega
        have hle : max (e.1.symm pq.1).1 (e.1.symm pq.2).1 + 1 ≤ n + 1 := by
          have := (e.1.symm pq.1).2; have := (e.1.symm pq.2).2
          simp only [max_def]; split_ifs <;> omega
        exact hconst_mul _ _ (hlog _ _ hlt hle)
      · exact hconst_mul _ _ (hlog 0 (n + 1) (Nat.zero_lt_succ n) le_rfl)
    exact hcont.norm
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc).exists_bound_of_continuousOn hPhi_cont
  -- Dominating product function on `box = (0, 1)^n`
  let dom1 : Fin n → ℝ → ℝ := fun i x ↦
    if wallOfNode e T i = w₀ then c⁻¹ else x ^ ((wallFunctional (wallOfNode e T i) p₀).re - 1)
  have hdom_int : IntegrableOn (fun u : Fin n → ℝ ↦ M * ∏ i : Fin n, dom1 i (u i)) box := by
    refine (integrableOn_pi_Ioo_prod dom1 fun i ↦ ?_).const_mul M
    dsimp only [dom1]
    split_ifs with hwi
    · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    · exact integrableOn_rpow_sub_one_Ioo (hpos _ hwi)
  refine Integrable.mono' hdom_int ?_ ?_
  · have h_ac : volume.restrict box ≪
        (volume.restrict box).withDensity fun u ↦ ENNReal.ofReal (treeChartJacReal n T u) := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
      rw [withDensity_apply _ hA, lintegral_eq_zero_iff
        (show Measurable (fun u ↦ ENNReal.ofReal (treeChartJacReal n T u)) from
          ENNReal.measurable_ofReal.comp (measurable_treeChartJacReal n T))] at h0
      have hpos_ae : ∀ᵐ u ∂(volume.restrict box).restrict A,
          0 < ENNReal.ofReal (treeChartJacReal n T u) := by
        filter_upwards [ae_mono Measure.restrict_le_self (ae_restrict_mem hbox_meas)] with u hu
        exact ENNReal.ofReal_pos.mpr (treeChartJacReal_pos T hu)
      have hfalse : ∀ᵐ u ∂(volume.restrict box).restrict A, False := by
        filter_upwards [h0, hpos_ae] with u hu0 hupos
        exact hupos.ne' hu0
      rw [ae_iff, not_false_eq_true] at hfalse
      simpa [Measure.restrict_apply hA] using hfalse
    exact ((ENNReal.measurable_ofReal.comp (measurable_treeChartJacReal n T)).ennreal_toReal.aestronglyMeasurable).smul
      ((hg_aem.comp_measurable (measurable_treeChart n T)).mono_ac h_ac)
  · filter_upwards [ae_restrict_mem hbox_meas] with u hu
    have hu_Ioo : ∀ i : Fin n, u i ∈ Ioo (0 : ℝ) 1 := fun i ↦ hu i trivial
    have hjac_pos : 0 < treeChartJacReal n T u := treeChartJacReal_pos T hu
    rw [Real.norm_eq_abs, smul_eq_mul, ENNReal.toReal_ofReal hjac_pos.le]
    dsimp only [g, Function.comp_def]
    by_cases hmem : treeChart n T u ∈ Ψ ⁻¹' S
    · rw [Set.indicator_of_mem hmem, abs_of_nonneg (mul_nonneg hjac_pos.le (norm_nonneg _)), mul_comm]
      have hmono := monomialized_kernel_eq e T p₀ hu
      have hΨeq : Ψ (treeChart n T u) = fun x ↦ toU n (treeChart n T u) (e.1.symm x) := by
        ext x; exact hΨ_apply _ x
      rw [hΨeq]
      have hnorm : ‖posetSelbergKernelℂ P p₀ (fun x ↦ toU n (treeChart n T u) (e.1.symm x))‖ *
          treeChartJacReal n T u =
          (∏ i : Fin n, (u i) ^ ((wallFunctional (wallOfNode e T i) p₀).re - 1)) *
            ‖chamberPhi e T p₀ u‖ := by
        have h1 := congrArg norm hmono
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hjac_pos.le] at h1
        rw [h1, norm_mul, norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hu_Ioo i).1]
        simp
      rw [hnorm, mul_comm]
      have hM_u : ‖chamberPhi e T p₀ u‖ ≤ M := by
        have hu_Icc : u ∈ Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1 :=
          fun i _ ↦ Ioo_subset_Icc_self (hu_Ioo i)
        simpa using hM u hu_Icc
      have hprod_le : ∏ i : Fin n, (u i) ^ ((wallFunctional (wallOfNode e T i) p₀).re - 1) ≤
          ∏ i : Fin n, dom1 i (u i) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (hu_Ioo i).1.le _) fun i _ ↦ ?_
        dsimp only [dom1]
        split_ifs with hwi
        · have hc_le : c ≤ u i := hsep e T u hu_Ioo (by rwa [← hΨeq]) i hwi
          rw [hwi, h0, Complex.zero_re, zero_sub, Real.rpow_neg_one]
          exact inv_anti₀ hc hc_le
        · exact le_rfl
      exact mul_le_mul hM_u hprod_le
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu_Ioo i).1.le _)
        ((norm_nonneg _).trans hM_u)
    · rw [Set.indicator_of_notMem hmem, mul_zero, abs_zero]
      have hM_nn : 0 ≤ M := by
        have h0_mem : (fun _ : Fin n ↦ (0 : ℝ)) ∈ Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1 :=
          fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
        exact (norm_nonneg _).trans (by simpa using hM _ h0_mem)
      refine mul_nonneg hM_nn (Finset.prod_nonneg fun i _ ↦ ?_)
      dsimp only [dom1]
      split_ifs
      · exact inv_nonneg.mpr hc.le
      · exact Real.rpow_nonneg (hu_Ioo i).1.le _

/-- If `K_P^ℝ(Re p₀)` is integrable on `S ⊆ orderPolytope P` and `v₀` has non-negative real parts,
then `ε * ∫ t in S, K_P^ℂ(p₀ + ε • v₀; t) → 0` as `ε → 0⁺`. -/
theorem tendsto_eps_mul_integral_tail_zero {P : Type*} [Fintype P] [PartialOrder P]
    (p₀ v₀ : ParamSpace P)
    (hv_nn : (∀ x, 0 ≤ (v₀.1 x).re) ∧ (∀ x, 0 ≤ (v₀.2.1 x).re) ∧ (∀ x y, 0 ≤ (v₀.2.2 x y).re))
    (S : Set (P → ℝ)) (hS_sub : S ⊆ MultipleZeta.orderPolytope P)
    (hInt : IntegrableOn (posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re)
      (fun x ↦ (p₀.2.1 x).re) (fun x y ↦ (p₀.2.2 x y).re)) S) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) * ∫ t in S, posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v₀) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Kℝ : (P → ℝ) → ℝ := posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re)
    (fun x ↦ (p₀.2.1 x).re) (fun x y ↦ (p₀.2.2 x y).re)
  let C : ℝ := ∫ t in S, Kℝ t
  have hbound : ∀ ε : ℝ, 0 < ε →
      ‖(ε : ℂ) * ∫ t in S, posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v₀) t‖ ≤ ε * C := by
    intro ε hε
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle_ae : (fun t ↦ ‖posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v₀) t‖) ≤ᵐ[volume.restrict S] Kℝ := by
      have hle_m : volume.restrict S ≤ volume.restrict (MultipleZeta.orderPolytope P) :=
        Measure.restrict_mono hS_sub le_rfl
      filter_upwards [ae_mono hle_m (ae_mem_orderPolytopeInj P)] with t ht
      rw [norm_posetSelbergKernelℂ_of_mem_inj (p₀ + (ε : ℂ) • v₀) ht]
      unfold Kℝ posetSelbergKernelℝ
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.prod_nonneg fun x _ ↦ ?_)
      · refine Finset.prod_le_prod₀ (fun x _ ↦ ?_) (fun x _ ↦ ?_)
        · have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
          exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
        · have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
          refine mul_le_mul
            (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by
              simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
                Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              nlinarith [hv_nn.1 x]))
            (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx.2) (by linarith [hx.1]) (by
              simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Prod.smul_snd, Prod.smul_fst,
                Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]
              nlinarith [hv_nn.2.1 x]))
            (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
            (Real.rpow_nonneg hx.1.le _)
      · refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun pq hpq ↦ ?_)
        have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
        have hpos : 0 < |t pq.1 - t pq.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (ht.2 h))
        have hlt1 : |t pq.1 - t pq.2| ≤ 1 := by
          have h1 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 pq.1
          have h2 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 pq.2
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hlt1 (by
          simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          nlinarith [hv_nn.2.2 pq.1 pq.2])
      · have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
        exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
    have hnorm_int : Integrable (fun t ↦ ‖posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v₀) t‖)
        (volume.restrict S) :=
      hInt.mono' ((aestronglyMeasurable_posetSelbergKernelℂ _).norm.mono_measure
        (Measure.restrict_mono hS_sub le_rfl))
        (by filter_upwards [hle_ae] with t ht; simpa [Real.norm_of_nonneg (norm_nonneg _)] using ht)
    exact integral_mono_ae hnorm_int hInt hle_ae
  refine squeeze_zero_norm' ?_ (by
    simpa using ((continuous_id.mul (continuous_const (y := C))).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound ε hε

end TailIntegrability

section ResidueHelpers

open scoped Pointwise

/-- Transitivity of `IntervalBST.isAnc` for valid indices in `[l, r)`. -/
lemma isAnc_trans {l r : ℕ} (T : IntervalBST l r) {a b c : ℕ}
    (hla : l ≤ a) (har : a < r) (hab : T.isAnc a b) (hbc : T.isAnc b c) :
    T.isAnc a c := by
  induction T with
  | empty _ => omega
  | @node l r rt _ _ left right ihl ihr =>
    unfold IntervalBST.isAnc at hab hbc ⊢
    by_cases ha : a < rt
    · simp only [IntervalBST.subInterval, ha, ↓reduceIte] at hab ⊢
      have hba := left.subInterval_bounds hla ha
      have hblt : b < rt := lt_of_lt_of_le hab.2 hba.2.2.2
      simp only [IntervalBST.subInterval, hblt, ↓reduceIte] at hbc
      exact ihl hla ha hab hbc
    · by_cases ha2 : a = rt
      · simp only [IntervalBST.subInterval, ha, ha2, lt_irrefl, ↓reduceIte] at hab ⊢
        by_cases hb1 : b < rt
        · simp only [IntervalBST.subInterval, hb1, ↓reduceIte] at hbc
          have := left.subInterval_bounds hab.1 hb1
          exact ⟨le_trans this.1 hbc.1, lt_of_lt_of_le hbc.2 (le_trans this.2.2.2 (by omega))⟩
        · by_cases hb2 : b = rt
          · simp only [IntervalBST.subInterval, hb1, hb2, lt_irrefl, ↓reduceIte] at hbc
            exact hbc
          · simp only [IntervalBST.subInterval, hb1, hb2, ↓reduceIte] at hbc
            have := right.subInterval_bounds (by omega) hab.2
            exact ⟨le_trans (by omega) (le_trans this.1 hbc.1), lt_of_lt_of_le hbc.2 this.2.2.2⟩
      · simp only [IntervalBST.subInterval, ha, ha2, ↓reduceIte] at hab ⊢
        have hba := right.subInterval_bounds (by omega) har
        have hbnlt : ¬ b < rt := by omega
        have hbne : b ≠ rt := by omega
        simp only [IntervalBST.subInterval, hbnlt, hbne, ↓reduceIte] at hbc
        exact ihr (by omega) har hab hbc

/-- If `(T.subInterval j₀).2 < r`, then `r₀ := (T.subInterval j₀).2` is an ancestor of `j₀` in `T`. -/
lemma isAnc_subInterval_right {l r : ℕ} (T : IntervalBST l r) {j₀ : ℕ}
    (hlj : l ≤ j₀) (hjr : j₀ < r) (hr : (T.subInterval j₀).2 < r) :
    T.isAnc (T.subInterval j₀).2 j₀ := by
  induction T with
  | empty _ => omega
  | @node l r rt hl hr' left right ihl ihr =>
    by_cases h1 : j₀ < rt
    · simp only [IntervalBST.subInterval, h1, ↓reduceIte] at hr ⊢
      have hb := left.subInterval_bounds hlj h1
      by_cases heq : (left.subInterval j₀).2 = rt
      · rw [heq]
        simp only [IntervalBST.isAnc, IntervalBST.subInterval, lt_irrefl, ↓reduceIte]
        exact ⟨hlj, hjr⟩
      · have hlt : (left.subInterval j₀).2 < rt := lt_of_le_of_ne hb.2.2.2 heq
        have hrec := ihl hlj h1 hlt
        simp only [IntervalBST.isAnc, IntervalBST.subInterval, hlt, ↓reduceIte]
        exact hrec
    · by_cases h2 : j₀ = rt
      · simp only [IntervalBST.subInterval, h2, lt_irrefl, ↓reduceIte] at hr
      · have hgt : rt + 1 ≤ j₀ := by omega
        simp only [IntervalBST.subInterval, h1, h2, ↓reduceIte] at hr ⊢
        have hb := right.subInterval_bounds hgt hjr
        have hrec := ihr hgt hjr hr
        have hnotlt : ¬ (right.subInterval j₀).2 < rt := by omega
        have hne : (right.subInterval j₀).2 ≠ rt := by omega
        simp only [IntervalBST.isAnc, IntervalBST.subInterval, hnotlt, hne, ↓reduceIte]
        exact hrec

/-- If `l < (T.subInterval j₀).1`, then `l₀ - 1` is an ancestor of `j₀` in `T`. -/
lemma isAnc_subInterval_left {l r : ℕ} (T : IntervalBST l r) {j₀ : ℕ}
    (hlj : l ≤ j₀) (hjr : j₀ < r) (hl : l < (T.subInterval j₀).1) :
    T.isAnc ((T.subInterval j₀).1 - 1) j₀ := by
  induction T with
  | empty _ => omega
  | @node l r rt hl' hr' left right ihl ihr =>
    by_cases h1 : j₀ < rt
    · simp only [IntervalBST.subInterval, h1, ↓reduceIte] at hl ⊢
      have hb := left.subInterval_bounds hlj h1
      have hrec := ihl hlj h1 hl
      have hlt : (left.subInterval j₀).1 - 1 < rt := by omega
      simp only [IntervalBST.isAnc, IntervalBST.subInterval, hlt, ↓reduceIte]
      exact hrec
    · by_cases h2 : j₀ = rt
      · simp only [IntervalBST.subInterval, h2, lt_irrefl, ↓reduceIte] at hl
      · have hgt : rt + 1 ≤ j₀ := by omega
        simp only [IntervalBST.subInterval, h1, h2, ↓reduceIte] at hl ⊢
        have hb := right.subInterval_bounds hgt hjr
        by_cases heq : (right.subInterval j₀).1 = rt + 1
        · rw [heq, Nat.add_sub_cancel]
          simp only [IntervalBST.isAnc, IntervalBST.subInterval, lt_irrefl, ↓reduceIte]
          exact ⟨hlj, hjr⟩
        · have hgt' : rt + 1 < (right.subInterval j₀).1 := lt_of_le_of_ne hb.1 (Ne.symm heq)
          have hrec := ihr hgt hjr hgt'
          have hnotlt : ¬ (right.subInterval j₀).1 - 1 < rt := by omega
          have hne : (right.subInterval j₀).1 - 1 ≠ rt := by omega
          simp only [IntervalBST.isAnc, IntervalBST.subInterval, hnotlt, hne, ↓reduceIte]
          exact hrec

/-- For any `k` in `j₀`'s subtree, `treeWeight k ≤ u j₀ * treeWeight (subInterval j₀).2`
whenever `(subInterval j₀).2 < r` and `u ∈ (0, 1]`. -/
lemma treeWeight_le_mul_of_subInterval_right {l r : ℕ} (T : IntervalBST l r) (h : l < r)
    {u : ℕ → ℝ} (hu : ∀ j, l ≤ j → j < r → 0 < u j ∧ u j ≤ 1)
    {j₀ k : ℕ} (hlj : l ≤ j₀) (hjr : j₀ < r)
    (hr : (T.subInterval j₀).2 < r) (hk : T.isAnc j₀ k) :
    T.treeWeight h u k ≤ u j₀ * T.treeWeight h u (T.subInterval j₀).2 := by
  set m := (T.subInterval j₀).2
  have hb := T.subInterval_bounds hlj hjr
  have hlm : l ≤ m := by omega
  have hmj : T.isAnc m j₀ := isAnc_subInterval_right T hlj hjr hr
  have hmk : T.isAnc m k := isAnc_trans T hlm hr hmj hk
  rw [T.treeWeight_factor_anc h u hlm hr hmk, mul_comm (u j₀)]
  refine mul_le_mul_of_nonneg_left ?_
    (le_of_lt (T.treeWeight_pos h (fun j hj1 hj2 _ ↦ (hu j hj1 hj2).1)))
  set S := (Finset.Ico (T.subInterval m).1 (T.subInterval m).2).filter (fun j ↦ j ≠ m ∧ T.isAnc j k)
  have hj₀_mem : j₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨hmj, by omega, hk⟩
  rw [← Finset.mul_prod_erase S u hj₀_mem]
  have hprod_le : ∏ x ∈ S.erase j₀, u x ≤ 1 := by
    have h1 : ∏ x ∈ S.erase j₀, u x ≤ ∏ _x ∈ S.erase j₀, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · simpa using h1
    · have hjS := Finset.mem_of_mem_erase hj
      have hbm := T.subInterval_bounds hlm hr
      have hjI := (Finset.mem_filter.mp hjS).1
      rw [Finset.mem_Ico] at hjI
      exact (hu j (le_trans hbm.1 hjI.1) (lt_of_lt_of_le hjI.2 hbm.2.2.2)).1.le
    · have hjS := Finset.mem_of_mem_erase hj
      have hbm := T.subInterval_bounds hlm hr
      have hjI := (Finset.mem_filter.mp hjS).1
      rw [Finset.mem_Ico] at hjI
      exact (hu j (le_trans hbm.1 hjI.1) (lt_of_lt_of_le hjI.2 hbm.2.2.2)).2
  simpa using mul_le_mul_of_nonneg_left hprod_le (hu j₀ hlj hjr).1.le

/-- Mirror of `treeWeight_le_mul_of_subInterval_right` for the left boundary `(subInterval j₀).1 - 1`. -/
lemma treeWeight_le_mul_of_subInterval_left {l r : ℕ} (T : IntervalBST l r) (h : l < r)
    {u : ℕ → ℝ} (hu : ∀ j, l ≤ j → j < r → 0 < u j ∧ u j ≤ 1)
    {j₀ k : ℕ} (hlj : l ≤ j₀) (hjr : j₀ < r)
    (hl : l < (T.subInterval j₀).1) (hk : T.isAnc j₀ k) :
    T.treeWeight h u k ≤ u j₀ * T.treeWeight h u ((T.subInterval j₀).1 - 1) := by
  set m := (T.subInterval j₀).1 - 1
  have hb := T.subInterval_bounds hlj hjr
  have hlm : l ≤ m := by omega
  have hmr : m < r := by omega
  have hmj : T.isAnc m j₀ := isAnc_subInterval_left T hlj hjr hl
  have hmk : T.isAnc m k := isAnc_trans T hlm hmr hmj hk
  rw [T.treeWeight_factor_anc h u hlm hmr hmk, mul_comm (u j₀)]
  refine mul_le_mul_of_nonneg_left ?_
    (le_of_lt (T.treeWeight_pos h (fun j hj1 hj2 _ ↦ (hu j hj1 hj2).1)))
  set S := (Finset.Ico (T.subInterval m).1 (T.subInterval m).2).filter (fun j ↦ j ≠ m ∧ T.isAnc j k)
  have hj₀_mem : j₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨hmj, by omega, hk⟩
  rw [← Finset.mul_prod_erase S u hj₀_mem]
  have hprod_le : ∏ x ∈ S.erase j₀, u x ≤ 1 := by
    have h1 : ∏ x ∈ S.erase j₀, u x ≤ ∏ _x ∈ S.erase j₀, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · simpa using h1
    · have hjS := Finset.mem_of_mem_erase hj
      have hbm := T.subInterval_bounds hlm hmr
      have hjI := (Finset.mem_filter.mp hjS).1
      rw [Finset.mem_Ico] at hjI
      exact (hu j (le_trans hbm.1 hjI.1) (lt_of_lt_of_le hjI.2 hbm.2.2.2)).1.le
    · have hjS := Finset.mem_of_mem_erase hj
      have hbm := T.subInterval_bounds hlm hmr
      have hjI := (Finset.mem_filter.mp hjS).1
      rw [Finset.mem_Ico] at hjI
      exact (hu j (le_trans hbm.1 hjI.1) (lt_of_lt_of_le hjI.2 hbm.2.2.2)).2
  simpa using mul_le_mul_of_nonneg_left hprod_le (hu j₀ hlj hjr).1.le

/-- Scaling change of variables on `ι → ℝ` for `r > 0`. -/
lemma setIntegral_smul_set_pi {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    {A : Set (ι → ℝ)} (_hA : MeasurableSet A) (g : (ι → ℝ) → ℂ) :
    ∫ x in (fun s : ι → ℝ ↦ r • s) '' A, g x =
      ((r ^ Fintype.card ι : ℝ) : ℂ) * ∫ s in A, g (r • s) := by
  have hfin : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_pi ℝ
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.smul (Units.mk0 r hr.ne')
  have he : ∀ s, e s = r • s := fun _ ↦ rfl
  have hmap : Measure.map e (volume.restrict A) =
      ENNReal.ofReal (r ^ Fintype.card ι)⁻¹ • (volume.restrict ((fun s : ι → ℝ ↦ r • s) '' A)) := by
    ext B hB
    rw [Measure.map_apply e.measurable hB, Measure.restrict_apply (e.measurable hB),
      Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
    have hpre : e ⁻¹' B ∩ A = r⁻¹ • (B ∩ (fun s : ι → ℝ ↦ r • s) '' A) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set, Set.mem_image, he]
      constructor
      · rintro ⟨hsB, hsA⟩
        exact ⟨r • s, ⟨hsB, s, hsA, rfl⟩, by simp [smul_smul, inv_mul_cancel₀ hr.ne']⟩
      · rintro ⟨y, ⟨hyB, x, hxA, rfl⟩, hys⟩
        have hxs : x = s := by
          rw [← hys, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        subst hxs
        exact ⟨hyB, hxA⟩
    rw [hpre, Measure.addHaar_smul volume r⁻¹ _, hfin, inv_pow,
      abs_of_pos (inv_pos.mpr (pow_pos hr _))]
  have h2 : ∫ x in (fun s : ι → ℝ ↦ r • s) '' A, g x =
      ((r ^ Fintype.card ι : ℝ) : ℂ) *
        ∫ x, g x ∂(ENNReal.ofReal (r ^ Fintype.card ι)⁻¹ •
          volume.restrict ((fun s : ι → ℝ ↦ r • s) '' A)) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le _)),
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), Complex.ofReal_one, one_mul]
  rw [h2, ← hmap, integral_map_equiv e]
  rfl

/-- Exact 1D Mellin substitution `r = δ * w ^ (1 / ε)` on `(0, δ)`:
`ε * ∫ r in (0, δ), r^(ε - 1) * F r = δ^ε * ∫ w in (0, 1), F (δ * w^(1/ε))`. -/
lemma eps_mul_integral_rpow_Ioo {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (F : ℝ → ℂ) :
    (ε : ℂ) * ∫ r in Ioo (0 : ℝ) δ, (r : ℂ) ^ ((ε : ℂ) - 1) * F r =
      (δ : ℂ) ^ (ε : ℂ) * ∫ w in Ioo (0 : ℝ) 1, F (δ * w ^ (1 / ε)) := by
  let φ : ℝ → ℝ := fun w ↦ δ * w ^ (1 / ε)
  let φ' : ℝ → ℝ := fun w ↦ δ * ((1 / ε) * w ^ (1 / ε - 1))
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioo 0 δ := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      exact ⟨mul_pos hδ (Real.rpow_pos_of_pos hw0 _),
        by nlinarith [Real.rpow_lt_one hw0.le hw1 (one_div_pos.mpr hε)]⟩
    · rintro ⟨hr0, hrδ⟩
      refine ⟨(r / δ) ^ ε, ⟨Real.rpow_pos_of_pos (div_pos hr0 hδ) _,
        Real.rpow_lt_one (div_pos hr0 hδ).le ((div_lt_one hδ).mpr hrδ) hε⟩, ?_⟩
      rw [← Real.rpow_mul (div_pos hr0 hδ).le, mul_one_div_cancel hε.ne', Real.rpow_one,
        mul_div_cancel₀ _ hδ.ne']
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' w) (Ioo 0 1) w := fun w hw ↦
    ((Real.hasDerivAt_rpow_const (Or.inl hw.1.ne')).const_mul δ).hasDerivWithinAt
  have hinj : Set.InjOn φ (Ioo 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : w₁ ^ (1 / ε) = w₂ ^ (1 / ε) := mul_left_cancel₀ hδ.ne' heq
    have := congrArg (fun x : ℝ ↦ x ^ ε) h1
    simp only [← Real.rpow_mul hw₁.1.le, ← Real.rpow_mul hw₂.1.le,
      one_div_mul_cancel hε.ne', Real.rpow_one] at this
    exact this
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have hφ'_pos : 0 < φ' w :=
    mul_pos hδ (mul_pos (one_div_pos.mpr hε) (Real.rpow_pos_of_pos hw.1 _))
  have hφ_pos : 0 < φ w := mul_pos hδ (Real.rpow_pos_of_pos hw.1 _)
  rw [abs_of_pos hφ'_pos, Complex.real_smul]
  have hpow : (φ w : ℂ) ^ ((ε : ℂ) - 1) = ((φ w ^ (ε - 1) : ℝ) : ℂ) := by
    rw [show ((ε : ℂ) - 1) = ((ε - 1 : ℝ) : ℂ) by push_cast; rfl,
      (Complex.ofReal_cpow hφ_pos.le _).symm]
  have hδpow : (δ : ℂ) ^ (ε : ℂ) = ((δ ^ ε : ℝ) : ℂ) := (Complex.ofReal_cpow hδ.le _).symm
  rw [hpow, hδpow, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  congr 1
  dsimp only [φ, φ']
  rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hw.1.le _), ← Real.rpow_mul hw.1.le]
  have h1 : (1 / ε) * (ε - 1) = 1 - 1 / ε := by field_simp [hε.ne']
  rw [h1]
  have hw_prod : w ^ (1 / ε - 1) * w ^ (1 - 1 / ε) = 1 := by
    rw [← Real.rpow_add hw.1, show (1 / ε - 1) + (1 - 1 / ε) = 0 by ring, Real.rpow_zero]
  have hδ_prod : δ * δ ^ (ε - 1) = δ ^ ε := by
    rw [← Real.rpow_one_add' hδ.le (by linarith : (1 : ℝ) + (ε - 1) ≠ 0)]
    ring_nf
  calc ε * (δ * (1 / ε * w ^ (1 / ε - 1))) * (δ ^ (ε - 1) * w ^ (1 - 1 / ε))
      = (ε * (1 / ε)) * (δ * δ ^ (ε - 1)) * (w ^ (1 / ε - 1) * w ^ (1 - 1 / ε)) := by ring
    _ = 1 * δ ^ ε * 1 := by rw [mul_one_div_cancel hε.ne', hδ_prod, hw_prod]
    _ = δ ^ ε := by ring

end ResidueHelpers

section UpperWallResidue

/-- Minimal elements of a finset `U ⊆ P`. -/
def upperMinFinset {P : Type*} [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (U : Finset P) : Finset P :=
  U.filter fun m ↦ ∀ u ∈ U, u ≤ m → u = m

/-- Outer induced parameter on `P \ U` at the upper wall `L_U^up = 0`. -/
def upperOuterParam {P : Type*} [DecidableEq P] (U : Finset P) (p₀ : ParamSpace P) :
    ParamSpace {x : P // x ∉ U} :=
  (fun v ↦ p₀.1 v.1 + ∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u),
   fun v ↦ p₀.2.1 v.1,
   fun v v' ↦ p₀.2.2 v.1 v'.1)

/-- Inner induced parameter on `U \ {m}` (for `m ∈ min(U)`) at the upper wall `L_U^up = 0`. -/
def upperInnerParam {P : Type*} (U : Finset P) (m : P) (p₀ : ParamSpace P) :
    ParamSpace {u : P // u ∈ U ∧ u ≠ m} :=
  (fun u ↦ p₀.1 u.1,
   fun u ↦ 1 + p₀.2.2 u.1 m + p₀.2.2 m u.1,
   fun u u' ↦ p₀.2.2 u.1 u'.1)

/-- Real-positive transverse direction for an upper wall `U`: adds `1 / |U|` to `a_u` for `u ∈ U`. -/
noncomputable def upperTransverseDir {P : Type*} [DecidableEq P] (U : Finset P) : ParamSpace P :=
  (fun x ↦ if x ∈ U then ((U.card : ℂ)⁻¹) else 0,
   fun _ ↦ 0,
   fun _ _ ↦ 0)

lemma upperTransverseDir_re_nonneg {P : Type*} [DecidableEq P] (U : Finset P) :
    (∀ x, 0 ≤ ((upperTransverseDir U).1 x).re) ∧
    (∀ x, 0 ≤ ((upperTransverseDir U).2.1 x).re) ∧
    (∀ x y, 0 ≤ ((upperTransverseDir U).2.2 x y).re) := by
  refine ⟨fun x ↦ ?_, fun _ ↦ by simp [upperTransverseDir], fun _ _ ↦ by simp [upperTransverseDir]⟩
  dsimp only [upperTransverseDir]
  split_ifs
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp

private lemma sum_offDiag_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (e : α ↪ β) (f : β → β → ℂ) :
    ∑ pq ∈ (s.map e).offDiag, f pq.1 pq.2 = ∑ pq ∈ s.offDiag, f (e pq.1) (e pq.2) := by
  refine Finset.sum_bij (fun pq _ ↦ (e pq.1, e pq.2)) ?_ ?_ ?_ ?_ |>.symm
  · intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_map_of_mem e h1, Finset.mem_map_of_mem e h2,
      fun h ↦ hne (e.injective h)⟩
  · intro pq₁ _ pq₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    rcases Finset.mem_map.mp h1 with ⟨a, ha, ha_eq⟩
    rcases Finset.mem_map.mp h2 with ⟨b, hb, hb_eq⟩
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, fun h ↦ hne (ha_eq.symm.trans ((congrArg e h).trans hb_eq))⟩,
      Prod.ext ha_eq hb_eq⟩
  · intro _ _; rfl

private lemma prod_offDiag_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (e : α ↪ β) (f : β → β → ℂ) :
    ∏ pq ∈ (s.map e).offDiag, f pq.1 pq.2 = ∏ pq ∈ s.offDiag, f (e pq.1) (e pq.2) := by
  refine Finset.prod_bij (fun pq _ ↦ (e pq.1, e pq.2)) ?_ ?_ ?_ ?_ |>.symm
  · intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_map_of_mem e h1, Finset.mem_map_of_mem e h2,
      fun h ↦ hne (e.injective h)⟩
  · intro pq₁ _ pq₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨h1, h2, hne⟩
    rcases Finset.mem_map.mp h1 with ⟨a, ha, ha_eq⟩
    rcases Finset.mem_map.mp h2 with ⟨b, hb, hb_eq⟩
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, fun h ↦ hne (ha_eq.symm.trans ((congrArg e h).trans hb_eq))⟩,
      Prod.ext ha_eq hb_eq⟩
  · intro _ _; rfl

private lemma cpow_sum_of_pos {α : Type*} {r : ℝ} (hr0 : 0 < r) (S : Finset α) (f : α → ℂ) :
    (r : ℂ) ^ (∑ i ∈ S, f i) = ∏ i ∈ S, (r : ℂ) ^ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr0.ne'), ih]

lemma wallFunctional_upper_add_transverse {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P) (p₀ : ParamSpace P)
    (h0 : wallFunctional (Wall.upper U hU) p₀ = 0) :
    wallFunctional (Wall.upper U hU) (p₀ + upperTransverseDir U) = 1 := by
  have hUne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
  have hlin : wallFunctional (Wall.upper U hU) (p₀ + upperTransverseDir U) =
      wallFunctional (Wall.upper U hU) p₀ +
        ∑ u ∈ U, (upperTransverseDir U).1 u := by
    simp only [wallFunctional, upperFunctional, upperTransverseDir,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zero, Finset.sum_add_distrib]
    ring
  rw [hlin, h0, zero_add]
  have hne : (U.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hUne.card_pos.ne'
  calc ∑ u ∈ U, (upperTransverseDir U).1 u
      = ∑ u ∈ U, (U.card : ℂ)⁻¹ := Finset.sum_congr rfl fun u hu ↦ by simp [upperTransverseDir, hu]
    _ = (U.card : ℂ) * (U.card : ℂ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ hne

lemma upperAddTransverse_mem_tube {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P) (p₀ : ParamSpace P)
    (h0 : wallFunctional (Wall.upper U hU) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.upper U hU → 0 < (wallFunctional w p₀).re)
    {ε : ℝ} (hε : 0 < ε) :
    p₀ + (ε : ℂ) • upperTransverseDir U ∈ posetSelbergTube P := by
  have hUne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
  have hcard_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hUne.card_pos
  rw [mem_posetSelbergTube_iff_wall]
  intro w
  cases w with
  | upper U' hU' =>
    have hval : wallFunctional (Wall.upper U' hU') (p₀ + (ε : ℂ) • upperTransverseDir U) =
        wallFunctional (Wall.upper U' hU') p₀ +
          (ε : ℂ) * ∑ u ∈ U', (upperTransverseDir U).1 u := by
      simp only [wallFunctional, upperFunctional, upperTransverseDir,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mul_zero, add_zero, Finset.sum_add_distrib, Finset.mul_sum]
      ring
    rw [hval, Complex.add_re]
    have hsum_re : ((ε : ℂ) * ∑ u ∈ U', (upperTransverseDir U).1 u).re =
        ε * ∑ u ∈ U', ((upperTransverseDir U).1 u).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    rw [hsum_re]
    by_cases hw : Wall.upper U' hU' = Wall.upper U hU
    · have hU'eq : U' = U := by injection hw
      subst U'
      have hre0 : (wallFunctional (Wall.upper U hU) p₀).re = 0 := by rw [h0]; simp
      have hsum1 : ∑ u ∈ U, ((upperTransverseDir U).1 u).re = 1 := by
        have h1 : ∀ u ∈ U, ((upperTransverseDir U).1 u).re = (U.card : ℝ)⁻¹ := fun u hu ↦ by
          simp only [upperTransverseDir, hu, ↓reduceIte]
          have : ((U.card : ℂ)⁻¹) = (((U.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ hcard_pos.ne']
      rw [hre0, hsum1, mul_one, zero_add]; exact hε
    · have hre_nn : 0 ≤ ∑ u ∈ U', ((upperTransverseDir U).1 u).re :=
        Finset.sum_nonneg fun u _ ↦ (upperTransverseDir_re_nonneg U).1 u
      linarith [hpos _ hw, mul_nonneg hε.le hre_nn]
  | lower D hD =>
    have hval : wallFunctional (Wall.lower D hD) (p₀ + (ε : ℂ) • upperTransverseDir U) =
        wallFunctional (Wall.lower D hD) p₀ := by
      simp [wallFunctional, lowerFunctional, upperTransverseDir]
    rw [hval]; exact hpos _ (by intro h; cases h)
  | cvx K hK =>
    have hval : wallFunctional (Wall.cvx K hK) (p₀ + (ε : ℂ) • upperTransverseDir U) =
        wallFunctional (Wall.cvx K hK) p₀ := by
      simp [wallFunctional, cvxFunctional, upperTransverseDir]
    rw [hval]; exact hpos _ (by intro h; cases h)

/-- The outer induced parameter lies in `posetSelbergTube {x : P // x ∉ U}`. -/
lemma upperOuterParam_mem_tube {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P) (p₀ : ParamSpace P)
    (h0 : wallFunctional (Wall.upper U hU) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.upper U hU → 0 < (wallFunctional w p₀).re) :
    upperOuterParam U p₀ ∈ posetSelbergTube {x : P // x ∉ U} := by
  have hU_props : U.Nonempty ∧ IsUpperSet (U : Set P) := (Finset.mem_filter.mp hU).2
  rw [mem_posetSelbergTube_iff_wall]
  intro w
  let emb : {x : P // x ∉ U} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  cases w with
  | upper U' hU' =>
    have hU'_props : U'.Nonempty ∧ IsUpperSet (U' : Set {x : P // x ∉ U}) :=
      (Finset.mem_filter.mp hU').2
    let U₁ : Finset P := U ∪ U'.map emb
    have hdisj : Disjoint U (U'.map emb) := by
      rw [Finset.disjoint_left]
      intro x hxU hxmap
      rcases Finset.mem_map.mp hxmap with ⟨y, _, rfl⟩
      exact y.2 hxU
    have hU₁_ne : U₁.Nonempty := hU_props.1.mono Finset.subset_union_left
    have hU₁_up : IsUpperSet (U₁ : Set P) := by
      intro x y hxy hx
      simp only [U₁, Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
        Finset.mem_coe] at hx ⊢
      rcases hx with hxU | ⟨x', hx'U', rfl⟩
      · exact Or.inl (hU_props.2 hxy hxU)
      · by_cases hyU : y ∈ U
        · exact Or.inl hyU
        · exact Or.inr ⟨⟨y, hyU⟩, hU'_props.2 hxy hx'U', rfl⟩
    have hU₁_mem : U₁ ∈ upperWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU₁_ne, hU₁_up⟩
    have hU₁_ne_U : (Wall.upper U₁ hU₁_mem : Wall P) ≠ Wall.upper U hU := by
      intro heq
      have hUeq : U₁ = U := by injection heq
      obtain ⟨y, hy⟩ := hU'_props.1
      have hyU₁ : y.1 ∈ U₁ := Finset.mem_union_right U (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
      have hyU : y.1 ∈ U := by rwa [hUeq] at hyU₁
      exact y.2 hyU
    have hL : wallFunctional (Wall.upper U' hU') (upperOuterParam U p₀) =
        wallFunctional (Wall.upper U₁ hU₁_mem) p₀ := by
      have hsub : wallFunctional (Wall.upper U₁ hU₁_mem) p₀ =
          wallFunctional (Wall.upper U hU) p₀ +
            wallFunctional (Wall.upper U' hU') (upperOuterParam U p₀) := by
        simp only [wallFunctional, upperFunctional, upperOuterParam]
        have hsum_a : ∑ x ∈ U₁, p₀.1 x = ∑ x ∈ U, p₀.1 x + ∑ v ∈ U', p₀.1 v.1 := by
          rw [Finset.sum_union hdisj, Finset.sum_map]; rfl
        have hsum_c : ∑ pq ∈ U₁.offDiag, p₀.2.2 pq.1 pq.2 =
            ∑ pq ∈ U.offDiag, p₀.2.2 pq.1 pq.2 +
            ∑ pq ∈ U'.offDiag, p₀.2.2 pq.1.1 pq.2.1 +
            ∑ v ∈ U', ∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u) := by
          rw [Finset.offDiag_union hdisj, Finset.sum_union, Finset.sum_union, Finset.sum_union]
          · have h1 : ∑ pq ∈ (U'.map emb).offDiag, p₀.2.2 pq.1 pq.2 =
                ∑ pq ∈ U'.offDiag, p₀.2.2 pq.1.1 pq.2.1 := sum_offDiag_map U' emb p₀.2.2
            have h2 : ∑ pq ∈ U ×ˢ U'.map emb, p₀.2.2 pq.1 pq.2 =
                ∑ v ∈ U', ∑ u ∈ U, p₀.2.2 u v.1 := by
              rw [Finset.sum_product_right, Finset.sum_map]; rfl
            have h3 : ∑ pq ∈ U'.map emb ×ˢ U, p₀.2.2 pq.1 pq.2 =
                ∑ v ∈ U', ∑ u ∈ U, p₀.2.2 v.1 u := by
              rw [Finset.sum_product, Finset.sum_map]; rfl
            rw [h1, h2, h3]
            simp only [Finset.sum_add_distrib]
            ring
          · exact Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦
              Finset.disjoint_left.mp hdisj (Finset.mem_offDiag.mp hpq1).1 (Finset.mem_offDiag.mp hpq2).1
          · exact Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦ by
              rcases Finset.mem_union.mp hpq1 with h1 | h2
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_offDiag.mp h1).2.1 (Finset.mem_product.mp hpq2).2
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hpq2).1 (Finset.mem_offDiag.mp h2).1
          · exact Finset.disjoint_left.mpr fun pq hpq1 hpq2 ↦ by
              rcases Finset.mem_union.mp hpq1 with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · exact Finset.disjoint_left.mp hdisj (Finset.mem_offDiag.mp h1).1 (Finset.mem_product.mp hpq2).1
                · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hpq2).2 (Finset.mem_offDiag.mp h2).2.1
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h3).1 (Finset.mem_product.mp hpq2).1
        rw [hsum_a, hsum_c, Finset.sum_add_distrib]
        ring
      rw [hsub, h0, zero_add]
    rw [hL]
    exact hpos _ hU₁_ne_U
  | lower D' hD' =>
    have hD'_props : D'.Nonempty ∧ IsLowerSet (D' : Set {x : P // x ∉ U}) :=
      (Finset.mem_filter.mp hD').2
    let D₁ : Finset P := D'.map emb
    have hD₁_ne : D₁.Nonempty := Finset.Nonempty.map (f := emb) hD'_props.1
    have hD₁_lo : IsLowerSet (D₁ : Set P) := by
      intro x y hxy hx
      simp only [D₁, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
      rcases hx with ⟨x', hx'D', rfl⟩
      have hyU : y ∉ U := fun hyU ↦ x'.2 (hU_props.2 hxy hyU)
      exact ⟨⟨y, hyU⟩, hD'_props.2 hxy hx'D', rfl⟩
    have hD₁_mem : D₁ ∈ lowerWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₁_ne, hD₁_lo⟩
    have hL : wallFunctional (Wall.lower D' hD') (upperOuterParam U p₀) =
        wallFunctional (Wall.lower D₁ hD₁_mem) p₀ := by
      simp only [wallFunctional, lowerFunctional, upperOuterParam, D₁, Finset.sum_map]
      rw [sum_offDiag_map D' emb p₀.2.2]; rfl
    rw [hL]
    exact hpos _ (by intro h; cases h)
  | cvx K' hK' =>
    have hK'_props : 2 ≤ K'.card ∧ (K' : Set {x : P // x ∉ U}).OrdConnected :=
      (Finset.mem_filter.mp hK').2
    let K₁ : Finset P := K'.map emb
    have hK₁_card : 2 ≤ K₁.card := by simpa [K₁] using hK'_props.1
    have hK₁_ord : (K₁ : Set P).OrdConnected := by
      refine ⟨fun a ha b hb x hx ↦ ?_⟩
      simp only [K₁, Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb ⊢
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      have hxU : x ∉ U := fun hxU ↦ b'.2 (hU_props.2 hx.2 hxU)
      exact ⟨⟨x, hxU⟩, hK'_props.2.out ha' hb' ⟨hx.1, hx.2⟩, rfl⟩
    have hK₁_mem : K₁ ∈ cvxWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK₁_card, hK₁_ord⟩
    have hL : wallFunctional (Wall.cvx K' hK') (upperOuterParam U p₀) =
        wallFunctional (Wall.cvx K₁ hK₁_mem) p₀ := by
      simp only [wallFunctional, cvxFunctional, upperOuterParam, K₁, Finset.card_map]
      rw [sum_offDiag_map K' emb p₀.2.2]; rfl
    rw [hL]
    exact hpos _ (by intro h; cases h)

/-- For minimal `m ∈ U`, the inner induced parameter lies in `posetSelbergTube {u : P // u ∈ U ∧ u ≠ m}`. -/
lemma upperInnerParam_mem_tube {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P)
    (m : P) (hmU : m ∈ U) (hm_min : ∀ u ∈ U, u ≤ m → u = m) (p₀ : ParamSpace P)
    (hpos : ∀ w : Wall P, w ≠ Wall.upper U hU → 0 < (wallFunctional w p₀).re) :
    upperInnerParam U m p₀ ∈ posetSelbergTube {u : P // u ∈ U ∧ u ≠ m} := by
  have hU_props : U.Nonempty ∧ IsUpperSet (U : Set P) := (Finset.mem_filter.mp hU).2
  rw [mem_posetSelbergTube_iff_wall]
  intro w
  let emb : {u : P // u ∈ U ∧ u ≠ m} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  cases w with
  | upper U' hU' =>
    have hU'_props : U'.Nonempty ∧ IsUpperSet (U' : Set {u : P // u ∈ U ∧ u ≠ m}) :=
      (Finset.mem_filter.mp hU').2
    let U₁ : Finset P := U'.map emb
    have hU₁_ne : U₁.Nonempty := Finset.Nonempty.map (f := emb) hU'_props.1
    have hU₁_up : IsUpperSet (U₁ : Set P) := by
      intro x y hxy hx
      simp only [U₁, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
      rcases hx with ⟨x', hx', rfl⟩
      have hyU : y ∈ U := hU_props.2 hxy x'.2.1
      have hym : y ≠ m := fun h ↦ x'.2.2 (hm_min x'.1 x'.2.1 (h ▸ hxy))
      exact ⟨⟨y, hyU, hym⟩, hU'_props.2 hxy hx', rfl⟩
    have hU₁_mem : U₁ ∈ upperWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU₁_ne, hU₁_up⟩
    have hU₁_ne_U : (Wall.upper U₁ hU₁_mem : Wall P) ≠ Wall.upper U hU := by
      intro heq
      have hUeq : U₁ = U := by injection heq
      have : m ∈ U₁ := hUeq.symm ▸ hmU
      rcases Finset.mem_map.mp this with ⟨y, _, hy⟩
      exact y.2.2 hy
    have hL : wallFunctional (Wall.upper U' hU') (upperInnerParam U m p₀) =
        wallFunctional (Wall.upper U₁ hU₁_mem) p₀ := by
      simp only [wallFunctional, upperFunctional, upperInnerParam, U₁, Finset.sum_map]
      rw [sum_offDiag_map U' emb p₀.2.2]; rfl
    rw [hL]
    exact hpos _ hU₁_ne_U
  | lower D' hD' =>
    have hD'_props : D'.Nonempty ∧ IsLowerSet (D' : Set {u : P // u ∈ U ∧ u ≠ m}) :=
      (Finset.mem_filter.mp hD').2
    let K₁ : Finset P := insert m (D'.map emb)
    have hm_not : m ∉ D'.map emb := by
      intro hm
      rcases Finset.mem_map.mp hm with ⟨y, _, hy⟩
      exact y.2.2 hy
    have hK₁_card : 2 ≤ K₁.card := by
      rw [Finset.card_insert_of_notMem hm_not, Finset.card_map]
      have := hD'_props.1.card_pos; omega
    have hK₁_ord : (K₁ : Set P).OrdConnected := by
      refine ⟨fun a ha b hb x hx ↦ ?_⟩
      simp only [K₁, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff,
        Set.mem_image, Finset.mem_coe] at ha hb ⊢
      have haU : a ∈ U := by rcases ha with rfl | ⟨a', _, rfl⟩; exact hmU; exact a'.2.1
      have hxU : x ∈ U := hU_props.2 hx.1 haU
      by_cases hxm : x = m
      · exact Or.inl hxm
      · rcases hb with rfl | ⟨b', hb', rfl⟩
        · exact absurd (hm_min x hxU hx.2) hxm
        · exact Or.inr ⟨⟨x, hxU, hxm⟩, hD'_props.2 hx.2 hb', rfl⟩
    have hK₁_mem : K₁ ∈ cvxWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK₁_card, hK₁_ord⟩
    have hL : wallFunctional (Wall.lower D' hD') (upperInnerParam U m p₀) =
        wallFunctional (Wall.cvx K₁ hK₁_mem) p₀ := by
      simp only [wallFunctional, lowerFunctional, cvxFunctional, upperInnerParam, K₁]
      rw [Finset.card_insert_of_notMem hm_not, Finset.card_map, Nat.cast_add, Nat.cast_one]
      have hoff : (insert m (D'.map emb)).offDiag =
          (D'.map emb).offDiag ∪ (({m} : Finset P) ×ˢ D'.map emb) ∪
            (D'.map emb ×ˢ ({m} : Finset P)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_union, Finset.mem_product,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hy, hxy⟩
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact Or.inl (Or.inr ⟨rfl, hy⟩)
          · exact Or.inr ⟨hx, rfl⟩
          · exact Or.inl (Or.inl ⟨hx, hy, hxy⟩)
        · rintro ((⟨hx, hy, hxy⟩ | ⟨rfl, hy⟩) | ⟨hx, rfl⟩)
          · exact ⟨Or.inr hx, Or.inr hy, hxy⟩
          · exact ⟨Or.inl rfl, Or.inr hy, fun h ↦ hm_not (h ▸ hy)⟩
          · exact ⟨Or.inr hx, Or.inl rfl, fun h ↦ hm_not (h ▸ hx)⟩
      rw [hoff, Finset.sum_union, Finset.sum_union]
      · have h1 : ∑ pq ∈ (D'.map emb).offDiag, p₀.2.2 pq.1 pq.2 =
            ∑ pq ∈ D'.offDiag, p₀.2.2 pq.1.1 pq.2.1 := sum_offDiag_map D' emb p₀.2.2
        have h2 : ∑ pq ∈ ({m} : Finset P) ×ˢ D'.map emb, p₀.2.2 pq.1 pq.2 =
            ∑ d ∈ D', p₀.2.2 m d.1 := by
          rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_map]; rfl
        have h3 : ∑ pq ∈ D'.map emb ×ˢ ({m} : Finset P), p₀.2.2 pq.1 pq.2 =
            ∑ d ∈ D', p₀.2.2 d.1 m := by
          rw [Finset.sum_product, Finset.sum_map]
          simp only [Finset.sum_singleton]; rfl
        rw [h1, h2, h3]
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring
      · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦
          hm_not ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).1) ▸ (Finset.mem_offDiag.mp h1).1)
      · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦ by
          rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact hm_not ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).2) ▸
              (Finset.mem_offDiag.mp h1a).2.1)
          · exact hm_not ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).2) ▸
              (Finset.mem_product.mp h1b).2)
    rw [hL]
    exact hpos _ (by intro h; cases h)
  | cvx K' hK' =>
    have hK'_props : 2 ≤ K'.card ∧ (K' : Set {u : P // u ∈ U ∧ u ≠ m}).OrdConnected :=
      (Finset.mem_filter.mp hK').2
    let K₁ : Finset P := K'.map emb
    have hK₁_card : 2 ≤ K₁.card := by simpa [K₁] using hK'_props.1
    have hK₁_ord : (K₁ : Set P).OrdConnected := by
      refine ⟨fun a ha b hb x hx ↦ ?_⟩
      simp only [K₁, Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb ⊢
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      have hxU : x ∈ U := hU_props.2 hx.1 a'.2.1
      have hxm : x ≠ m := fun h ↦ a'.2.2 (hm_min a'.1 a'.2.1 (h ▸ hx.1))
      exact ⟨⟨x, hxU, hxm⟩, hK'_props.2.out ha' hb' ⟨hx.1, hx.2⟩, rfl⟩
    have hK₁_mem : K₁ ∈ cvxWalls P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK₁_card, hK₁_ord⟩
    have hL : wallFunctional (Wall.cvx K' hK') (upperInnerParam U m p₀) =
        wallFunctional (Wall.cvx K₁ hK₁_mem) p₀ := by
      simp only [wallFunctional, cvxFunctional, upperInnerParam, K₁, Finset.card_map]
      rw [sum_offDiag_map K' emb p₀.2.2]; rfl
    rw [hL]
    exact hpos _ (by intro h; cases h)

/-- Cutoff `δ_out(t_out) = (1/2) * min({1} ∪ {t_out v : v ∉ U})` on `P \ U`. -/
noncomputable def upperDeltaOut {P : Type*} [Fintype P] [DecidableEq P] (U : Finset P)
    (t_out : {x : P // x ∉ U} → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Finset.univ : Finset {x : P // x ∉ U}).fold min (1 : ℝ) t_out

/-- Cutoff `δ(t)` on `P → ℝ` depending only on `t|_{P \ U}`. -/
noncomputable def upperDelta {P : Type*} [Fintype P] [DecidableEq P] (U : Finset P)
    (t : P → ℝ) : ℝ :=
  upperDeltaOut U (fun v ↦ t v.1)

lemma upperDeltaOut_pos {P : Type*} [Fintype P] [DecidableEq P] (U : Finset P)
    {t_out : {x : P // x ∉ U} → ℝ} (ht : ∀ v, 0 < t_out v) :
    0 < upperDeltaOut U t_out := by
  unfold upperDeltaOut
  refine mul_pos (by norm_num) ?_
  have hfold : ∀ (s : Finset {x : P // x ∉ U}), 0 < s.fold min (1 : ℝ) t_out := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact lt_min (ht a) ih
  exact hfold Finset.univ

lemma upperDeltaOut_le_half {P : Type*} [Fintype P] [DecidableEq P] (U : Finset P)
    (t_out : {x : P // x ∉ U} → ℝ) :
    upperDeltaOut U t_out ≤ 1 / 2 := by
  unfold upperDeltaOut
  have hfold : ∀ (s : Finset {x : P // x ∉ U}), s.fold min (1 : ℝ) t_out ≤ 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_trans (min_le_right _ _) ih
  linarith [hfold Finset.univ]

lemma upperDeltaOut_le_half_coord {P : Type*} [Fintype P] [DecidableEq P] (U : Finset P)
    (t_out : {x : P // x ∉ U} → ℝ) (v : {x : P // x ∉ U}) :
    upperDeltaOut U t_out ≤ (1 / 2 : ℝ) * t_out v := by
  unfold upperDeltaOut
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hfold : ∀ (s : Finset {x : P // x ∉ U}), v ∈ s → s.fold min (1 : ℝ) t_out ≤ t_out v :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro h; simp at h
      | @insert a s ha ih =>
        intro hv
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih hvs)
  exact hfold Finset.univ (Finset.mem_univ v)

lemma upperDeltaOut_ge_of_le {P : Type*} [Fintype P] [DecidableEq P] (U : Finset P)
    (t_out : {x : P // x ∉ U} → ℝ) {c : ℝ} (hc1 : c ≤ 1) (hct : ∀ v, c ≤ t_out v) :
    (1 / 2 : ℝ) * c ≤ upperDeltaOut U t_out := by
  unfold upperDeltaOut
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hfold : ∀ (s : Finset {x : P // x ∉ U}), c ≤ s.fold min (1 : ℝ) t_out := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hc1
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_min (hct a) ih
  exact hfold Finset.univ

lemma measurable_upperDeltaOut {P : Type*} [Fintype P] [DecidableEq P] (U : Finset P) :
    Measurable (upperDeltaOut U) := by
  unfold upperDeltaOut
  refine measurable_const.mul ?_
  have hfold : ∀ (s : Finset {x : P // x ∉ U}),
      Measurable (fun t_out : {x : P // x ∉ U} → ℝ ↦ s.fold min (1 : ℝ) t_out) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using measurable_const
    | @insert a s ha ih =>
      simp only [Finset.fold_insert ha]
      exact (measurable_pi_apply a).min ih
  exact hfold Finset.univ

lemma measurable_upperDelta {P : Type*} [Fintype P] [DecidableEq P] (U : Finset P) :
    Measurable (upperDelta U) :=
  (measurable_upperDeltaOut U).comp (Measurable.of_eval fun v ↦ measurable_pi_apply v.1)

/-- On the upper tail `S_tail = {t ∈ orderPolytope P | ∃ u ∈ U, upperDelta U t ≤ t u}`,
any BST node `j` representing `Wall.upper U` satisfies `u j ≥ 1 / (2 * U.card)`. -/
lemma upper_tail_bst_sep {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P) :
    ∀ (e : GoodPerm P) (T : IntervalBST 0 (Fintype.card P + 1)) (u : Fin (Fintype.card P) → ℝ),
      (∀ i, u i ∈ Ioo (0 : ℝ) 1) →
      (fun x ↦ toU (Fintype.card P) (treeChart (Fintype.card P) T u) (e.1.symm x)) ∈
        {t ∈ MultipleZeta.orderPolytope P | ∃ x ∈ U, upperDelta U t ≤ t x} →
      ∀ i : Fin (Fintype.card P), wallOfNode e T i = Wall.upper U hU →
        (1 : ℝ) / (2 * U.card) ≤ u i := by
  intro e T u hu ht i hwi
  let Δ := treeChart (Fintype.card P) T u
  let t : P → ℝ := fun x ↦ toU (Fintype.card P) Δ (e.1.symm x)
  have ht_tail : ∃ x ∈ U, upperDelta U t ≤ t x := ht.2
  -- Extract `subInterval (nonRootNat T i) = (0, r)` and `U = {x | (e.1.symm x).1 < r}`.
  let j₀ := nonRootNat T i
  let l := (T.subInterval j₀).1
  let r := (T.subInterval j₀).2
  have hlj : 0 ≤ j₀ := Nat.zero_le _
  have hjr : j₀ < Fintype.card P + 1 := nonRootNat_lt T i
  have hb := T.subInterval_bounds hlj hjr
  have hnotfull : ¬ (l = 0 ∧ r = Fintype.card P + 1) := by
    rintro ⟨hl0, hrn⟩
    exact nonRootNat_ne_root T i
      ((T.subInterval_eq_root_iff (Nat.zero_lt_succ (Fintype.card P)) hlj hjr).mp
        (Prod.ext hl0 hrn))
  have hl0 : l = 0 := by
    by_contra hl0
    unfold wallOfNode at hwi
    simp only [show (T.subInterval (nonRootNat T i)).1 ≠ 0 from hl0, ↓reduceDIte] at hwi
    split_ifs at hwi <;> cases hwi
  have hr_lt : r < Fintype.card P + 1 := by omega
  have hr_pos : 0 < r := by omega
  have hU_eq : U = Finset.univ.filter fun x : P ↦ (e.1.symm x).1 < r := by
    unfold wallOfNode at hwi
    simp only [show (T.subInterval (nonRootNat T i)).1 = 0 from hl0, ↓reduceDIte] at hwi
    injection hwi with hUeq
    exact hUeq.symm
  have hU_card : U.card = r := by
    rw [hU_eq]
    have hbij : (Finset.univ.filter fun x : P ↦ (e.1.symm x).1 < r).card =
        (Finset.univ.filter fun k : Fin (Fintype.card P) ↦ k.1 < r).card := by
      refine Finset.card_bij (fun x _ ↦ e.1.symm x)
        (fun x hx ↦ by simpa using hx)
        (fun x₁ _ x₂ _ h ↦ e.1.symm.injective h)
        (fun k hk ↦ ⟨e.1 k, by simpa using hk, by simp⟩)
    rw [hbij]
    have hbij2 : (Finset.univ.filter fun k : Fin (Fintype.card P) ↦ k.1 < r).card =
        (Finset.range r).card := by
      refine Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun k₁ _ k₂ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
          by simp [Finset.mem_range.mp hm], rfl⟩)
    rw [hbij2, Finset.card_range]
  -- Tree weights and `u` bounds on `[0, n + 1)`
  have hu_ext : ∀ j, 0 ≤ j → j < Fintype.card P + 1 → 0 < extU T u j ∧ extU T u j ≤ 1 := by
    intro j _ hj
    unfold extU
    rw [dite_eq_left hj]
    split_ifs with hne
    · exact ⟨(hu _).1, (hu _).2.le⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  have hS_pos : 0 < weightSum (Fintype.card P) T u := by
    unfold weightSum
    exact Finset.sum_pos (fun k hk ↦ T.treeWeight_pos (Nat.zero_lt_succ _)
      (fun j hj1 hj2 _ ↦ (hu_ext j hj1 hj2).1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hw_pos : ∀ k < Fintype.card P + 1,
      0 < T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) k := fun k _ ↦
    T.treeWeight_pos (Nat.zero_lt_succ _) (fun j hj1 hj2 _ ↦ (hu_ext j hj1 hj2).1)
  have hw_le : ∀ k < r, T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) k ≤
      u i * T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) r := by
    intro k hk
    have h1 := treeWeight_le_mul_of_subInterval_right T (Nat.zero_lt_succ _) hu_ext hlj hjr hr_lt
      (show T.isAnc j₀ k by unfold IntervalBST.isAnc; exact ⟨by omega, hk⟩)
    rwa [extU_nonRootNat] at h1
  -- Express `toU n Δ m` via `treeWeight / weightSum`
  have htoU_eq : ∀ m : Fin (Fintype.card P), toU (Fintype.card P) Δ m =
      (∑ k ∈ Finset.range (m.1 + 1),
        T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) k) /
        weightSum (Fintype.card P) T u := by
    intro m
    rw [Finset.sum_div]
    have hsum : ∑ k : Fin (Fintype.card P) with k ≤ m, Δ k =
        ∑ k ∈ Finset.range (m.1 + 1),
          T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) k /
            weightSum (Fintype.card P) T u := by
      refine Finset.sum_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
        (fun k₁ _ k₂ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; have := m.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)
        (fun k _ ↦ ?_)
      have hk := Δ_full_treeChart (Fintype.card P) T u hS_pos.ne' ⟨k.1, by omega⟩
      simpa [Δ, Δ_full, k.2] using hk
    exact hsum
  obtain ⟨x₀, hx₀U, hx₀_ge⟩ := ht_tail
  have hx₀_lt : (e.1.symm x₀).1 < r := by
    rw [hU_eq] at hx₀U; exact (Finset.mem_filter.mp hx₀U).2
  have htx₀_le : t x₀ ≤ (r : ℝ) * u i *
      (T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) r /
        weightSum (Fintype.card P) T u) := by
    change toU (Fintype.card P) Δ (e.1.symm x₀) ≤ _
    rw [htoU_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    calc ∑ k ∈ Finset.range ((e.1.symm x₀).1 + 1),
            T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) k
        ≤ ∑ k ∈ Finset.range r, T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun k hk _ ↦ (hw_pos k (by have := Finset.mem_range.mp hk; omega)).le)
      _ ≤ ∑ _k ∈ Finset.range r,
            (u i * T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) r) :=
          Finset.sum_le_sum fun k hk ↦ hw_le k (Finset.mem_range.mp hk)
      _ = (r : ℝ) * u i * T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) r := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Split into `r = Fintype.card P` (`U = univ`) vs `r < Fintype.card P`
  by_cases hrn : r = Fintype.card P
  · have hδ_eq : (1 / 2 : ℝ) ≤ upperDelta U t := by
      have h := upperDeltaOut_ge_of_le U (fun v ↦ t v.1) le_rfl fun v ↦ by
        exfalso
        have hv : v.1 ∈ Finset.univ.filter fun x : P ↦ (e.1.symm x).1 < r := by simp; omega
        exact v.2 (hU_eq.symm ▸ hv)
      simpa [upperDelta] using h
    have hw_div_le : T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) r /
        weightSum (Fintype.card P) T u ≤ 1 := by
      rw [div_le_one hS_pos]
      exact Finset.single_le_sum
        (fun k hk ↦ (hw_pos k (Finset.mem_range.mp hk)).le)
        (Finset.mem_range.mpr hr_lt)
    have h1 : (1 / 2 : ℝ) ≤ (r : ℝ) * u i := by
      calc (1 / 2 : ℝ) ≤ upperDelta U t := hδ_eq
        _ ≤ t x₀ := hx₀_ge
        _ ≤ (r : ℝ) * u i * (T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) r /
            weightSum (Fintype.card P) T u) := htx₀_le
        _ ≤ (r : ℝ) * u i * 1 := mul_le_mul_of_nonneg_left hw_div_le
            (mul_nonneg (Nat.cast_nonneg r) (hu i).1.le)
        _ = (r : ℝ) * u i := mul_one _
    rw [hU_card, div_le_iff₀ (by positivity)]
    linarith
  · have hr_lt_n : r < Fintype.card P := by omega
    let v₀ : P := e.1 ⟨r, hr_lt_n⟩
    have hv₀_not : v₀ ∉ U := by
      rw [hU_eq]; simp [v₀]
    have htv₀_le1 : t v₀ ≤ 1 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 v₀ |>.2.le
    have htv₀_min : ∀ v : {x : P // x ∉ U}, t v₀ ≤ t v.1 := fun v ↦ by
      have hv_ge : r ≤ (e.1.symm v.1).1 := by
        by_contra hlt
        have hv : v.1 ∈ Finset.univ.filter fun x : P ↦ (e.1.symm x).1 < r := by simp; omega
        exact v.2 (hU_eq.symm ▸ hv)
      change toU (Fintype.card P) Δ (e.1.symm v₀) ≤ toU (Fintype.card P) Δ (e.1.symm v.1)
      rw [htoU_eq, htoU_eq]
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_)
        (fun k hk _ ↦ (hw_pos k (by have := Finset.mem_range.mp hk; have := (e.1.symm v.1).2; omega)).le)
      simp only [v₀, Equiv.symm_apply_apply]
      omega
    have hδ_ge : (1 / 2 : ℝ) * t v₀ ≤ upperDelta U t :=
      upperDeltaOut_ge_of_le U (fun v ↦ t v.1) htv₀_le1 htv₀_min
    have hw_le_tv₀ : T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) r /
        weightSum (Fintype.card P) T u ≤ t v₀ := by
      change _ ≤ toU (Fintype.card P) Δ (e.1.symm v₀)
      rw [htoU_eq]
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      refine Finset.single_le_sum
        (fun k hk ↦ (hw_pos k (by have := Finset.mem_range.mp hk; have := (e.1.symm v₀).2; omega)).le)
        ?_
      simp [v₀]
    have htv₀_pos : 0 < t v₀ := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 v₀ |>.1
    have h1 : (1 / 2 : ℝ) * t v₀ ≤ (r : ℝ) * u i * t v₀ := by
      calc (1 / 2 : ℝ) * t v₀ ≤ upperDelta U t := hδ_ge
        _ ≤ t x₀ := hx₀_ge
        _ ≤ (r : ℝ) * u i * (T.treeWeight (Nat.zero_lt_succ (Fintype.card P)) (extU T u) r /
            weightSum (Fintype.card P) T u) := htx₀_le
        _ ≤ (r : ℝ) * u i * t v₀ :=
            mul_le_mul_of_nonneg_left hw_le_tv₀ (mul_nonneg (Nat.cast_nonneg r) (hu i).1.le)
    have h2 : (1 / 2 : ℝ) ≤ (r : ℝ) * u i := le_of_mul_le_mul_right h1 htv₀_pos
    rw [hU_card, div_le_iff₀ (by positivity)]
    linarith

private def uniqueAtM {P : Type*} (U : Finset P) (m : P) (hmU : m ∈ U) :
    Unique {x : {x : P // x ∈ U} // x.1 = m} :=
  { default := ⟨⟨m, hmU⟩, rfl⟩
    uniq := fun x ↦ Subtype.ext (Subtype.ext x.2) }

/-- Coordinate-splitting measurable equivalence
`(P → ℝ) ≃ᵐ ({x : P // x ∉ U} → ℝ) × (ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ))`. -/
noncomputable def upperSplitEquiv {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : P) (hmU : m ∈ U) :
    (P → ℝ) ≃ᵐ ({x : P // x ∉ U} → ℝ) × (ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ)) :=
  letI := uniqueAtM U m hmU
  let e1 : (P → ℝ) ≃ᵐ ({x : P // x ∉ U} → ℝ) × ({x : P // ¬ x ∉ U} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P ↦ ℝ) (fun x : P ↦ x ∉ U)
  let eqU : {x : P // x ∈ U} ≃ {x : P // ¬ x ∉ U} :=
    { toFun := fun x ↦ ⟨x.1, not_not.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, not_not.mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : ({x : P // ¬ x ∉ U} → ℝ) ≃ᵐ ({x : P // x ∈ U} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eqU.symm
  let e3 : ({x : P // x ∈ U} → ℝ) ≃ᵐ
      ({x : {x : P // x ∈ U} // x.1 = m} → ℝ) × ({x : {x : P // x ∈ U} // ¬ x.1 = m} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {x : P // x ∈ U} ↦ ℝ) (fun x ↦ x.1 = m)
  let e4 : ({x : {x : P // x ∈ U} // x.1 = m} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.funUnique {x : {x : P // x ∈ U} // x.1 = m} ℝ
  let eqIn : {u : P // u ∈ U ∧ u ≠ m} ≃ {x : {x : P // x ∈ U} // ¬ x.1 = m} :=
    { toFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, u.2.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e5 : ({x : {x : P // x ∈ U} // ¬ x.1 = m} → ℝ) ≃ᵐ ({u : P // u ∈ U ∧ u ≠ m} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eqIn.symm
  e1.trans ((MeasurableEquiv.refl _).prodCongr ((e2.trans e3).trans (e4.prodCongr e5)))

lemma volume_preserving_upperSplitEquiv {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : P) (hmU : m ∈ U) :
    MeasurePreserving (upperSplitEquiv U m hmU) volume volume := by
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : P ↦ ℝ) (fun x : P ↦ x ∉ U)
  have h2 := measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ))
    ({ toFun := fun x : {x : P // x ∈ U} ↦ ⟨x.1, not_not.mpr x.2⟩
       invFun := fun x ↦ ⟨x.1, not_not.mp x.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } : {x : P // x ∈ U} ≃ {x : P // ¬ x ∉ U}).symm
  have h3 := volume_preserving_piEquivPiSubtypeProd (fun _ : {x : P // x ∈ U} ↦ ℝ) (fun x ↦ x.1 = m)
  have h4 : MeasurePreserving
      (fun f : {x : {x : P // x ∈ U} // x.1 = m} → ℝ ↦ f ⟨⟨m, hmU⟩, rfl⟩)
      volume volume := by
    let eqUnit : {x : {x : P // x ∈ U} // x.1 = m} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨⟨m, hmU⟩, rfl⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext x.2.symm)
        right_inv := fun _ ↦ rfl }
    exact (volume_preserving_funUnique Unit ℝ).comp
      (measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) eqUnit)
  have h5 := measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ))
    ({ toFun := fun u : {u : P // u ∈ U ∧ u ≠ m} ↦ ⟨⟨u.1, u.2.1⟩, u.2.2⟩
       invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } :
      {u : P // u ∈ U ∧ u ≠ m} ≃ {x : {x : P // x ∈ U} // ¬ x.1 = m}).symm
  have h := ((MeasurePreserving.id volume).prod ((h4.prod h5).comp (h3.comp h2))).comp h1
  exact h

/-- Reconstruct `t : P → ℝ` from `(t_out, r, t_in)`. -/
def upperCombine {P : Type*} [DecidableEq P] (U : Finset P) (m : P)
    (t_out : {x : P // x ∉ U} → ℝ) (r : ℝ) (t_in : {u : P // u ∈ U ∧ u ≠ m} → ℝ) : P → ℝ :=
  fun x ↦
    if hx : x ∈ U then
      if hxm : x = m then r else t_in ⟨x, hx, hxm⟩
    else t_out ⟨x, hx⟩

lemma upperSplitEquiv_apply_combine {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : P) (hmU : m ∈ U)
    (t_out : {x : P // x ∉ U} → ℝ) (r : ℝ) (t_in : {u : P // u ∈ U ∧ u ≠ m} → ℝ) :
    upperSplitEquiv U m hmU (upperCombine U m t_out r t_in) = (t_out, (r, t_in)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext v
    change upperCombine U m t_out r t_in v.1 = t_out v
    simp [upperCombine, v.2]
  · change upperCombine U m t_out r t_in m = r
    simp [upperCombine, hmU]
  · ext u
    change upperCombine U m t_out r t_in u.1 = t_in u
    simp [upperCombine, u.2.1, u.2.2]

lemma upperSplitEquiv_symm_eq {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : P) (hmU : m ∈ U)
    (t_out : {x : P // x ∉ U} → ℝ) (r : ℝ) (t_in : {u : P // u ∈ U ∧ u ≠ m} → ℝ) :
    (upperSplitEquiv U m hmU).symm (t_out, (r, t_in)) = upperCombine U m t_out r t_in :=
  (upperSplitEquiv U m hmU).symm_apply_eq.mpr
    (upperSplitEquiv_apply_combine U m hmU t_out r t_in).symm

/-- Remainder factor in the upper-wall blowup `t_m = r`, `t_u = r * s_u`. -/
noncomputable def upperRemFactor {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : P) (p₀ : ParamSpace P)
    (t_out : {x : P // x ∉ U} → ℝ) (s : {u : P // u ∈ U ∧ u ≠ m} → ℝ) (r : ℝ) : ℂ :=
  ((1 - r : ℝ) : ℂ) ^ (p₀.2.1 m - 1) *
    (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((1 - r * s u : ℝ) : ℂ) ^ (p₀.2.1 u.1 - 1)) *
    (∏ v : {x : P // x ∉ U},
      ((1 - r / t_out v : ℝ) : ℂ) ^ (p₀.2.2 m v.1 + p₀.2.2 v.1 m) *
      ∏ u : {u : P // u ∈ U ∧ u ≠ m},
        ((1 - r * s u / t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1))

/-- Exact algebraic factorization of the complex Selberg–Beta kernel under the upper-wall blowup. -/
lemma kernel_upper_blowup {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P)
    (m : P) (hmU : m ∈ U) (p₀ : ParamSpace P)
    (h0 : wallFunctional (Wall.upper U hU) p₀ = 0)
    {ε : ℝ} (hε : 0 < ε)
    {t_out : {x : P // x ∉ U} → ℝ} (ht_out : t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U})
    {s : {u : P // u ∈ U ∧ u ≠ m} → ℝ} (hs : s ∈ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m})
    {r : ℝ} (hr0 : 0 < r) (hrδ : r < upperDeltaOut U t_out) :
    ((r ^ Fintype.card {u : P // u ∈ U ∧ u ≠ m} : ℝ) : ℂ) *
      posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U)
        (upperCombine U m t_out r (r • s)) =
      posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out *
      posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s *
      (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
      (r : ℂ) ^ ((ε : ℂ) - 1) *
      upperRemFactor U m p₀ t_out s r := by
  set t := upperCombine U m t_out r (r • s)
  have htv_pos : ∀ v : {x : P // x ∉ U}, 0 < t_out v := fun v ↦
    (MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v |>.1
  have hsu_Ioo : ∀ u : {u : P // u ∈ U ∧ u ≠ m}, 0 < s u ∧ s u < 1 := fun u ↦
    (MultipleZeta.mem_orderPolytope_iff.mp hs).1 u
  have hr_lt_tv : ∀ v : {x : P // x ∉ U}, r < t_out v := fun v ↦ by
    have h1 := upperDeltaOut_le_half_coord U t_out v
    linarith [htv_pos v]
  have hrsu_lt_tv : ∀ (u : {u : P // u ∈ U ∧ u ≠ m}) (v : {x : P // x ∉ U}), r * s u < t_out v :=
    fun u v ↦ by
      have h1 : r * s u < r := by nlinarith [(hsu_Ioo u).2]
      linarith [hr_lt_tv v]
  have hcpow_mul_pos : ∀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ),
      ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := fun hx hy z ↦ by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hy.le]
  have hcpow_add_r : ∀ z₁ z₂ : ℂ, (r : ℂ) ^ (z₁ + z₂) = (r : ℂ) ^ z₁ * (r : ℂ) ^ z₂ :=
    fun z₁ z₂ ↦ Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr0.ne')
  -- Evaluate `t` on each of the three pieces
  have ht_out_eq : ∀ v : {x : P // x ∉ U}, t v.1 = t_out v := fun v ↦ by
    simp [t, upperCombine, v.2]
  have ht_m_eq : t m = r := by simp [t, upperCombine, hmU]
  have ht_in_eq : ∀ u : {u : P // u ∈ U ∧ u ≠ m}, t u.1 = r * s u := fun u ↦ by
    simp [t, upperCombine, u.2.1, u.2.2]
  -- Card of `Pin m` is `U.card - 1`
  have hcard_in : (Fintype.card {u : P // u ∈ U ∧ u ≠ m} : ℂ) = (U.card : ℂ) - 1 := by
    have hnat : Fintype.card {u : P // u ∈ U ∧ u ≠ m} + 1 = U.card := by
      have h1 : Fintype.card {u : P // u ∈ U ∧ u ≠ m} = (U.erase m).card := by
        rw [← Finset.card_attach]
        refine Finset.card_bij (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2.2, u.2.1⟩⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun u₁ _ u₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x // x ∈ U.erase m} → P) h))
          (fun x _ ↦ ⟨⟨x.1, (Finset.mem_erase.mp x.2).2, (Finset.mem_erase.mp x.2).1⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩)
      rw [h1, Finset.card_erase_add_one hmU]
    have hcast : ((Fintype.card {u : P // u ∈ U ∧ u ≠ m} : ℂ) + 1) = (U.card : ℂ) := by
      exact_mod_cast hnat
    linear_combination hcast
  -- Express `r ^ card(Pin m)` as `(r : ℂ) ^ (card(Pin m) : ℂ)`
  have hjac : ((r ^ Fintype.card {u : P // u ∈ U ∧ u ≠ m} : ℝ) : ℂ) =
      (r : ℂ) ^ ((U.card : ℂ) - 1) := by
    rw [← hcard_in, Complex.ofReal_pow, Complex.cpow_natCast]
  -- Unfold `posetSelbergKernelℂ` and split products over `P` into `Pout`, `{m}`, `Pin m`
  unfold posetSelbergKernelℂ upperOuterParam upperInnerParam upperRemFactor
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, upperTransverseDir, mul_zero, add_zero]
  -- 1. Single-variable product over `x : P`
  let embOut : {x : P // x ∉ U} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  let embIn : {u : P // u ∈ U ∧ u ≠ m} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  have huniv_part : (Finset.univ : Finset P) =
      insert m (Finset.univ.map embIn) ∪ Finset.univ.map embOut := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_map,
      true_and, true_iff, embIn, embOut, Function.Embedding.coeFn_mk]
    by_cases hxU : x ∈ U
    · by_cases hxm : x = m
      · exact Or.inl (Or.inl hxm)
      · exact Or.inl (Or.inr ⟨⟨x, hxU, hxm⟩, rfl⟩)
    · exact Or.inr ⟨⟨x, hxU⟩, rfl⟩
  have hdisj_in_out : Disjoint (insert m (Finset.univ.map embIn)) (Finset.univ.map embOut) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx2 with ⟨v, _, rfl⟩
    rcases Finset.mem_insert.mp hx1 with rfl | hx1'
    · exact v.2 hmU
    · rcases Finset.mem_map.mp hx1' with ⟨u, _, hu⟩
      have hvU : v.1 ∈ U := by have := u.2.1; rwa [show u.1 = v.1 from hu] at this
      exact v.2 hvU
  have hm_not_in : m ∉ Finset.univ.map embIn := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨u, _, hu⟩
    exact u.2.2 hu
  have hprod1 : ∏ x : P, (((t x : ℝ) : ℂ) ^ (p₀.1 x + (ε : ℂ) * (if x ∈ U then (U.card : ℂ)⁻¹ else 0) - 1) *
      ((1 - t x : ℝ) : ℂ) ^ (p₀.2.1 x - 1)) =
      ((r : ℂ) ^ (p₀.1 m + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1) * ((1 - r : ℝ) : ℂ) ^ (p₀.2.1 m - 1)) *
      (∏ u : {u : P // u ∈ U ∧ u ≠ m},
        ((r : ℂ) ^ (p₀.1 u.1 + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1) *
         ((s u : ℝ) : ℂ) ^ (p₀.1 u.1 - 1) *
         ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹) *
         ((1 - r * s u : ℝ) : ℂ) ^ (p₀.2.1 u.1 - 1))) *
      (∏ v : {x : P // x ∉ U},
        ((t_out v : ℝ) : ℂ) ^ (p₀.1 v.1 - 1) * ((1 - t_out v : ℝ) : ℂ) ^ (p₀.2.1 v.1 - 1)) := by
    conv_lhs => rw [huniv_part]
    rw [Finset.prod_union hdisj_in_out, Finset.prod_insert hm_not_in,
      Finset.prod_map, Finset.prod_map]
    congr 1
    · congr 1
      · simp [ht_m_eq, hmU]
      · refine Finset.prod_congr rfl fun u _ ↦ ?_
        simp only [embIn, Function.Embedding.coeFn_mk, ht_in_eq, u.2.1, ↓reduceIte]
        rw [hcpow_mul_pos hr0 (hsu_Ioo u).1,
          show p₀.1 u.1 + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1 =
            (p₀.1 u.1 - 1) + (ε : ℂ) * (U.card : ℂ)⁻¹ by ring,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hsu_Ioo u).1.ne')]
        ring
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [embOut, ht_out_eq, v.2]
  -- 2. Pairwise product over `pq ∈ univ.offDiag`
  -- Split `univ = U ∪ (univ.map embOut)`
  have hU_eq_ins : U = insert m (Finset.univ.map embIn) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, embIn,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr ⟨⟨x, hx, hxm⟩, rfl⟩
    · rintro (rfl | ⟨u, rfl⟩)
      · exact hmU
      · exact u.2.1
  have hdisj_U_out : Disjoint U (Finset.univ.map embOut) := by
    rw [Finset.disjoint_left]
    intro x hxU hx2
    rcases Finset.mem_map.mp hx2 with ⟨v, _, rfl⟩
    exact v.2 hxU
  have hoffU : U.offDiag = (Finset.univ.map embIn).offDiag ∪
      (({m} : Finset P) ×ˢ Finset.univ.map embIn) ∪
      (Finset.univ.map embIn ×ˢ ({m} : Finset P)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_map, Finset.mem_univ, true_and, embIn, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      by_cases hxm : x = m
      · subst hxm
        exact Or.inl (Or.inr ⟨rfl, ⟨y, hy, hxy.symm⟩, rfl⟩)
      · by_cases hym : y = m
        · subst hym
          exact Or.inr ⟨⟨⟨x, hx, hxm⟩, rfl⟩, rfl⟩
        · exact Or.inl (Or.inl ⟨⟨⟨x, hx, hxm⟩, rfl⟩, ⟨⟨y, hy, hym⟩, rfl⟩, hxy⟩)
    · rintro ((⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩, hxy⟩ | ⟨rfl, ⟨u, rfl⟩⟩) | ⟨⟨u, rfl⟩, rfl⟩)
      · exact ⟨u₁.2.1, u₂.2.1, hxy⟩
      · exact ⟨hmU, u.2.1, u.2.2.symm⟩
      · exact ⟨u.2.1, hmU, u.2.2⟩
  have hprod2 : ∏ pq ∈ (Finset.univ : Finset P).offDiag,
      ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1 pq.2) =
      (∏ pq ∈ (Finset.univ : Finset {x : P // x ∉ U}).offDiag,
        ((|t_out pq.1 - t_out pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1)) *
      (∏ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag,
        ((r : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1) *
         ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1))) *
      (∏ u : {u : P // u ∈ U ∧ u ≠ m},
        ((r : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1) *
         ((1 - s u : ℝ) : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1))) *
      (∏ v : {x : P // x ∉ U},
        ((t_out v : ℝ) : ℂ) ^ (∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u)) *
        ((1 - r / t_out v : ℝ) : ℂ) ^ (p₀.2.2 m v.1 + p₀.2.2 v.1 m) *
        ∏ u : {u : P // u ∈ U ∧ u ≠ m},
          ((1 - r * s u / t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1)) := by
    have huniv2 : (Finset.univ : Finset P) = U ∪ Finset.univ.map embOut := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff,
        embOut, Function.Embedding.coeFn_mk]
      by_cases hx : x ∈ U
      · exact Or.inl hx
      · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
    conv_lhs => rw [huniv2, Finset.offDiag_union hdisj_U_out]
    rw [Finset.prod_union, Finset.prod_union, Finset.prod_union]
    · -- A: `(univ.map embOut).offDiag`
      have hA : ∏ pq ∈ (Finset.univ.map embOut).offDiag,
          ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1 pq.2) =
          ∏ pq ∈ (Finset.univ : Finset {x : P // x ∉ U}).offDiag,
            ((|t_out pq.1 - t_out pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1) := by
        rw [prod_offDiag_map Finset.univ embOut (fun x y ↦ ((|t x - t y| : ℝ) : ℂ) ^ (p₀.2.2 x y))]
        refine Finset.prod_congr rfl fun pq _ ↦ by simp [embOut, ht_out_eq]
      -- B: `U.offDiag` split into `(univ.map embIn).offDiag`, `{m} ×ˢ ...`, `... ×ˢ {m}`
      have hB : ∏ pq ∈ U.offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1 pq.2) =
          (∏ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag,
            ((r : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1) *
             ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1))) *
          (∏ u : {u : P // u ∈ U ∧ u ≠ m},
            ((r : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1) *
             ((1 - s u : ℝ) : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1))) := by
        rw [hoffU, Finset.prod_union, Finset.prod_union]
        · have hB1 : ∏ pq ∈ (Finset.univ.map embIn).offDiag,
              ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1 pq.2) =
              ∏ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag,
                ((r : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1) *
                 ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1)) := by
            rw [prod_offDiag_map Finset.univ embIn (fun x y ↦ ((|t x - t y| : ℝ) : ℂ) ^ (p₀.2.2 x y))]
            refine Finset.prod_congr rfl fun pq _ ↦ ?_
            simp only [embIn, Function.Embedding.coeFn_mk, ht_in_eq]
            have habs : |r * s pq.1 - r * s pq.2| = r * |s pq.1 - s pq.2| := by
              rw [← mul_sub, abs_mul, abs_of_pos hr0]
            rw [habs, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr0.le (abs_nonneg _)]
          have hB2 : ∏ pq ∈ ({m} : Finset P) ×ˢ Finset.univ.map embIn,
              ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1 pq.2) =
              ∏ u : {u : P // u ∈ U ∧ u ≠ m},
                ((r : ℂ) ^ (p₀.2.2 m u.1) * ((1 - s u : ℝ) : ℂ) ^ (p₀.2.2 m u.1)) := by
            rw [Finset.prod_product, Finset.prod_singleton, Finset.prod_map]
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            simp only [embIn, Function.Embedding.coeFn_mk, ht_m_eq, ht_in_eq]
            have habs : |r - r * s u| = r * (1 - s u) := by
              rw [show r - r * s u = r * (1 - s u) by ring,
                abs_of_pos (mul_pos hr0 (sub_pos.mpr (hsu_Ioo u).2))]
            rw [habs, hcpow_mul_pos hr0 (sub_pos.mpr (hsu_Ioo u).2)]
          have hB3 : ∏ pq ∈ Finset.univ.map embIn ×ˢ ({m} : Finset P),
              ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1 pq.2) =
              ∏ u : {u : P // u ∈ U ∧ u ≠ m},
                ((r : ℂ) ^ (p₀.2.2 u.1 m) * ((1 - s u : ℝ) : ℂ) ^ (p₀.2.2 u.1 m)) := by
            rw [Finset.prod_product, Finset.prod_map]
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            simp only [Finset.prod_singleton, embIn, Function.Embedding.coeFn_mk, ht_m_eq, ht_in_eq]
            have habs : |r * s u - r| = r * (1 - s u) := by
              rw [abs_sub_comm, show r - r * s u = r * (1 - s u) by ring,
                abs_of_pos (mul_pos hr0 (sub_pos.mpr (hsu_Ioo u).2))]
            rw [habs, hcpow_mul_pos hr0 (sub_pos.mpr (hsu_Ioo u).2)]
          rw [hB1, hB2, hB3, mul_assoc]
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          rw [hcpow_add_r, Complex.cpow_add _ _
            (Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hsu_Ioo u).2).ne')]
          ring
        · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦
            hm_not_in ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).1) ▸
              (Finset.mem_offDiag.mp h1).1)
        · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦ by
            rcases Finset.mem_union.mp h1 with h1a | h1b
            · exact hm_not_in ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).2) ▸
                (Finset.mem_offDiag.mp h1a).2.1)
            · exact hm_not_in ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).2) ▸
                (Finset.mem_product.mp h1b).2)
      -- C: cross terms `(U ×ˢ out)` and `(out ×ˢ U)`
      have hC : (∏ pq ∈ U ×ˢ Finset.univ.map embOut, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1 pq.2)) *
          (∏ pq ∈ Finset.univ.map embOut ×ˢ U, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1 pq.2)) =
          ∏ v : {x : P // x ∉ U},
            ((t_out v : ℝ) : ℂ) ^ (∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u)) *
            ((1 - r / t_out v : ℝ) : ℂ) ^ (p₀.2.2 m v.1 + p₀.2.2 v.1 m) *
            ∏ u : {u : P // u ∈ U ∧ u ≠ m},
              ((1 - r * s u / t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1) := by
        rw [Finset.prod_product_right, Finset.prod_map, Finset.prod_product, Finset.prod_map,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp only [embOut, Function.Embedding.coeFn_mk]
        rw [← Finset.prod_mul_distrib]
        have hsum_tv : ((t_out v : ℝ) : ℂ) ^ (∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u)) =
            ∏ u ∈ U, ((t_out v : ℝ) : ℂ) ^ (p₀.2.2 u v.1 + p₀.2.2 v.1 u) := by
          have hadd : ∀ S : Finset P, ((t_out v : ℝ) : ℂ) ^ (∑ u ∈ S, (p₀.2.2 u v.1 + p₀.2.2 v.1 u)) =
              ∏ u ∈ S, ((t_out v : ℝ) : ℂ) ^ (p₀.2.2 u v.1 + p₀.2.2 v.1 u) := fun S ↦ by
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ih =>
              rw [Finset.sum_insert ha, Finset.prod_insert ha,
                Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (htv_pos v).ne'), ih]
          exact hadd U
        have hprod_U : ∀ f : P → ℂ, ∏ u ∈ U, f u =
            f m * ∏ u : {u : P // u ∈ U ∧ u ≠ m}, f u.1 := fun f ↦ by
          conv_lhs => rw [hU_eq_ins]
          rw [Finset.prod_insert hm_not_in, Finset.prod_map]
          rfl
        rw [hsum_tv, hprod_U, hprod_U]
        have hstep : ∀ (x : P) (hx : t x < t_out v),
            ((|t x - t_out v| : ℝ) : ℂ) ^ (p₀.2.2 x v.1) *
            ((|t_out v - t x| : ℝ) : ℂ) ^ (p₀.2.2 v.1 x) =
            ((t_out v : ℝ) : ℂ) ^ (p₀.2.2 x v.1 + p₀.2.2 v.1 x) *
            ((1 - t x / t_out v : ℝ) : ℂ) ^ (p₀.2.2 x v.1 + p₀.2.2 v.1 x) := fun x hx ↦ by
          have hpos1 : 0 < 1 - t x / t_out v := sub_pos.mpr ((div_lt_one (htv_pos v)).mpr hx)
          have habs : |t x - t_out v| = t_out v * (1 - t x / t_out v) := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx)]
            field_simp [(htv_pos v).ne']
          rw [abs_sub_comm (t_out v), habs,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (mul_pos (htv_pos v) hpos1).ne'),
            hcpow_mul_pos (htv_pos v) hpos1]
        have hm_step := hstep m (by rw [ht_m_eq]; exact hr_lt_tv v)
        rw [ht_m_eq] at hm_step
        rw [ht_out_eq v, ht_m_eq, hm_step]
        have hin_step : ∏ u : {u : P // u ∈ U ∧ u ≠ m},
            (((|t u.1 - t_out v| : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1) *
             ((|t_out v - t u.1| : ℝ) : ℂ) ^ (p₀.2.2 v.1 u.1)) =
            (∏ u : {u : P // u ∈ U ∧ u ≠ m},
              ((t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1)) *
            (∏ u : {u : P // u ∈ U ∧ u ≠ m},
              ((1 - r * s u / t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          have h1 := hstep u.1 (by rw [ht_in_eq]; exact hrsu_lt_tv u v)
          simpa only [ht_in_eq] using h1
        rw [hin_step]
        ring
      rw [hA, hB, mul_assoc, hC]
      ring
    · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦
        Finset.disjoint_left.mp hdisj_U_out (Finset.mem_offDiag.mp h1).1 (Finset.mem_offDiag.mp h2).1
    · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦ by
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · exact Finset.disjoint_left.mp hdisj_U_out (Finset.mem_offDiag.mp h1a).2.1
            (Finset.mem_product.mp h2).2
        · exact Finset.disjoint_left.mp hdisj_U_out (Finset.mem_product.mp h2).1
            (Finset.mem_offDiag.mp h1b).1
    · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦ by
        rcases Finset.mem_union.mp h1 with h12 | h1c
        · rcases Finset.mem_union.mp h12 with h1a | h1b
          · exact Finset.disjoint_left.mp hdisj_U_out (Finset.mem_offDiag.mp h1a).1
              (Finset.mem_product.mp h2).1
          · exact Finset.disjoint_left.mp hdisj_U_out (Finset.mem_product.mp h2).2
              (Finset.mem_offDiag.mp h1b).2.1
        · exact Finset.disjoint_left.mp hdisj_U_out (Finset.mem_product.mp h1c).1
            (Finset.mem_product.mp h2).1
  -- 3. Collect all powers of `r` and use `L_U^up(p₀) = 0`!
  have hr_total : (r : ℂ) ^ ((U.card : ℂ) - 1) *
      (r : ℂ) ^ (p₀.1 m + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1) *
      (∏ u : {u : P // u ∈ U ∧ u ≠ m}, (r : ℂ) ^ (p₀.1 u.1 + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1)) *
      (∏ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag, (r : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1)) *
      (∏ u : {u : P // u ∈ U ∧ u ≠ m}, (r : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1)) =
      (r : ℂ) ^ ((ε : ℂ) - 1) := by
    rw [← cpow_sum_of_pos hr0, ← cpow_sum_of_pos hr0, ← cpow_sum_of_pos hr0,
      ← hcpow_add_r, ← hcpow_add_r, ← hcpow_add_r, ← hcpow_add_r]
    congr 1
    -- Sum of exponents equals `L_U^up(p₀) + ε - 1 = ε - 1`
    have hL0 : ∑ x ∈ U, p₀.1 x + ∑ pq ∈ U.offDiag, p₀.2.2 pq.1 pq.2 = 0 := by
      simpa [wallFunctional, upperFunctional] using h0
    have hsum_a : ∑ x ∈ U, p₀.1 x = p₀.1 m + ∑ u : {u : P // u ∈ U ∧ u ≠ m}, p₀.1 u.1 := by
      conv_lhs => rw [hU_eq_ins, Finset.sum_insert hm_not_in, Finset.sum_map]
      rfl
    have hsum_c : ∑ pq ∈ U.offDiag, p₀.2.2 pq.1 pq.2 =
        ∑ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag, p₀.2.2 pq.1.1 pq.2.1 +
        ∑ u : {u : P // u ∈ U ∧ u ≠ m}, (p₀.2.2 u.1 m + p₀.2.2 m u.1) := by
      rw [hoffU, Finset.sum_union, Finset.sum_union, sum_offDiag_map Finset.univ embIn,
        Finset.sum_product, Finset.sum_singleton, Finset.sum_map,
        Finset.sum_product, Finset.sum_map]
      · simp only [Finset.sum_singleton, embIn, Function.Embedding.coeFn_mk,
          Finset.sum_add_distrib]
        ring
      · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦
          hm_not_in ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).1) ▸
            (Finset.mem_offDiag.mp h1).1)
      · exact Finset.disjoint_left.mpr fun pq h1 h2 ↦ by
          rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact hm_not_in ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).2) ▸
              (Finset.mem_offDiag.mp h1a).2.1)
          · exact hm_not_in ((Finset.mem_singleton.mp (Finset.mem_product.mp h2).2) ▸
              (Finset.mem_product.mp h1b).2)
    have hsum_eps : (ε : ℂ) * (U.card : ℂ)⁻¹ +
        ∑ _u : {u : P // u ∈ U ∧ u ≠ m}, ((ε : ℂ) * (U.card : ℂ)⁻¹) = (ε : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_in]
      have hne : (U.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hU).2.1.card_pos.ne'
      have h1 : (ε : ℂ) * (U.card : ℂ)⁻¹ + ((U.card : ℂ) - 1) * ((ε : ℂ) * (U.card : ℂ)⁻¹) =
          (ε : ℂ) * ((U.card : ℂ) * (U.card : ℂ)⁻¹) := by ring
      rw [h1, mul_inv_cancel₀ hne, mul_one]
    have hsum_one : ∑ _u : {u : P // u ∈ U ∧ u ≠ m}, (1 : ℂ) = (U.card : ℂ) - 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_in]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_c ⊢
    rw [hsum_one]
    linear_combination hL0 - hsum_a - hsum_c + hsum_eps
  -- 4. Assemble everything!
  rw [hjac, hprod1, hprod2]
  -- Split products of products
  simp only [Finset.prod_mul_distrib]
  -- Combine `(t_out v)^{a(v)-1}` with `(t_out v)^{∑ c}` on the RHS
  have houter_t : (∏ v : {x : P // x ∉ U},
      ((t_out v : ℝ) : ℂ) ^ (p₀.1 v.1 + ∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u) - 1)) =
      (∏ v : {x : P // x ∉ U}, ((t_out v : ℝ) : ℂ) ^ (p₀.1 v.1 - 1)) *
      (∏ v : {x : P // x ∉ U},
        ((t_out v : ℝ) : ℂ) ^ (∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [show p₀.1 v.1 + ∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u) - 1 =
      (p₀.1 v.1 - 1) + ∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (htv_pos v).ne')]
  have hinner_b : (∏ u : {u : P // u ∈ U ∧ u ≠ m},
      ((1 - s u : ℝ) : ℂ) ^ (1 + p₀.2.2 u.1 m + p₀.2.2 m u.1 - 1)) =
      ∏ u : {u : P // u ∈ U ∧ u ≠ m},
        ((1 - s u : ℝ) : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1) := by
    refine Finset.prod_congr rfl fun u _ ↦ by ring_nf
  rw [houter_t, hinner_b]
  -- Now just match the `r` powers via `hr_total` and commute the remaining factors!
  calc (r : ℂ) ^ ((U.card : ℂ) - 1) *
        (((r : ℂ) ^ (p₀.1 m + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1) *
          ((1 - r : ℝ) : ℂ) ^ (p₀.2.1 m - 1)) *
         ((∏ u : {u : P // u ∈ U ∧ u ≠ m}, (r : ℂ) ^ (p₀.1 u.1 + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1)) *
          (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ (p₀.1 u.1 - 1)) *
          (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
          (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((1 - r * s u : ℝ) : ℂ) ^ (p₀.2.1 u.1 - 1))) *
         ((∏ v : {x : P // x ∉ U}, ((t_out v : ℝ) : ℂ) ^ (p₀.1 v.1 - 1)) *
          (∏ v : {x : P // x ∉ U}, ((1 - t_out v : ℝ) : ℂ) ^ (p₀.2.1 v.1 - 1))) *
        ((∏ pq ∈ (Finset.univ : Finset {x : P // x ∉ U}).offDiag,
            ((|t_out pq.1 - t_out pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1)) *
         ((∏ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag,
             (r : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1)) *
          (∏ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag,
             ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1))) *
         ((∏ u : {u : P // u ∈ U ∧ u ≠ m}, (r : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1)) *
          (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((1 - s u : ℝ) : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1))) *
         ((∏ v : {x : P // x ∉ U},
             ((t_out v : ℝ) : ℂ) ^ (∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u))) *
          (∏ v : {x : P // x ∉ U}, ((1 - r / t_out v : ℝ) : ℂ) ^ (p₀.2.2 m v.1 + p₀.2.2 v.1 m)) *
          (∏ v : {x : P // x ∉ U}, ∏ u : {u : P // u ∈ U ∧ u ≠ m},
             ((1 - r * s u / t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1)))))
      = ((r : ℂ) ^ ((U.card : ℂ) - 1) *
         (r : ℂ) ^ (p₀.1 m + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1) *
         (∏ u : {u : P // u ∈ U ∧ u ≠ m}, (r : ℂ) ^ (p₀.1 u.1 + (ε : ℂ) * (U.card : ℂ)⁻¹ - 1)) *
         (∏ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag,
            (r : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1)) *
         (∏ u : {u : P // u ∈ U ∧ u ≠ m}, (r : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1))) *
        (((∏ v : {x : P // x ∉ U}, ((t_out v : ℝ) : ℂ) ^ (p₀.1 v.1 - 1)) *
          (∏ v : {x : P // x ∉ U},
             ((t_out v : ℝ) : ℂ) ^ (∑ u ∈ U, (p₀.2.2 u v.1 + p₀.2.2 v.1 u))) *
          (∏ v : {x : P // x ∉ U}, ((1 - t_out v : ℝ) : ℂ) ^ (p₀.2.1 v.1 - 1)) *
          (∏ pq ∈ (Finset.univ : Finset {x : P // x ∉ U}).offDiag,
             ((|t_out pq.1 - t_out pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1))) *
         ((∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ (p₀.1 u.1 - 1)) *
          (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((1 - s u : ℝ) : ℂ) ^ (p₀.2.2 u.1 m + p₀.2.2 m u.1)) *
          (∏ pq ∈ (Finset.univ : Finset {u : P // u ∈ U ∧ u ≠ m}).offDiag,
             ((|s pq.1 - s pq.2| : ℝ) : ℂ) ^ (p₀.2.2 pq.1.1 pq.2.1))) *
         (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
         (((1 - r : ℝ) : ℂ) ^ (p₀.2.1 m - 1) *
          (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((1 - r * s u : ℝ) : ℂ) ^ (p₀.2.1 u.1 - 1)) *
          ((∏ v : {x : P // x ∉ U}, ((1 - r / t_out v : ℝ) : ℂ) ^ (p₀.2.2 m v.1 + p₀.2.2 v.1 m)) *
           (∏ v : {x : P // x ∉ U}, ∏ u : {u : P // u ∈ U ∧ u ≠ m},
              ((1 - r * s u / t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1))))) := by ring
    _ = _ := by rw [hr_total]; ring

/-- Uniform bound for `‖(x : ℂ) ^ z‖` when `1/2 ≤ x ≤ 1`. -/
private lemma norm_cpow_le_of_mem_Icc_half_one {x : ℝ} (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x ≤ 1)
    (z : ℂ) : ‖((x : ℝ) : ℂ) ^ z‖ ≤ max 1 ((1 / 2 : ℝ) ^ z.re) := by
  have hxpos : 0 < x := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
  by_cases hre : 0 ≤ z.re
  · exact le_trans (Real.rpow_le_one hxpos.le hx2 hre) (le_max_left _ _)
  · push_neg at hre
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hx1 hre.le) (le_max_right _ _)

/-- 1D Mellin residue limit: if `f : ℝ → ℂ` is continuous on `[0, δ)` and bounded by `M` on `(0, δ)`,
then `ε * ∫ r in Ioo 0 δ, r^(ε - 1) * f r → f 0` as `ε → 0⁺`. -/
lemma eps_mul_integral_rpow_mul_tendsto {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {f : ℝ → ℂ} (hcont : ContinuousOn f (Ico 0 δ))
    (hbound : ∀ r ∈ Ioo 0 δ, ‖f r‖ ≤ M) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) * ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * f r)
      (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont0 : ContinuousWithinAt f (Ico 0 δ) 0 := hcont 0 ⟨le_rfl, hδ⟩
  rw [Metric.continuousWithinAt_iff] at hcont0
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := hcont0 (η / 4) (by linarith)
  let ρ : ℝ := min (δ / 2) (ρ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ_lt_δ : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_lt_ρ₀ : ρ < ρ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- As `ε → 0⁺`, `δ^ε → 1` and `ρ^ε → 1`
  have hδ_lim : Tendsto (fun ε : ℝ ↦ δ ^ ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : ContinuousAt (fun ε : ℝ ↦ δ ^ ε) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl hδ.ne')
    simpa [Real.rpow_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hρ_lim : Tendsto (fun ε : ℝ ↦ ρ ^ ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : ContinuousAt (fun ε : ℝ ↦ ρ ^ ε) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl hρ_pos.ne')
    simpa [Real.rpow_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  have h1_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖f 0‖ * |δ ^ ε - 1| < η / 4 := by
    have h : Tendsto (fun ε : ℝ ↦ ‖f 0‖ * |δ ^ ε - 1|) (𝓝[>] (0 : ℝ)) (𝓝 (‖f 0‖ * |1 - 1|)) :=
      tendsto_const_nhds.mul ((hδ_lim.sub tendsto_const_nhds).abs)
    simp only [sub_self, abs_zero, mul_zero] at h
    exact h.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 4))
  have h2_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (M + ‖f 0‖) * (δ ^ ε - ρ ^ ε) < η / 4 := by
    have h : Tendsto (fun ε : ℝ ↦ (M + ‖f 0‖) * (δ ^ ε - ρ ^ ε)) (𝓝[>] (0 : ℝ))
        (𝓝 ((M + ‖f 0‖) * (1 - 1))) :=
      tendsto_const_nhds.mul (hδ_lim.sub hρ_lim)
    simp only [sub_self, mul_zero] at h
    exact h.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 4))
  have h3_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ ^ ε < 2 :=
    hρ_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [self_mem_nhdsWithin, h1_ev, h2_ev, h3_ev] with ε hε h1 h2 h3
  have hε_pos : 0 < ε := hε
  have hint_rpow : IntegrableOn (fun r : ℝ ↦ ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1)) (Ioo 0 δ) volume := by
    refine Integrable.mono' (g := fun r : ℝ ↦ r ^ (ε - 1)) ?_ ?_ ?_
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1) |>.1
        |>.mono_set Ioo_subset_Ioc_self
    · exact (ContinuousOn.aestronglyMeasurable
        (fun r hr ↦ ContinuousAt.continuousWithinAt <|
          Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hr.1.ne'))
        measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr.1]
      simp
  have hint_diff : IntegrableOn
      (fun r : ℝ ↦ ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) (Ioo 0 δ) volume := by
    refine Integrable.mono' (g := fun r : ℝ ↦ (M + ‖f 0‖) * r ^ (ε - 1)) ?_ ?_ ?_
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1) |>.1
        |>.mono_set Ioo_subset_Ioc_self).const_mul _
    · exact (ContinuousOn.aestronglyMeasurable
        (fun (r : ℝ) (hr : r ∈ Ioo 0 δ) ↦ ContinuousAt.continuousWithinAt <|
          Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hr.1.ne'))
        measurableSet_Ioo).mul
        (((hcont.mono Ioo_subset_Ico_self).sub continuousOn_const).aestronglyMeasurable
          measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (by linarith [hbound r hr]))
        (Real.rpow_nonneg hr.1.le _)
  have hconst_int : (ε : ℂ) * ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * f 0 =
      ((δ ^ ε : ℝ) : ℂ) * f 0 := by
    have h1 : (ε : ℂ) * ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) = ((δ ^ ε : ℝ) : ℂ) := by
      have hcongr : ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) =
          ∫ r in Ioo 0 δ, Complex.ofRealCLM (r ^ (ε - 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        change ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) = ((r ^ (ε - 1) : ℝ) : ℂ)
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hr.1.le]
      have hint_real : IntegrableOn (fun r : ℝ ↦ r ^ (ε - 1)) (Ioo 0 δ) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1)).1.mono_set
          Ioo_subset_Ioc_self
      rw [hcongr, Complex.ofRealCLM.integral_comp_comm hint_real]
      change (ε : ℂ) * ((∫ r in Ioo 0 δ, r ^ (ε - 1) : ℝ) : ℂ) = ((δ ^ ε : ℝ) : ℂ)
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hδ.le,
        integral_rpow (Or.inl (by linarith : -1 < ε - 1))]
      have hε1 : ε - 1 + 1 = ε := by ring
      rw [hε1, Real.zero_rpow hε_pos.ne', sub_zero]
      field_simp [hε_pos.ne']
    rw [integral_mul_const, ← mul_assoc, h1]
  have hsplit : ((ε : ℂ) * ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * f r) - f 0 =
      (ε : ℂ) * (∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) +
      (((δ ^ ε - 1 : ℝ) : ℂ) * f 0) := by
    have heq : ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * f r =
        (∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) +
        (∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * f 0) := by
      rw [← integral_add hint_diff (hint_rpow.mul_const _)]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring
    calc ((ε : ℂ) * ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * f r) - f 0
        = (ε : ℂ) * ((∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) +
            (∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * f 0)) - f 0 := by rw [heq]
      _ = (ε : ℂ) * (∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) +
            ((ε : ℂ) * ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * f 0) - f 0 := by ring
      _ = (ε : ℂ) * (∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) +
            (((δ ^ ε - 1 : ℝ) : ℂ) * f 0) := by
          rw [hconst_int, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [dist_eq_norm, hsplit]
  have hIoo_union : Ioo 0 δ = Ioo 0 ρ ∪ Ico ρ δ := (Ioo_union_Ico_eq_Ioo hρ_pos hρ_lt_δ.le).symm
  have hdisj : Disjoint (Ioo 0 ρ) (Ico ρ δ) := Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hsplit_int : ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0) =
      (∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) +
      (∫ r in Ico ρ δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) := by
    rw [hIoo_union, setIntegral_union hdisj measurableSet_Ico
      (hint_diff.mono_set (Ioo_subset_Ioo_right hρ_lt_δ.le))
      (hint_diff.mono_set (fun x hx ↦ ⟨lt_of_lt_of_le hρ_pos hx.1, hx.2⟩))]
  have hnorm_left : ‖(ε : ℂ) * ∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)‖ ≤
      (η / 4) * ρ ^ ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    have hle : ‖∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)‖ ≤
        ∫ r in Ioo 0 ρ, (η / 4) * r ^ (ε - 1) := by
      refine norm_integral_le_of_norm_le
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1) |>.1
          |>.mono_set Ioo_subset_Ioc_self).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      rw [mul_comm]
      have hfr : ‖f r - f 0‖ ≤ η / 4 := by
        rw [← dist_eq_norm]
        exact (hρ₀ ⟨hr.1.le, hr.2.trans hρ_lt_δ⟩
          (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2.trans hρ_lt_ρ₀)).le
      exact mul_le_mul_of_nonneg_right hfr (Real.rpow_nonneg hr.1.le _)
    have hrpow_val : ∫ r in Ioo 0 ρ, r ^ (ε - 1) = ρ ^ ε / ε := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hρ_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < ε - 1))]
      simp [Real.zero_rpow hε_pos.ne']
    calc ε * ‖∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)‖
        ≤ ε * ∫ r in Ioo 0 ρ, (η / 4) * r ^ (ε - 1) :=
          mul_le_mul_of_nonneg_left hle hε_pos.le
      _ = ε * ((η / 4) * (ρ ^ ε / ε)) := by rw [integral_const_mul, hrpow_val]
      _ = (η / 4) * ρ ^ ε := by field_simp [hε_pos.ne']
  have hnorm_right : ‖(ε : ℂ) * ∫ r in Ico ρ δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)‖ ≤
      (M + ‖f 0‖) * (δ ^ ε - ρ ^ ε) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    have hle : ‖∫ r in Ico ρ δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)‖ ≤
        ∫ r in Ico ρ δ, (M + ‖f 0‖) * r ^ (ε - 1) := by
      refine norm_integral_le_of_norm_le ?_ ?_
      · exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
          (by linarith : -1 < ε - 1) |>.1
          |>.mono_set (fun (x : ℝ) (hx : x ∈ Ico ρ δ) ↦ ⟨lt_of_lt_of_le hρ_pos hx.1, hx.2.le⟩)).const_mul _)
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
        have hr0 : 0 < r := lt_of_lt_of_le hρ_pos hr.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr0]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by linarith [hbound r ⟨hr0, hr.2⟩]))
          (Real.rpow_nonneg hr0.le _)
    have hrpow_val : ∫ r in Ico ρ δ, r ^ (ε - 1) = (δ ^ ε - ρ ^ ε) / ε := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hρ_lt_δ.le,
        integral_rpow (Or.inl (by linarith : -1 < ε - 1))]
      have hε1 : ε - 1 + 1 = ε := by ring
      rw [hε1]
    calc ε * ‖∫ r in Ico ρ δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)‖
        ≤ ε * ∫ r in Ico ρ δ, (M + ‖f 0‖) * r ^ (ε - 1) :=
          mul_le_mul_of_nonneg_left hle hε_pos.le
      _ = ε * ((M + ‖f 0‖) * ((δ ^ ε - ρ ^ ε) / ε)) := by rw [integral_const_mul, hrpow_val]
      _ = (M + ‖f 0‖) * (δ ^ ε - ρ ^ ε) := by field_simp [hε_pos.ne']
  have hnorm_term3 : ‖(((δ ^ ε - 1 : ℝ) : ℂ) * f 0)‖ < η / 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact h1
  have hmul_split : (ε : ℂ) * ∫ r in Ioo 0 δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0) =
      (ε : ℂ) * (∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) +
      (ε : ℂ) * (∫ r in Ico ρ δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0)) := by
    rw [hsplit_int, mul_add]
  rw [hmul_split]
  have hna := norm_add_le
    ((ε : ℂ) * ∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0))
    ((ε : ℂ) * ∫ r in Ico ρ δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0))
  have htri : ‖((ε : ℂ) * (∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0))) +
      ((ε : ℂ) * (∫ r in Ico ρ δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0))) +
      (((δ ^ ε - 1 : ℝ) : ℂ) * f 0)‖ ≤
      ‖(ε : ℂ) * (∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0))‖ +
      ‖(ε : ℂ) * (∫ r in Ico ρ δ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0))‖ +
      ‖(((δ ^ ε - 1 : ℝ) : ℂ) * f 0)‖ :=
    (norm_add_le _ _).trans (add_le_add hna le_rfl)
  have hleft_lt : ‖(ε : ℂ) * (∫ r in Ioo 0 ρ, ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * (f r - f 0))‖ < η / 2 :=
    lt_of_le_of_lt hnorm_left (by nlinarith)
  linarith

/-- Uniform norm bound on `upperRemainder` for `r ∈ Ioo 0 (upperDeltaOut U t_out)`. -/
noncomputable def upperRemainderBound {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : P) (p₀ : ParamSpace P) : ℝ :=
  max 1 ((1 / 2 : ℝ) ^ (p₀.2.1 m - 1).re) *
  (∏ u : {u : P // u ∈ U ∧ u ≠ m}, max 1 ((1 / 2 : ℝ) ^ (p₀.2.1 u.1 - 1).re)) *
  (∏ v : {x : P // x ∉ U},
    max 1 ((1 / 2 : ℝ) ^ (p₀.2.2 m v.1 + p₀.2.2 v.1 m).re) *
    ∏ u : {u : P // u ∈ U ∧ u ≠ m},
      max 1 ((1 / 2 : ℝ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1).re))

lemma upperRemainderBound_nonneg {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : P) (p₀ : ParamSpace P) :
    0 ≤ upperRemainderBound U m p₀ := by
  unfold upperRemainderBound
  refine mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)
  · exact Finset.prod_nonneg fun _ _ ↦ mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _))

set_option maxHeartbeats 800000 in
lemma norm_upperRemainder_le {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (m : P) (p₀ : ParamSpace P)
    {t_out : {x : P // x ∉ U} → ℝ} (ht_out : t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U})
    {s : {u : P // u ∈ U ∧ u ≠ m} → ℝ}
    (hs : s ∈ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m})
    {r : ℝ} (hr0 : 0 < r) (hrδ : r < upperDeltaOut U t_out) :
    ‖upperRemFactor U m p₀ t_out s r‖ ≤ upperRemainderBound U m p₀ := by
  have hδ_le_half : upperDeltaOut U t_out ≤ 1 / 2 := upperDeltaOut_le_half U t_out
  have hr_le_half : r ≤ 1 / 2 := hrδ.le.trans hδ_le_half
  have htv_pos : ∀ v : {x : P // x ∉ U}, 0 < t_out v :=
    fun v ↦ ((MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v).1
  have hsu : ∀ u : {u : P // u ∈ U ∧ u ≠ m}, 0 < s u ∧ s u < 1 :=
    fun u ↦ (MultipleZeta.mem_orderPolytope_iff.mp hs).1 u
  have hr_div_le : ∀ v : {x : P // x ∉ U}, r / t_out v ≤ 1 / 2 := fun v ↦ by
    have hδv : upperDeltaOut U t_out ≤ (1 / 2) * t_out v := upperDeltaOut_le_half_coord U t_out v
    rw [div_le_iff₀ (htv_pos v)]
    linarith
  unfold upperRemFactor upperRemainderBound
  simp only [norm_mul, norm_prod, Finset.prod_mul_distrib]
  gcongr with u _ v _ v _ u _
  · exact norm_cpow_le_of_mem_Icc_half_one (by linarith) (by linarith) _
  · exact norm_cpow_le_of_mem_Icc_half_one (by nlinarith [(hsu u).2]) (by nlinarith [(hsu u).1]) _
  · exact norm_cpow_le_of_mem_Icc_half_one (by linarith [hr_div_le v])
      (by have := div_pos hr0 (htv_pos v); linarith) _
  · exact norm_cpow_le_of_mem_Icc_half_one
      (by
        have h1 : r * s u / t_out v ≤ r / t_out v := by
          rw [div_le_div_iff_of_pos_right (htv_pos v)]
          nlinarith [(hsu u).2]
        linarith [hr_div_le v])
      (by
        have h1 : 0 < r * s u / t_out v := div_pos (mul_pos hr0 (hsu u).1) (htv_pos v)
        linarith) _

private lemma continuousAt_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert b s hb ih =>
    have heq : (fun x ↦ ∏ i ∈ insert b s, f i x) = fun x ↦ f b x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod' {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    have heq : (fun x ↦ ∏ i ∈ insert b s, f i x) = fun x ↦ f b x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert hb
    rw [heq, Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    have heq : (fun x ↦ ∑ i ∈ insert b s, f i x) = fun x ↦ f b x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hb
    rw [heq, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_upperRemainder {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (m : P) (p₀ : ParamSpace P)
    {t_out : {x : P // x ∉ U} → ℝ} (ht_out : t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U})
    {s : {u : P // u ∈ U ∧ u ≠ m} → ℝ}
    (hs : s ∈ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}) :
    ContinuousOn (upperRemFactor U m p₀ t_out s) (Ico 0 (upperDeltaOut U t_out)) := by
  have hδ_le_half : upperDeltaOut U t_out ≤ 1 / 2 := upperDeltaOut_le_half U t_out
  have htv_pos : ∀ v : {x : P // x ∉ U}, 0 < t_out v :=
    fun v ↦ ((MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v).1
  have hsu : ∀ u : {u : P // u ∈ U ∧ u ≠ m}, 0 < s u ∧ s u < 1 :=
    fun u ↦ (MultipleZeta.mem_orderPolytope_iff.mp hs).1 u
  intro r hr
  have hcpow_at : ∀ (g : ℝ → ℝ) (z : ℂ), Continuous g → 0 < g r →
      ContinuousAt (fun r : ℝ ↦ ((g r : ℝ) : ℂ) ^ z) r :=
    fun g z hg hpos ↦
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hpos.ne')).comp hg.continuousAt
  have h1 : ContinuousAt (fun r : ℝ ↦ (((1 - r : ℝ) : ℂ) ^ (p₀.2.1 m - 1))) r :=
    hcpow_at (fun r ↦ 1 - r) _ (continuous_const.sub continuous_id) (by linarith [hr.2])
  have h2 : ContinuousAt (fun r : ℝ ↦ ∏ u : {u : P // u ∈ U ∧ u ≠ m},
      (((1 - r * s u : ℝ) : ℂ) ^ (p₀.2.1 u.1 - 1))) r :=
    continuousAt_finset_prod' (α := ℝ) Finset.univ fun u _ ↦
      hcpow_at (fun r ↦ 1 - r * s u) _ (continuous_const.sub (continuous_id.mul continuous_const))
        (by nlinarith [hr.1, hr.2, (hsu u).1, (hsu u).2])
  have h3 : ContinuousAt (fun r : ℝ ↦ ∏ v : {x : P // x ∉ U},
      (((1 - r / t_out v : ℝ) : ℂ) ^ (p₀.2.2 m v.1 + p₀.2.2 v.1 m))) r :=
    continuousAt_finset_prod' (α := ℝ) Finset.univ fun v _ ↦
      hcpow_at (fun r ↦ 1 - r / t_out v) _ (continuous_const.sub (continuous_id.div_const _))
        (by
          have hδv := upperDeltaOut_le_half_coord U t_out v
          have : r / t_out v < 1 / 2 := (div_lt_iff₀ (htv_pos v)).mpr (by linarith [hr.2])
          linarith)
  have h4 : ContinuousAt (fun r : ℝ ↦ ∏ v : {x : P // x ∉ U}, ∏ u : {u : P // u ∈ U ∧ u ≠ m},
      (((1 - r * s u / t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1))) r :=
    continuousAt_finset_prod' (α := ℝ) Finset.univ fun v _ ↦
      continuousAt_finset_prod' (α := ℝ) Finset.univ fun u _ ↦
        hcpow_at (fun r ↦ 1 - r * s u / t_out v) _
          (continuous_const.sub ((continuous_id.mul continuous_const).div_const _))
          (by
            have hδv := upperDeltaOut_le_half_coord U t_out v
            have : r * s u / t_out v < 1 / 2 := (div_lt_iff₀ (htv_pos v)).mpr (by
              have : r * s u ≤ r := by nlinarith [hr.1, (hsu u).2]
              linarith [hr.2])
            linarith)
  unfold upperRemFactor
  simp_rw [Finset.prod_mul_distrib]
  exact ((h1.mul h2).mul (h3.mul h4)).continuousWithinAt

lemma continuousOn_upperRemFactor_prod {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (m : P) (p₀ : ParamSpace P)
    {t_out : {x : P // x ∉ U} → ℝ} (ht_out : t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U}) :
    ContinuousOn
      (fun p : ({u : P // u ∈ U ∧ u ≠ m} → ℝ) × ℝ ↦ upperRemFactor U m p₀ t_out p.1 p.2)
      (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m} ×ˢ Ioo 0 (upperDeltaOut U t_out)) := by
  let α := ({u : P // u ∈ U ∧ u ≠ m} → ℝ) × ℝ
  have hδ_le_half : upperDeltaOut U t_out ≤ 1 / 2 := upperDeltaOut_le_half U t_out
  have htv_pos : ∀ v : {x : P // x ∉ U}, 0 < t_out v :=
    fun v ↦ ((MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v).1
  intro ⟨s, r⟩ ⟨hs, hr⟩
  have hsu : ∀ u : {u : P // u ∈ U ∧ u ≠ m}, 0 < s u ∧ s u < 1 :=
    fun u ↦ (MultipleZeta.mem_orderPolytope_iff.mp hs).1 u
  have hcpow_at : ∀ (g : α → ℝ) (z : ℂ), Continuous g → 0 < g (s, r) →
      ContinuousAt (fun p : α ↦ ((g p : ℝ) : ℂ) ^ z) (s, r) :=
    fun g z hg hpos ↦
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hpos.ne')).comp hg.continuousAt
  have h1 : ContinuousAt (fun p : α ↦ (((1 - p.2 : ℝ) : ℂ) ^ (p₀.2.1 m - 1))) (s, r) :=
    hcpow_at (fun p ↦ 1 - p.2) _ (continuous_const.sub continuous_snd) (by linarith [hr.2])
  have h2 : ContinuousAt (fun p : α ↦ ∏ u : {u : P // u ∈ U ∧ u ≠ m},
      (((1 - p.2 * p.1 u : ℝ) : ℂ) ^ (p₀.2.1 u.1 - 1))) (s, r) :=
    continuousAt_finset_prod' (α := α) Finset.univ fun u _ ↦
      hcpow_at (fun p ↦ 1 - p.2 * p.1 u) _
        (continuous_const.sub (continuous_snd.mul ((continuous_apply u).comp continuous_fst)))
        (by nlinarith [hr.1, hr.2, (hsu u).1, (hsu u).2])
  have h3 : ContinuousAt (fun p : α ↦ ∏ v : {x : P // x ∉ U},
      (((1 - p.2 / t_out v : ℝ) : ℂ) ^ (p₀.2.2 m v.1 + p₀.2.2 v.1 m))) (s, r) :=
    continuousAt_finset_prod' (α := α) Finset.univ fun v _ ↦
      hcpow_at (fun p ↦ 1 - p.2 / t_out v) _
        (continuous_const.sub (continuous_snd.div_const _))
        (by
          have hδv := upperDeltaOut_le_half_coord U t_out v
          have : r / t_out v < 1 / 2 := (div_lt_iff₀ (htv_pos v)).mpr (by linarith [hr.2])
          linarith)
  have h4 : ContinuousAt (fun p : α ↦ ∏ v : {x : P // x ∉ U}, ∏ u : {u : P // u ∈ U ∧ u ≠ m},
      (((1 - p.2 * p.1 u / t_out v : ℝ) : ℂ) ^ (p₀.2.2 u.1 v.1 + p₀.2.2 v.1 u.1))) (s, r) :=
    continuousAt_finset_prod' (α := α) Finset.univ fun v _ ↦
      continuousAt_finset_prod' (α := α) Finset.univ fun u _ ↦
        hcpow_at (fun p ↦ 1 - p.2 * p.1 u / t_out v) _
          (continuous_const.sub ((continuous_snd.mul ((continuous_apply u).comp continuous_fst)).div_const _))
          (by
            have hδv := upperDeltaOut_le_half_coord U t_out v
            have : r * s u / t_out v < 1 / 2 := (div_lt_iff₀ (htv_pos v)).mpr (by
              have : r * s u ≤ r := by nlinarith [hr.1, (hsu u).2]
              linarith [hr.2])
            linarith)
  unfold upperRemFactor
  simp_rw [Finset.prod_mul_distrib]
  exact ((h1.mul h2).mul (h3.mul h4)).continuousWithinAt

private lemma measurableSet_const_smul_of_pos {ι : Type*} {r : ℝ} (hr : 0 < r)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) : MeasurableSet (r • S) := by
  have heq : r • S = (fun x : ι → ℝ ↦ r⁻¹ • x) ⁻¹' S := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using hy
    · intro hx
      exact ⟨r⁻¹ • x, hx, by simp [smul_smul, mul_inv_cancel₀ hr.ne']⟩
  rw [heq]
  exact hS.preimage (measurable_id.const_smul r⁻¹)

lemma upperRemainder_zero {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : P) (p₀ : ParamSpace P)
    (t_out : {x : P // x ∉ U} → ℝ) (s : {u : P // u ∈ U ∧ u ≠ m} → ℝ) :
    upperRemFactor U m p₀ t_out s 0 = 1 := by
  simp [upperRemFactor]

/-- The main region `{t ∈ orderPolytope P | ∀ u ∈ U, t u < upperDelta U t}`. -/
def upperMainSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) : Set (P → ℝ) :=
  {t | t ∈ MultipleZeta.orderPolytope P ∧ ∀ u ∈ U, t u < upperDelta U t}

/-- The sector `S_m` where `t m` is strictly maximal among `{t u | u ∈ U}`. -/
def upperSectorSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (m : P) : Set (P → ℝ) :=
  {t | t ∈ upperMainSet U ∧ ∀ u ∈ U, u ≠ m → t u < t m}

lemma measurableSet_upperMainSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) : MeasurableSet (upperMainSet U) := by
  have hcont : Continuous (upperDelta U) := by
    unfold upperDelta upperDeltaOut
    refine continuous_const.mul ?_
    have hfold : ∀ (s : Finset {x : P // x ∉ U}),
        Continuous (fun t : P → ℝ ↦ s.fold min (1 : ℝ) (fun v ↦ t v.1)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have heq : (fun t : P → ℝ ↦ (insert a s).fold min (1 : ℝ) (fun v ↦ t v.1)) =
            fun t ↦ min (t a.1) (s.fold min (1 : ℝ) (fun v ↦ t v.1)) := by
          ext t; exact Finset.fold_insert ha
        rw [heq]
        exact (continuous_apply a.1).min ih
    exact hfold Finset.univ
  change MeasurableSet (MultipleZeta.orderPolytope P ∩ {t : P → ℝ | ∀ u ∈ U, t u < upperDelta U t})
  refine (measurableSet_orderPolytope P).inter ?_
  have : {t : P → ℝ | ∀ u ∈ U, t u < upperDelta U t} =
      ⋂ u ∈ U, {t : P → ℝ | t u < upperDelta U t} := by ext t; simp
  rw [this]
  exact MeasurableSet.biInter U.countable_toSet fun u _ ↦
    measurableSet_lt (measurable_pi_apply u) hcont.measurable

lemma measurableSet_upperSectorSet {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (m : P) : MeasurableSet (upperSectorSet U m) := by
  change MeasurableSet (upperMainSet U ∩ {t : P → ℝ | ∀ u ∈ U, u ≠ m → t u < t m})
  refine (measurableSet_upperMainSet U).inter ?_
  have : {t : P → ℝ | ∀ u ∈ U, u ≠ m → t u < t m} =
      ⋂ u ∈ U.erase m, {t : P → ℝ | t u < t m} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_erase]
    exact ⟨fun h u hu ↦ h u hu.2 hu.1, fun h u hu hne ↦ h u ⟨hne, hu⟩⟩
  rw [this]
  exact MeasurableSet.biInter (U.erase m).countable_toSet fun u _ ↦
    measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply m)

/-- A coordinate equality hyperplane `{t | t u = t v}` (`u ≠ v`) has Lebesgue measure zero. -/
private lemma volume_coord_eq_zero {P : Type*} [Fintype P] [DecidableEq P]
    {u v : P} (huv : u ≠ v) :
    volume {t : P → ℝ | t u = t v} = 0 := by
  let S : Submodule ℝ (P → ℝ) :=
    { carrier := {t : P → ℝ | t u = t v}
      add_mem' := fun {a b} ha hb ↦ by simp only [Set.mem_setOf_eq, Pi.add_apply] at ha hb ⊢; linarith
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha] }
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : Function.update (0 : P → ℝ) u 1 ∈ S := by rw [htop]; trivial
    change Function.update (0 : P → ℝ) u 1 u = Function.update (0 : P → ℝ) u 1 v at hmem
    simp [huv.symm] at hmem
  exact Measure.addHaar_submodule volume S hne

/-- The sectors `upperSectorSet U m` (`m ∈ upperMinFinset U`) partition `upperMainSet U` a.e. -/
lemma upperMain_ae_partition {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P) :
    (upperMainSet U : Set (P → ℝ)) =ᵐ[volume]
      ⋃ m ∈ upperMinFinset U, upperSectorSet U m := by
  have hU_ne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
  have hsub : (⋃ m ∈ upperMinFinset U, upperSectorSet U m) ⊆ upperMainSet U := by
    intro t ht
    rcases Set.mem_iUnion₂.mp ht with ⟨m, _, hm⟩
    exact hm.1
  have hdiff_sub : upperMainSet U \ (⋃ m ∈ upperMinFinset U, upperSectorSet U m) ⊆
      ⋃ pq ∈ U.offDiag, {t : P → ℝ | t pq.1 = t pq.2} := by
    intro t ⟨ht_main, ht_not⟩
    obtain ⟨m, hmU, hm_max⟩ := Finset.exists_max_image U t hU_ne
    -- First show `m ∈ upperMinFinset U`: if `u ∈ U` and `u ≤ m`, then `u = m`
    have hm_min : m ∈ upperMinFinset U := by
      simp only [upperMinFinset, Finset.mem_filter]
      refine ⟨hmU, fun u huU hum ↦ ?_⟩
      by_contra hne
      have hlt : t m < t u :=
        (MultipleZeta.mem_orderPolytope_iff.mp ht_main.1).2 m u (lt_of_le_of_ne hum hne)
      exact not_lt.mpr (hm_max u huU) hlt
    -- Since `t ∉ upperSectorSet U m`, there exists `u ∈ U`, `u ≠ m` with `t m ≤ t u`, hence `t u = t m`
    have hnot_m : t ∉ upperSectorSet U m := fun h ↦ ht_not (Set.mem_iUnion₂.mpr ⟨m, hm_min, h⟩)
    simp only [upperSectorSet, Set.mem_setOf_eq, ht_main, true_and, not_forall, not_lt] at hnot_m
    obtain ⟨u, huU, hum, hle⟩ := hnot_m
    exact Set.mem_iUnion₂.mpr ⟨(u, m), Finset.mem_offDiag.mpr ⟨huU, hmU, hum⟩,
      le_antisymm (hm_max u huU) hle⟩
  have hnull : volume (upperMainSet U \ (⋃ m ∈ upperMinFinset U, upperSectorSet U m)) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    have hfin : (⋃ pq ∈ U.offDiag, {t : P → ℝ | t pq.1 = t pq.2}) =
        ⋃ pq ∈ (U.offDiag : Set (P × P)), {t : P → ℝ | t pq.1 = t pq.2} := rfl
    rw [hfin, measure_biUnion_null_iff U.offDiag.countable_toSet]
    intro pq hpq
    exact volume_coord_eq_zero (Finset.mem_offDiag.mp hpq).2.2
  exact (ae_eq_set.mpr ⟨hnull, by simp [Set.diff_eq_empty.mpr hsub]⟩)

/-- Exact characterization of the image of `upperSectorSet U m` under `upperSplitEquiv U m hmU`. -/
lemma mem_upperSectorSet_iff_split {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P)
    {m : P} (hm : m ∈ upperMinFinset U)
    (t_out : {x : P // x ∉ U} → ℝ) (r : ℝ) (t_in : {u : P // u ∈ U ∧ u ≠ m} → ℝ) :
    upperCombine U m t_out r t_in ∈ upperSectorSet U m ↔
      t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U} ∧
      r ∈ Ioo 0 (upperDeltaOut U t_out) ∧
      t_in ∈ r • MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m} := by
  have hU_up : IsUpperSet (U : Set P) := (Finset.mem_filter.mp hU).2.2
  have hmU : m ∈ U := (by simpa [upperMinFinset] using hm : m ∈ U ∧ _).1
  have hm_min : ∀ u ∈ U, ¬ u < m := fun u huU hlt ↦ by
    have hmem : m ∈ U ∧ ∀ x ∈ U, x ≤ m → x = m := by simpa [upperMinFinset] using hm
    exact hlt.ne (hmem.2 u huU hlt.le)
  set t := upperCombine U m t_out r t_in
  have ht_out_eq : ∀ v : {x : P // x ∉ U}, t v.1 = t_out v := fun v ↦ by simp [t, upperCombine, v.2]
  have ht_m_eq : t m = r := by simp [t, upperCombine, hmU]
  have ht_in_eq : ∀ u : {u : P // u ∈ U ∧ u ≠ m}, t u.1 = t_in u :=
    fun u ↦ by simp [t, upperCombine, u.2.1, u.2.2]
  have hδ_eq : upperDelta U t = upperDeltaOut U t_out := by
    unfold upperDelta; congr 1; ext v; exact ht_out_eq v
  constructor
  · rintro ⟨⟨ht_op, ht_lt_δ⟩, ht_lt_m⟩
    have h1 : t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U} := by
      rw [MultipleZeta.mem_orderPolytope_iff] at ht_op ⊢
      refine ⟨fun v ↦ ?_, fun v₁ v₂ hlt ↦ ?_⟩
      · simpa [ht_out_eq] using ht_op.1 v.1
      · simpa [ht_out_eq] using ht_op.2 v₁.1 v₂.1 hlt
    have hr0 : 0 < r := by rw [← ht_m_eq]; exact ((MultipleZeta.mem_orderPolytope_iff.mp ht_op).1 m).1
    have hrδ : r < upperDeltaOut U t_out := by rw [← ht_m_eq, ← hδ_eq]; exact ht_lt_δ m hmU
    refine ⟨h1, ⟨hr0, hrδ⟩, ?_⟩
    refine ⟨fun u ↦ r⁻¹ * t_in u, ?_, ?_⟩
    · rw [MultipleZeta.mem_orderPolytope_iff]
      refine ⟨fun u ↦ ?_, fun u₁ u₂ hlt ↦ ?_⟩
      · have htu_pos : 0 < t_in u := by
          rw [← ht_in_eq]; exact ((MultipleZeta.mem_orderPolytope_iff.mp ht_op).1 u.1).1
        have htu_lt : t_in u < r := by
          rw [← ht_in_eq, ← ht_m_eq]; exact ht_lt_m u.1 u.2.1 u.2.2
        exact ⟨mul_pos (inv_pos.mpr hr0) htu_pos, by rwa [inv_mul_lt_iff₀ hr0, mul_one]⟩
      · have htu_lt : t_in u₁ < t_in u₂ := by
          simpa [ht_in_eq] using (MultipleZeta.mem_orderPolytope_iff.mp ht_op).2 u₁.1 u₂.1 hlt
        exact mul_lt_mul_of_pos_left htu_lt (inv_pos.mpr hr0)
    · ext u; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hr0.ne']
  · rintro ⟨ht_out, ⟨hr0, hrδ⟩, s, hs, rfl⟩
    have hδ_le_half : upperDeltaOut U t_out ≤ 1 / 2 := upperDeltaOut_le_half U t_out
    have hsu : ∀ u : {u : P // u ∈ U ∧ u ≠ m}, 0 < s u ∧ s u < 1 :=
      fun u ↦ (MultipleZeta.mem_orderPolytope_iff.mp hs).1 u
    have htv : ∀ v : {x : P // x ∉ U}, 0 < t_out v ∧ t_out v < 1 :=
      fun v ↦ (MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v
    have ht_op : t ∈ MultipleZeta.orderPolytope P := by
      rw [MultipleZeta.mem_orderPolytope_iff]
      refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
      · by_cases hx : x ∈ U
        · by_cases hxm : x = m
          · subst hxm; rw [ht_m_eq]; exact ⟨hr0, by linarith⟩
          · rw [ht_in_eq ⟨x, hx, hxm⟩]
            simp only [Pi.smul_apply, smul_eq_mul]
            exact ⟨mul_pos hr0 (hsu ⟨x, hx, hxm⟩).1, by nlinarith [(hsu ⟨x, hx, hxm⟩).2]⟩
        · rw [ht_out_eq ⟨x, hx⟩]; exact htv ⟨x, hx⟩
      · -- Note `hxy : y < x`, goal `t x < t y`
        by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
        · by_cases hxm : x = m
          · subst hxm; exact absurd hxy (hm_min y hy)
          · by_cases hym : y = m
            · subst hym
              rw [ht_m_eq, ht_in_eq ⟨x, hx, hxm⟩]
              simp only [Pi.smul_apply, smul_eq_mul]
              nlinarith [(hsu ⟨x, hx, hxm⟩).2]
            · rw [ht_in_eq ⟨x, hx, hxm⟩, ht_in_eq ⟨y, hy, hym⟩]
              simp only [Pi.smul_apply, smul_eq_mul]
              exact mul_lt_mul_of_pos_left
                ((MultipleZeta.mem_orderPolytope_iff.mp hs).2 ⟨x, hx, hxm⟩ ⟨y, hy, hym⟩ hxy) hr0
        · have hδy : upperDeltaOut U t_out ≤ (1 / 2) * t_out ⟨y, hy⟩ :=
            upperDeltaOut_le_half_coord U t_out ⟨y, hy⟩
          rw [ht_out_eq ⟨y, hy⟩]
          by_cases hxm : x = m
          · subst hxm; rw [ht_m_eq]; linarith [(htv ⟨y, hy⟩).1]
          · rw [ht_in_eq ⟨x, hx, hxm⟩]
            simp only [Pi.smul_apply, smul_eq_mul]
            have : r * s ⟨x, hx, hxm⟩ < r := by nlinarith [(hsu ⟨x, hx, hxm⟩).2]
            linarith [(htv ⟨y, hy⟩).1]
        · exact absurd (hU_up hxy.le hy) hx
        · rw [ht_out_eq ⟨x, hx⟩, ht_out_eq ⟨y, hy⟩]
          exact (MultipleZeta.mem_orderPolytope_iff.mp ht_out).2 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    refine ⟨⟨ht_op, fun u huU ↦ ?_⟩, fun u huU hum ↦ ?_⟩
    · rw [hδ_eq]
      by_cases hum : u = m
      · subst hum; rwa [ht_m_eq]
      · rw [ht_in_eq ⟨u, huU, hum⟩]
        simp only [Pi.smul_apply, smul_eq_mul]
        have : r * s ⟨u, huU, hum⟩ < r := by nlinarith [(hsu ⟨u, huU, hum⟩).2]
        exact this.trans hrδ
    · rw [ht_m_eq, ht_in_eq ⟨u, huU, hum⟩]
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith [(hsu ⟨u, huU, hum⟩).2]

set_option maxHeartbeats 1000000 in
/-- Sector limit as `ε → 0⁺` for a single minimal element `m ∈ upperMinFinset U`. -/
lemma upperSector_integral_tendsto {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P)
    {m : P} (hm : m ∈ upperMinFinset U)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.upper U hU) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.upper U hU → 0 < (wallFunctional w p₀).re) :
    Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) * ∫ t in upperSectorSet U m,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (posetSelbergIntegralℂ {x : P // x ∉ U} (upperOuterParam U p₀) *
          posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))) := by
  have hm_props : m ∈ U ∧ ∀ u ∈ U, u ≤ m → u = m := by simpa [upperMinFinset] using hm
  have hmU : m ∈ U := hm_props.1
  have hm_min : ∀ u ∈ U, u ≤ m → u = m := hm_props.2
  have hU_card_pos : 0 < U.card := (Finset.mem_filter.mp hU).2.1.card_pos
  have hout_tube := upperOuterParam_mem_tube U hU p₀ h0 hpos
  have hin_tube := upperInnerParam_mem_tube U hU m hmU hm_min p₀ hpos
  have hint_out : IntegrableOn
      (posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀))
      (MultipleZeta.orderPolytope {x : P // x ∉ U}) volume :=
    (integrableOn_orderPolytope_selbergℂ_iff _).mpr hout_tube
  have hint_in : IntegrableOn
      (posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))
      (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}) volume :=
    (integrableOn_orderPolytope_selbergℂ_iff _).mpr hin_tube
  let M : ℝ := upperRemainderBound U m p₀
  have hM : 0 ≤ M := upperRemainderBound_nonneg U m p₀
  -- Define the inner normalized `r`-integral factor `g ε t_out s`
  let g : ℝ → ({x : P // x ∉ U} → ℝ) → ({u : P // u ∈ U ∧ u ≠ m} → ℝ) → ℂ :=
    fun ε t_out s ↦
      (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
      ((ε : ℂ) * ∫ r in Ioo 0 (upperDeltaOut U t_out),
        ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out s r)
  -- Helper identity for the inner integral at a fixed `t_out ∈ orderPolytope {x // x ∉ U}`
  let e := upperSplitEquiv U m hmU
  let E : Set (({x : P // x ∉ U} → ℝ) × (ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ))) :=
    e.symm ⁻¹' upperSectorSet U m
  have hinner_eq : ∀ {ε : ℝ} (hε : 0 < ε)
      {t_out : {x : P // x ∉ U} → ℝ} (ht_out : t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U}),
      Integrable
        (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
          E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))
            (t_out, p)) volume →
      (ε : ℂ) * ∫ p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ),
          E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))
            (t_out, p) =
        posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out *
        ∫ s in MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m},
          posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s *
          g ε t_out s := by
    intro ε hε t_out ht_out hinner_int
    have hδ_pos : 0 < upperDeltaOut U t_out :=
      upperDeltaOut_pos U fun v ↦ ((MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v).1
    have hinner_int' : Integrable
        (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
          E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))
            (t_out, p)) (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hinner_int']
    have hr_eq : ∫ r : ℝ, ∫ t_in : {u : P // u ∈ U ∧ u ≠ m} → ℝ,
        E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))
          (t_out, (r, t_in)) =
        ∫ r in Ioo 0 (upperDeltaOut U t_out),
          ∫ s in MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m},
            posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out *
            posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s *
            (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
            ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) *
            upperRemFactor U m p₀ t_out s r := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; funext r
      by_cases hr : r ∈ Ioo 0 (upperDeltaOut U t_out)
      · simp only [Set.indicator_of_mem hr]
        have hind_in : (fun t_in ↦ E.indicator
            (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))
            (t_out, (r, t_in))) =
            (r • MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}).indicator
              (fun t_in ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U)
                (upperCombine U m t_out r t_in)) := by
          funext t_in
          have hmem_iff : (t_out, (r, t_in)) ∈ E ↔
              t_in ∈ r • MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m} := by
            simp only [E, Set.mem_preimage, e, upperSplitEquiv_symm_eq,
              mem_upperSectorSet_iff_split U hU hm, ht_out, hr, true_and]
          by_cases h : t_in ∈ r • MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}
          · rw [Set.indicator_of_mem (hmem_iff.mpr h), Set.indicator_of_mem h]
            simp [e, upperSplitEquiv_symm_eq]
          · rw [Set.indicator_of_notMem (mt hmem_iff.mp h), Set.indicator_of_notMem h]
        rw [hind_in, integral_indicator (measurableSet_const_smul_of_pos hr.1 (measurableSet_orderPolytope _)),
          ← Set.image_smul, setIntegral_smul_set_pi hr.1 (measurableSet_orderPolytope _),
          ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_orderPolytope _) fun s hs ↦ ?_
        exact kernel_upper_blowup U hU m hmU p₀ h0 hε ht_out hs hr.1 hr.2
      · simp only [Set.indicator_of_notMem hr]
        have hzero : ∀ t_in, E.indicator
            (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))
            (t_out, (r, t_in)) = 0 := fun t_in ↦ by
          simp [E, e, upperSplitEquiv_symm_eq, mem_upperSectorSet_iff_split U hU hm, hr]
        simp_rw [hzero]
        exact integral_zero _ _
    rw [hr_eq]
    have hprod_int : Integrable (Function.uncurry fun (r : ℝ) (s : {u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
        posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out *
        posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s *
        (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
        ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) *
        upperRemFactor U m p₀ t_out s r)
        ((volume.restrict (Ioo 0 (upperDeltaOut U t_out))).prod
          (volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}))) := by
      have hr_int : IntegrableOn (fun r : ℝ ↦ r ^ (ε - 1)) (Ioo 0 (upperDeltaOut U t_out)) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1)).1.mono_set
          Ioo_subset_Ioc_self
      have hdom : Integrable (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
          (‖posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out‖ * M *
            p.1 ^ (ε - 1)) *
          ‖posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) p.2‖)
          ((volume.restrict (Ioo 0 (upperDeltaOut U t_out))).prod
            (volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}))) :=
        (hr_int.const_mul _).mul_prod hint_in.norm
      refine Integrable.mono' hdom ?_ ?_
      · have hmeas_K_in : AEStronglyMeasurable
            (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
              posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) p.2)
            ((volume.restrict (Ioo 0 (upperDeltaOut U t_out))).prod
              (volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}))) :=
          hint_in.aestronglyMeasurable.comp_snd
        have hcont_rest : ContinuousOn
            (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
              (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((p.2 u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
              ((p.1 : ℝ) : ℂ) ^ ((ε : ℂ) - 1) *
              upperRemFactor U m p₀ t_out p.2 p.1)
            (Ioo 0 (upperDeltaOut U t_out) ×ˢ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}) := by
          have hrem_swap : ContinuousOn
              (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦ upperRemFactor U m p₀ t_out p.2 p.1)
              (Ioo 0 (upperDeltaOut U t_out) ×ˢ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}) := by
            intro ⟨r, s⟩ ⟨hr, hs⟩
            exact ContinuousWithinAt.comp (x := (r, s)) (f := Prod.swap)
              (continuousOn_upperRemFactor_prod U m p₀ ht_out (s, r) ⟨hs, hr⟩)
              continuous_swap.continuousWithinAt
              (fun ⟨r', s'⟩ ⟨hr', hs'⟩ ↦ ⟨hs', hr'⟩)
          have hs_prod : ContinuousOn
              (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
                ∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((p.2 u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹))
              (Ioo 0 (upperDeltaOut U t_out) ×ˢ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}) := by
            intro ⟨r, s⟩ ⟨_, hs⟩
            refine (continuousAt_finset_prod' (α := ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ)) Finset.univ
              fun u _ ↦ ?_).continuousWithinAt
            have h1 : ContinuousAt (fun x : ℝ ↦ ((x : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) (s u) :=
              Complex.continuousAt_ofReal_cpow_const _ _
                (Or.inr ((MultipleZeta.mem_orderPolytope_iff.mp hs).1 u).1.ne')
            exact ContinuousAt.comp (x := (r, s))
              (f := fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦ p.2 u)
              h1 ((continuous_apply u).continuousAt.comp continuousAt_snd)
          have hr_pow : ContinuousOn
              (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦ ((p.1 : ℝ) : ℂ) ^ ((ε : ℂ) - 1))
              (Ioo 0 (upperDeltaOut U t_out) ×ˢ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}) := by
            intro ⟨r, s⟩ ⟨hr, _⟩
            exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hr.1.ne')).comp
              continuousAt_fst).continuousWithinAt
          exact (hs_prod.mul hr_pow).mul hrem_swap
        have hmeas_rest : AEStronglyMeasurable
            (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
              (∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((p.2 u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
              ((p.1 : ℝ) : ℂ) ^ ((ε : ℂ) - 1) *
              upperRemFactor U m p₀ t_out p.2 p.1)
            ((volume.restrict (Ioo 0 (upperDeltaOut U t_out))).prod
              (volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}))) := by
          rw [Measure.prod_restrict]
          exact hcont_rest.aestronglyMeasurable (measurableSet_Ioo.prod (measurableSet_orderPolytope _))
        have hfull : AEStronglyMeasurable
            (fun p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ) ↦
              (posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out *
                posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) p.2) *
              ((∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((p.2 u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
                ((p.1 : ℝ) : ℂ) ^ ((ε : ℂ) - 1) *
                upperRemFactor U m p₀ t_out p.2 p.1))
            ((volume.restrict (Ioo 0 (upperDeltaOut U t_out))).prod
              (volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}))) :=
          (hmeas_K_in.const_mul _).mul hmeas_rest
        exact hfull.congr (ae_of_all _ fun ⟨r, s⟩ ↦ by
          simp only [Function.uncurry, mul_assoc])
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_orderPolytope _))] with ⟨r, s⟩ ⟨hr, hs⟩
        simp only [Function.uncurry, norm_mul]
        have hs_prod_le : ‖∏ u : {u : P // u ∈ U ∧ u ≠ m},
            ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)‖ ≤ 1 := by
          rw [norm_prod]
          have hterm : ∀ u : {u : P // u ∈ U ∧ u ≠ m},
              ‖((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)‖ ≤ 1 := fun u ↦ by
            have hsu := (MultipleZeta.mem_orderPolytope_iff.mp hs).1 u
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hsu.1]
            have hre_nonneg : 0 ≤ ((ε : ℂ) * (U.card : ℂ)⁻¹).re := by
              have : ((ε : ℂ) * (U.card : ℂ)⁻¹) = (((ε * (U.card : ℝ)⁻¹ : ℝ) : ℂ)) := by
                push_cast; rfl
              rw [this, Complex.ofReal_re]; positivity
            exact Real.rpow_le_one hsu.1.le hsu.2.le hre_nonneg
          have hprod : ∀ (S : Finset {u : P // u ∈ U ∧ u ≠ m}),
              ∏ u ∈ S, ‖((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)‖ ≤ 1 := fun S ↦ by
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ih =>
              rw [Finset.prod_insert ha]
              exact mul_le_one₀ (hterm a) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) ih
          exact hprod Finset.univ
        have hr_norm : ‖((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1)‖ = r ^ (ε - 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hr.1]; simp
        have hrem := norm_upperRemainder_le U m p₀ ht_out hs hr.1 hr.2
        have hr_pow_nonneg : 0 ≤ r ^ (ε - 1) := Real.rpow_nonneg hr.1.le _
        rw [hr_norm]
        calc ‖posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out‖ *
              ‖posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s‖ *
              ‖∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)‖ *
              r ^ (ε - 1) * ‖upperRemFactor U m p₀ t_out s r‖
            ≤ ‖posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out‖ *
              ‖posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s‖ *
              1 * r ^ (ε - 1) * M := by gcongr
          _ = (‖posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out‖ * M *
                r ^ (ε - 1)) *
              ‖posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s‖ := by ring
    rw [MeasureTheory.integral_integral_swap hprod_int, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_orderPolytope _) fun s _ ↦ ?_
    simp only [g]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring
  -- Step 1: For every `ε > 0`, rewrite `(ε : ℂ) * ∫ t in upperSectorSet U m, K_{p₀ + ε v}(t)`
  -- as `∫ t_out in OP_out, K_out(t_out) * ∫ s in OP_in, K_in(s) * g ε t_out s`
  have hrewrite : ∀ ε : ℝ, 0 < ε →
      (ε : ℂ) * ∫ t in upperSectorSet U m,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) t =
      ∫ t_out in MultipleZeta.orderPolytope {x : P // x ∉ U},
        posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out *
        (∫ s in MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m},
          posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s *
          g ε t_out s) := by
    intro ε hε
    have hp_tube : p₀ + (ε : ℂ) • upperTransverseDir U ∈ posetSelbergTube P :=
      upperAddTransverse_mem_tube U hU p₀ h0 hpos hε
    have hint_K : IntegrableOn
        (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U))
        (upperSectorSet U m) volume :=
      ((integrableOn_orderPolytope_selbergℂ_iff _).mpr hp_tube).mono_set (fun t ht ↦ ht.1.1)
    have hmp := volume_preserving_upperSplitEquiv U m hmU
    have hpush : ∫ t in upperSectorSet U m,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) t =
        ∫ q, E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q)) q := by
      rw [← integral_indicator (measurableSet_upperSectorSet U m)]
      have h1 := hmp.integral_comp e.measurableEmbedding
        (E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q)))
      rw [← h1]
      congr 1; funext t
      by_cases ht : t ∈ upperSectorSet U m
      · have hte : e t ∈ E := by simp [E, e, ht]
        simp [ht, hte, e]
      · have hte : e t ∉ E := by simp [E, e, ht]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hte]
    have hint_E : Integrable
        (E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))) := by
      have h1 : Integrable ((upperSectorSet U m).indicator
          (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U))) :=
        (integrable_indicator_iff (measurableSet_upperSectorSet U m)).mpr hint_K
      have h2 := (hmp.integrable_comp_emb e.measurableEmbedding (g := E.indicator
        (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q)))).mp
      refine h2 ?_
      convert h1 using 1
      funext t
      by_cases ht : t ∈ upperSectorSet U m
      · have hte : e t ∈ E := by simp [E, e, ht]
        simp [ht, hte, e]
      · have hte : e t ∉ E := by simp [E, e, ht]
        simp only [Function.comp_apply]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hte]
    rw [hpush, Measure.volume_eq_prod]
    have hint_E' : Integrable
        (E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q)))
        (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [MeasureTheory.integral_prod _ hint_E', ← integral_const_mul]
    have hae_inner := ((MeasureTheory.integrable_prod_iff hint_E'.aestronglyMeasurable).mp hint_E').1
    rw [← integral_indicator (measurableSet_orderPolytope _)]
    refine integral_congr_ae ?_
    filter_upwards [hae_inner] with t_out hinner_int
    by_cases ht_out : t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U}
    · simp only [Set.indicator_of_mem ht_out]
      exact hinner_eq hε ht_out hinner_int
    · simp only [Set.indicator_of_notMem ht_out]
      have hzero : ∀ p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ),
          E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))
            (t_out, p) = 0 := by
        rintro ⟨r, t_in⟩
        simp [E, e, upperSplitEquiv_symm_eq, mem_upperSectorSet_iff_split U hU hm, ht_out]
      simp_rw [hzero]
      simp
  -- Step 2: Uniform bound and pointwise limit on `g ε t_out s`
  have hg_bound : ∀ {ε : ℝ}, 0 < ε →
      ∀ {t_out : {x : P // x ∉ U} → ℝ}, t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U} →
      ∀ {s : {u : P // u ∈ U ∧ u ≠ m} → ℝ}, s ∈ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m} →
      ‖g ε t_out s‖ ≤ M := by
    intro ε hε t_out ht_out s hs
    have hδ_pos : 0 < upperDeltaOut U t_out :=
      upperDeltaOut_pos U fun v ↦ ((MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v).1
    have hδ_le_one : upperDeltaOut U t_out ≤ 1 :=
      (upperDeltaOut_le_half U t_out).trans (by norm_num)
    have hs_prod_le : ‖∏ u : {u : P // u ∈ U ∧ u ≠ m},
        ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_prod]
      have hterm : ∀ u : {u : P // u ∈ U ∧ u ≠ m},
          ‖((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)‖ ≤ 1 := fun u ↦ by
        have hsu := (MultipleZeta.mem_orderPolytope_iff.mp hs).1 u
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hsu.1]
        have hre_nonneg : 0 ≤ ((ε : ℂ) * (U.card : ℂ)⁻¹).re := by
          have : ((ε : ℂ) * (U.card : ℂ)⁻¹) = (((ε * (U.card : ℝ)⁻¹ : ℝ) : ℂ)) := by
            push_cast; rfl
          rw [this, Complex.ofReal_re]; positivity
        exact Real.rpow_le_one hsu.1.le hsu.2.le hre_nonneg
      have hprod : ∀ (S : Finset {u : P // u ∈ U ∧ u ≠ m}),
          ∏ u ∈ S, ‖((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)‖ ≤ 1 := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          exact mul_le_one₀ (hterm a) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) ih
      exact hprod Finset.univ
    have hint_r_le : ‖(ε : ℂ) * ∫ r in Ioo 0 (upperDeltaOut U t_out),
        ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out s r‖ ≤ M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have hle : ‖∫ r in Ioo 0 (upperDeltaOut U t_out),
          ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out s r‖ ≤
          ∫ r in Ioo 0 (upperDeltaOut U t_out), M * r ^ (ε - 1) := by
        refine norm_integral_le_of_norm_le
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε - 1) |>.1
            |>.mono_set Ioo_subset_Ioc_self).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_upperRemainder_le U m p₀ ht_out hs hr.1 hr.2)
          (Real.rpow_nonneg hr.1.le _)
      have hrpow_val : ∫ r in Ioo 0 (upperDeltaOut U t_out), r ^ (ε - 1) =
          (upperDeltaOut U t_out) ^ ε / ε := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hδ_pos.le,
          integral_rpow (Or.inl (by linarith : -1 < ε - 1))]
        simp [Real.zero_rpow hε.ne']
      calc ε * ‖∫ r in Ioo 0 (upperDeltaOut U t_out),
            ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out s r‖
          ≤ ε * ∫ r in Ioo 0 (upperDeltaOut U t_out), M * r ^ (ε - 1) :=
            mul_le_mul_of_nonneg_left hle hε.le
        _ = ε * (M * ((upperDeltaOut U t_out) ^ ε / ε)) := by rw [integral_const_mul, hrpow_val]
        _ = M * (upperDeltaOut U t_out) ^ ε := by field_simp [hε.ne']
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one hδ_pos.le hδ_le_one hε.le) hM
        _ = M := mul_one M
    change ‖(∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) *
        ((ε : ℂ) * ∫ r in Ioo 0 (upperDeltaOut U t_out),
          ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out s r)‖ ≤ M
    rw [norm_mul]
    calc ‖∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)‖ *
          ‖(ε : ℂ) * ∫ r in Ioo 0 (upperDeltaOut U t_out),
            ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out s r‖
        ≤ 1 * M := mul_le_mul hs_prod_le hint_r_le (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hg_tendsto : ∀ {t_out : {x : P // x ∉ U} → ℝ},
      t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U} →
      ∀ {s : {u : P // u ∈ U ∧ u ≠ m} → ℝ},
      s ∈ MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m} →
      Tendsto (fun ε : ℝ ↦ g ε t_out s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro t_out ht_out s hs
    have hδ_pos : 0 < upperDeltaOut U t_out :=
      upperDeltaOut_pos U fun v ↦ ((MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v).1
    have hprod_lim : Tendsto
        (fun ε : ℝ ↦ ∏ u : {u : P // u ∈ U ∧ u ≠ m},
          ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : (1 : ℂ) = ∏ _u : {u : P // u ∈ U ∧ u ≠ m}, (1 : ℂ) := by simp
      rw [h1]
      refine tendsto_finset_prod' _ fun u _ ↦ ?_
      have hsu_pos : 0 < s u := ((MultipleZeta.mem_orderPolytope_iff.mp hs).1 u).1
      have hsu_ne : ((s u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsu_pos.ne'
      have hcont_cpow : ContinuousAt (fun ε : ℝ ↦ ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) 0 := by
        have heq : (fun ε : ℝ ↦ ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) =
            fun ε : ℝ ↦ Complex.exp (Complex.log ((s u : ℝ) : ℂ) * ((ε : ℂ) * (U.card : ℂ)⁻¹)) := by
          ext ε; exact Complex.cpow_def_of_ne_zero hsu_ne _
        rw [heq]
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).continuousAt
      simpa using hcont_cpow.tendsto.mono_left nhdsWithin_le_nhds
    have hint_lim : Tendsto
        (fun ε : ℝ ↦ (ε : ℂ) * ∫ r in Ioo 0 (upperDeltaOut U t_out),
          ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out s r)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h := eps_mul_integral_rpow_mul_tendsto hδ_pos hM
        (continuousOn_upperRemainder U m p₀ ht_out hs)
        (fun r hr ↦ norm_upperRemainder_le U m p₀ ht_out hs hr.1 hr.2)
      rwa [upperRemainder_zero] at h
    simpa [g] using hprod_lim.mul hint_lim
  -- Step 3: Inner dominated convergence on `s ∈ orderPolytope Pin` for each `t_out ∈ orderPolytope Pout`
  have hinner_tendsto : ∀ {t_out : {x : P // x ∉ U} → ℝ},
      t_out ∈ MultipleZeta.orderPolytope {x : P // x ∉ U} →
      Tendsto
        (fun ε : ℝ ↦ ∫ s in MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m},
          posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s * g ε t_out s)
        (𝓝[>] (0 : ℝ))
        (𝓝 (posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))) := by
    intro t_out ht_out
    unfold posetSelbergIntegralℂ
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s ↦ ‖posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s‖ * M)
      ?_ ?_ (hint_in.norm.mul_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      -- Measurability of `s ↦ K_in(s) * g ε t_out s`
      have hmeas_g : AEStronglyMeasurable (fun s ↦ g ε t_out s)
          (volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m})) := by
        have hδ_pos : 0 < upperDeltaOut U t_out :=
          upperDeltaOut_pos U fun v ↦ ((MultipleZeta.mem_orderPolytope_iff.mp ht_out).1 v).1
        have hmeas_prod : AEStronglyMeasurable
            (fun s : {u : P // u ∈ U ∧ u ≠ m} → ℝ ↦
              ∏ u : {u : P // u ∈ U ∧ u ≠ m}, ((s u : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹))
            (volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m})) := by
          refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) (measurableSet_orderPolytope _)
          refine (continuousAt_finset_prod' (α := {u : P // u ∈ U ∧ u ≠ m} → ℝ) Finset.univ
            fun u _ ↦ ?_).continuousWithinAt
          have h1 : ContinuousAt (fun x : ℝ ↦ ((x : ℝ) : ℂ) ^ ((ε : ℂ) * (U.card : ℂ)⁻¹)) (s u) :=
            Complex.continuousAt_ofReal_cpow_const _ _
              (Or.inr ((MultipleZeta.mem_orderPolytope_iff.mp hs).1 u).1.ne')
          exact h1.comp (f := fun s : {u : P // u ∈ U ∧ u ≠ m} → ℝ ↦ s u)
            (continuous_apply u).continuousAt
        have hmeas_int : AEStronglyMeasurable
            (fun s : {u : P // u ∈ U ∧ u ≠ m} → ℝ ↦
              (ε : ℂ) * ∫ r in Ioo 0 (upperDeltaOut U t_out),
                ((r : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out s r)
            (volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m})) := by
          refine AEStronglyMeasurable.const_mul ?_ _
          refine AEStronglyMeasurable.integral_prod_right'
            (f := fun p : ({u : P // u ∈ U ∧ u ≠ m} → ℝ) × ℝ ↦
              ((p.2 : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out p.1 p.2)
            (μ := volume.restrict (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m}))
            (ν := volume.restrict (Ioo 0 (upperDeltaOut U t_out))) ?_
          rw [Measure.prod_restrict]
          have hcont : ContinuousOn
              (fun p : ({u : P // u ∈ U ∧ u ≠ m} → ℝ) × ℝ ↦
                ((p.2 : ℝ) : ℂ) ^ ((ε : ℂ) - 1) * upperRemFactor U m p₀ t_out p.1 p.2)
              (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m} ×ˢ Ioo 0 (upperDeltaOut U t_out)) := by
            have hr_pow : ContinuousOn
                (fun p : ({u : P // u ∈ U ∧ u ≠ m} → ℝ) × ℝ ↦ ((p.2 : ℝ) : ℂ) ^ ((ε : ℂ) - 1))
                (MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m} ×ˢ Ioo 0 (upperDeltaOut U t_out)) := by
              intro ⟨s, r⟩ ⟨_, hr⟩
              exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hr.1.ne')).comp
                continuousAt_snd).continuousWithinAt
            exact hr_pow.mul (continuousOn_upperRemFactor_prod U m p₀ ht_out)
          exact hcont.aestronglyMeasurable ((measurableSet_orderPolytope _).prod measurableSet_Ioo)
        exact hmeas_prod.mul hmeas_int
      exact hint_in.aestronglyMeasurable.mul hmeas_g
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem (measurableSet_orderPolytope _)] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg_bound hε ht_out hs) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (measurableSet_orderPolytope _)] with s hs
      simpa using tendsto_const_nhds.mul (hg_tendsto ht_out hs)
  -- Step 4: Outer dominated convergence on `t_out ∈ orderPolytope Pout`
  have houter_tendsto : Tendsto
      (fun ε : ℝ ↦ ∫ t_out in MultipleZeta.orderPolytope {x : P // x ∉ U},
        posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out *
        (∫ s in MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m},
          posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s *
          g ε t_out s))
      (𝓝[>] (0 : ℝ))
      (𝓝 (posetSelbergIntegralℂ {x : P // x ∉ U} (upperOuterParam U p₀) *
          posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))) := by
    have hlim_eq : posetSelbergIntegralℂ {x : P // x ∉ U} (upperOuterParam U p₀) *
        posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) =
        ∫ t_out in MultipleZeta.orderPolytope {x : P // x ∉ U},
          posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out *
          posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) := by
      unfold posetSelbergIntegralℂ
      rw [integral_mul_const]
    rw [hlim_eq]
    let C_in : ℝ := ∫ s in MultipleZeta.orderPolytope {u : P // u ∈ U ∧ u ≠ m},
      ‖posetSelbergKernelℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) s‖ * M
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun t_out ↦
        ‖posetSelbergKernelℂ {x : P // x ∉ U} (upperOuterParam U p₀) t_out‖ * C_in)
      ?_ ?_ (hint_out.norm.mul_const C_in) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      -- Measurability of `t_out ↦ K_out(t_out) * ∫ s, K_in(s) * g ε t_out s` follows from `hrewrite`!
      -- Even better: show `t_out ↦ ∫ s, K_in(s) * g ε t_out s` is AEStronglyMeasurable directly
      -- since it equals a.e. `t_out ↦ (ε : ℂ) * ∫ p, E.indicator ... (t_out, p) / K_out(t_out)` or directly via `integral_prod_right'`!
      have hhp_tube : p₀ + (ε : ℂ) • upperTransverseDir U ∈ posetSelbergTube P :=
        upperAddTransverse_mem_tube U hU p₀ h0 hpos hε
      have hint_K : IntegrableOn
          (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U))
          (upperSectorSet U m) volume :=
        ((integrableOn_orderPolytope_selbergℂ_iff _).mpr hhp_tube).mono_set (fun t ht ↦ ht.1.1)
      let e := upperSplitEquiv U m hmU
      let E : Set (({x : P // x ∉ U} → ℝ) × (ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ))) :=
        e.symm ⁻¹' upperSectorSet U m
      have hmp := volume_preserving_upperSplitEquiv U m hmU
      have hint_E : Integrable
          (E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))) := by
        have h1 : Integrable ((upperSectorSet U m).indicator
            (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U))) :=
          (integrable_indicator_iff (measurableSet_upperSectorSet U m)).mpr hint_K
        refine (hmp.integrable_comp_emb e.measurableEmbedding (g := E.indicator
          (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q)))).mp ?_
        convert h1 using 1
        funext t
        by_cases ht : t ∈ upperSectorSet U m
        · have hte : e t ∈ E := by simp [E, e, ht]
          simp [ht, hte, e]
        · have hte : e t ∉ E := by simp [E, e, ht]
          simp only [Function.comp_apply]
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hte]
      have hint_E' : Integrable
          (E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q)))
          (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
      have hae_inner := ((MeasureTheory.integrable_prod_iff hint_E'.aestronglyMeasurable).mp hint_E').1
      have hmeas_E : AEStronglyMeasurable
          (fun t_out ↦ (ε : ℂ) * ∫ p : ℝ × ({u : P // u ∈ U ∧ u ≠ m} → ℝ),
            E.indicator (fun q ↦ posetSelbergKernelℂ P (p₀ + (ε : ℂ) • upperTransverseDir U) (e.symm q))
              (t_out, p))
          (volume.restrict (MultipleZeta.orderPolytope {x : P // x ∉ U})) :=
        (hint_E'.aestronglyMeasurable.integral_prod_right'.const_mul _).mono_measure
          Measure.restrict_le_self
      refine hmeas_E.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderPolytope _),
        ae_restrict_of_ae hae_inner] with t_out ht_out hinner_int
      exact hinner_eq hε ht_out hinner_int
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem (measurableSet_orderPolytope _)] with t_out ht_out
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine norm_integral_le_of_norm_le (hint_in.norm.mul_const M) ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderPolytope _)] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg_bound hε ht_out hs) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (measurableSet_orderPolytope _)] with t_out ht_out
      exact tendsto_const_nhds.mul (hinner_tendsto ht_out)
  refine houter_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hrewrite ε hε).symm

/-- **Main Theorem 3a (Upper Wall Residue Value)**: at any interior point `p₀` of the upper-set
wall `L_U^up(p₀) = 0`, the residue value `wallResidueValue (Wall.upper U hU) p₀` equals the
outer integral over `{x // x ∉ U}` times the sum over minimal elements `m ∈ upperMinFinset U`
of the inner integrals over `{u // u ∈ U ∧ u ≠ m}`. -/
theorem wallResidueValue_upper {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.upper U hU) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.upper U hU → 0 < (wallFunctional w p₀).re) :
    wallResidueValue (Wall.upper U hU) p₀ =
      posetSelbergIntegralℂ {x : P // x ∉ U} (upperOuterParam U p₀) *
      ∑ m ∈ upperMinFinset U,
        posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) := by
  let v := upperTransverseDir U
  have hv1 : wallFunctional (Wall.upper U hU) (p₀ + v) = 1 :=
    wallFunctional_upper_add_transverse U hU p₀ h0
  have hmem_tube : ∀ ε : ℝ, 0 < ε → p₀ + (ε : ℂ) • v ∈ posetSelbergTube P := fun ε hε ↦
    upperAddTransverse_mem_tube U hU p₀ h0 hpos hε
  -- Tail limit = 0
  let S_tail : Set (P → ℝ) :=
    {t | t ∈ MultipleZeta.orderPolytope P ∧ ∃ x ∈ U, upperDelta U t ≤ t x}
  have htail_meas : MeasurableSet S_tail := by
    have heq : S_tail = MultipleZeta.orderPolytope P \ upperMainSet U := by
      ext t
      simp only [S_tail, upperMainSet, Set.mem_diff, Set.mem_setOf_eq, not_and, not_forall, not_lt]
      tauto
    rw [heq]
    exact (measurableSet_orderPolytope _).diff (measurableSet_upperMainSet U)
  have htail_int : IntegrableOn (posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re)
      (fun x ↦ (p₀.2.1 x).re) (fun x y ↦ (p₀.2.2 x y).re)) S_tail :=
    integrableOn_tail_of_single_wall_zero (Wall.upper U hU) p₀ h0 hpos
      S_tail htail_meas (fun t ht ↦ ht.1)
      (1 / (2 * (U.card : ℝ))) (by have hUc : (0 : ℝ) < U.card := Nat.cast_pos.mpr (Finset.mem_filter.mp hU).2.1.card_pos; positivity)
      (fun e T u hu ht i hwi ↦ upper_tail_bst_sep U hU e T u hu ht i hwi)
  have htail_tendsto : Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) * ∫ t in S_tail,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_eps_mul_integral_tail_zero p₀ v (upperTransverseDir_re_nonneg U)
      S_tail (fun t ht ↦ ht.1) htail_int
  -- Main limit = ∑_{m ∈ upperMinFinset U} I_out * I_in(m)
  have hmain_tendsto : Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) * ∫ t in upperMainSet U,
        posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v) t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (posetSelbergIntegralℂ {x : P // x ∉ U} (upperOuterParam U p₀) *
          ∑ m ∈ upperMinFinset U,
            posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))) := by
    have hsum_tendsto : Tendsto
        (fun ε : ℝ ↦ ∑ m ∈ upperMinFinset U,
          (ε : ℂ) * ∫ t in upperSectorSet U m,
            posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v) t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ m ∈ upperMinFinset U,
          posetSelbergIntegralℂ {x : P // x ∉ U} (upperOuterParam U p₀) *
          posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))) :=
      tendsto_finset_sum' _ fun m hm ↦ upperSector_integral_tendsto U hU hm h0 hpos
    rw [← Finset.mul_sum] at hsum_tendsto
    refine hsum_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint_OP : IntegrableOn (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v))
        (MultipleZeta.orderPolytope P) volume :=
      (integrableOn_orderPolytope_selbergℂ_iff _).mpr (hmem_tube ε hε)
    rw [← Finset.mul_sum]
    congr 1
    rw [setIntegral_congr_set (upperMain_ae_partition U hU)]
    convert (MeasureTheory.integral_biUnion_finset (upperMinFinset U)
      (fun m _ ↦ measurableSet_upperSectorSet U m)
      (fun m₁ hm₁ m₂ hm₂ hne ↦ Set.disjoint_left.mpr fun t h1 h2 ↦
        not_lt.mpr (h1.2 m₂ (by simpa [upperMinFinset] using hm₂ : m₂ ∈ U ∧ _).1 hne.symm).le
          (h2.2 m₁ (by simpa [upperMinFinset] using hm₁ : m₁ ∈ U ∧ _).1 hne))
      (fun m _ ↦ hint_OP.mono_set (fun t ht ↦ ht.1.1))).symm
  -- Combine main + tail = full `orderPolytope P`
  have hfull_tendsto : Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) * posetSelbergIntegralℂ P (p₀ + (ε : ℂ) • v))
      (𝓝[>] (0 : ℝ))
      (𝓝 (posetSelbergIntegralℂ {x : P // x ∉ U} (upperOuterParam U p₀) *
          ∑ m ∈ upperMinFinset U,
            posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))) := by
    have hadd := hmain_tendsto.add htail_tendsto
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint_OP : IntegrableOn (posetSelbergKernelℂ P (p₀ + (ε : ℂ) • v))
        (MultipleZeta.orderPolytope P) volume :=
      (integrableOn_orderPolytope_selbergℂ_iff _).mpr (hmem_tube ε hε)
    have hunion : MultipleZeta.orderPolytope P = upperMainSet U ∪ S_tail := by
      ext t; simp only [Set.mem_union, upperMainSet, S_tail, Set.mem_setOf_eq]
      constructor
      · intro ht
        by_cases h : ∀ u ∈ U, t u < upperDelta U t
        · exact Or.inl ⟨ht, h⟩
        · push_neg at h; exact Or.inr ⟨ht, h⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hdisj : Disjoint (upperMainSet U) S_tail :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ by
        obtain ⟨x, hxU, hxge⟩ := h2.2
        exact not_lt.mpr hxge (h1.2 x hxU)
    unfold posetSelbergIntegralℂ
    rw [hunion, setIntegral_union hdisj htail_meas
      (hint_OP.mono_set (fun t ht ↦ ht.1))
      (hint_OP.mono_set (fun t ht ↦ ht.1)), mul_add]
  exact wallResidueValue_eq_of_real_limit (Wall.upper U hU) p₀ v _ h0 hpos hv1 hfull_tendsto

/-- **Main Theorem 3a (Upper Wall Complex Transverse Residue)**: for any interior point `p₀` of
the upper-set wall `L_U^up(p₀) = 0` and any transverse complex direction `v` with
`L_U^up(p₀ + v) ≠ 0`, `L_U^up(p₀ + z v) * I_P^ext(p₀ + z v)` converges to the exact residue
factorization as `z → 0` (`z ≠ 0`). -/
theorem posetSelberg_residue_upper {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (U : Finset P) (hU : U ∈ upperWalls P)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.upper U hU) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.upper U hU → 0 < (wallFunctional w p₀).re)
    {v : ParamSpace P} (hv : wallFunctional (Wall.upper U hU) (p₀ + v) ≠ 0) :
    Tendsto
      (fun z : ℂ ↦ wallFunctional (Wall.upper U hU) (p₀ + z • v) *
        posetSelbergExt P (p₀ + z • v))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (posetSelbergIntegralℂ {x : P // x ∉ U} (upperOuterParam U p₀) *
          ∑ m ∈ upperMinFinset U,
            posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))) := by
  rw [← wallResidueValue_upper U hU h0 hpos]
  exact tendsto_wall_mul_posetSelbergExt (Wall.upper U hU) p₀ v h0 hpos hv

end UpperWallResidue

end PosetSelbergMeromorphic
