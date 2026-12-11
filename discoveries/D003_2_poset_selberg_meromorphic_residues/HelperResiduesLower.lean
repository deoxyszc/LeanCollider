import HelperResiduesBase

/-!
# Order-Duality and Main Theorem 3b (Lower-Set Wall Residue)

We prove exact `Pᵒᵈ` duality for `posetSelbergIntegralℂ`, `posetSelbergEntire`, and
`posetSelbergExt`, and deduce Main Theorem 3b (`posetSelberg_residue_lower`) directly from
Main Theorem 3a (`posetSelberg_residue_upper`).
-/

open scoped BigOperators Topology
open MeasureTheory Set Filter

namespace PosetSelbergMeromorphic

/-! ### Section 1: Order-isomorphism invariance and `Pᵒᵈ` duality -/

/-- Pullback of parameters along an equivalence `e : Q ≃ P`. -/
def reindexParam {P Q : Type*} (e : Q ≃ P) (p : ParamSpace P) : ParamSpace Q :=
  (fun q ↦ p.1 (e q), fun q ↦ p.2.1 (e q), fun q₁ q₂ ↦ p.2.2 (e q₁) (e q₂))

lemma posetSelbergIntegralℂ_orderIso {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : Q ≃o P) (p : ParamSpace P) :
    posetSelbergIntegralℂ Q (reindexParam e.toEquiv p) = posetSelbergIntegralℂ P p := by
  unfold posetSelbergIntegralℂ
  let me : (Q → ℝ) ≃ᵐ (P → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.toEquiv
  have hmp : MeasurePreserving me volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e.toEquiv
  have hme_apply : ∀ (t : Q → ℝ) (q : Q), me t (e q) = t q := fun t q ↦ by
    simpa [me, MeasurableEquiv.coe_piCongrLeft] using
      Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e.toEquiv t q
  have hme_symm : ∀ (t : Q → ℝ) (x : P), me t x = t (e.symm x) := fun t x ↦ by
    simpa using hme_apply t (e.symm x)
  have himg : me ⁻¹' MultipleZeta.orderPolytope P = MultipleZeta.orderPolytope Q := by
    ext t
    simp only [Set.mem_preimage, MultipleZeta.mem_orderPolytope_iff]
    constructor
    · rintro ⟨hb, ho⟩
      refine ⟨fun q ↦ ?_, fun q₁ q₂ hlt ↦ ?_⟩
      · simpa [hme_apply] using hb (e q)
      · have := ho (e q₁) (e q₂) (e.strictMono hlt)
        simpa [hme_apply] using this
    · rintro ⟨hb, ho⟩
      refine ⟨fun x ↦ ?_, fun x y hlt ↦ ?_⟩
      · simpa [hme_symm] using hb (e.symm x)
      · have := ho (e.symm x) (e.symm y) (e.symm.strictMono hlt)
        simpa [hme_symm] using this
  rw [← hmp.setIntegral_preimage_emb me.measurableEmbedding _ (MultipleZeta.orderPolytope P), himg]
  refine setIntegral_congr_fun (measurableSet_orderPolytope Q) fun t _ ↦ ?_
  unfold posetSelbergKernelℂ reindexParam
  congr 1
  · refine Fintype.prod_equiv e.toEquiv _ _ fun q ↦ ?_
    simp [hme_apply]
  · refine Finset.prod_bij (fun pq _ ↦ (e pq.1, e pq.2)) ?_ ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hpq ⊢
      exact fun h ↦ hpq (e.injective h)
    · intro pq₁ _ pq₂ _ h
      ext
      · exact e.injective (congrArg Prod.fst h)
      · exact e.injective (congrArg Prod.snd h)
    · intro xy hxy
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hxy
      refine ⟨(e.symm xy.1, e.symm xy.2), ?_, by simp⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact fun h ↦ hxy (e.symm.injective h)
    · intro pq _
      simp [hme_apply]

/-- Parameter duality `ParamSpace P → ParamSpace Pᵒᵈ` swapping `a ↔ b`. -/
def dualParam {P : Type*} (p : ParamSpace P) : ParamSpace Pᵒᵈ :=
  (fun x ↦ p.2.1 (OrderDual.ofDual x),
   fun x ↦ p.1 (OrderDual.ofDual x),
   fun x y ↦ p.2.2 (OrderDual.ofDual x) (OrderDual.ofDual y))

lemma dualParam_add {P : Type*} (p q : ParamSpace P) :
    dualParam (p + q) = dualParam p + dualParam q := rfl

lemma dualParam_smul {P : Type*} (z : ℂ) (p : ParamSpace P) :
    dualParam (z • p) = z • dualParam p := rfl

lemma differentiable_dualParam {P : Type*} [Fintype P] :
    Differentiable ℂ (dualParam (P := P)) := by
  intro p
  have h1 : Differentiable ℂ (fun q : ParamSpace P ↦ q.1) := differentiable_fst
  have h2 : Differentiable ℂ (fun q : ParamSpace P ↦ q.2.1) :=
    differentiable_fst.comp differentiable_snd
  have h3 : Differentiable ℂ (fun q : ParamSpace P ↦ q.2.2) :=
    differentiable_snd.comp differentiable_snd
  refine DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk ?_ ?_)
  · exact differentiableAt_pi.mpr fun x ↦ (differentiable_pi.mp h2 (OrderDual.ofDual x)) p
  · exact differentiableAt_pi.mpr fun x ↦ (differentiable_pi.mp h1 (OrderDual.ofDual x)) p
  · exact differentiableAt_pi.mpr fun x ↦ differentiableAt_pi.mpr fun y ↦
      (differentiable_pi.mp (differentiable_pi.mp h3 (OrderDual.ofDual x)) (OrderDual.ofDual y)) p

/-- Time-reversal measurable equivalence `(P → ℝ) ≃ᵐ (Pᵒᵈ → ℝ)` sending `t ↦ (1 - t ∘ ofDual)`. -/
noncomputable def dualTimeEquiv (P : Type*) [Fintype P] : (P → ℝ) ≃ᵐ (Pᵒᵈ → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) OrderDual.toDual).trans
    (MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.subLeft (1 : ℝ))

lemma dualTimeEquiv_apply {P : Type*} [Fintype P] (t : P → ℝ) (x : Pᵒᵈ) :
    dualTimeEquiv P t x = 1 - t (OrderDual.ofDual x) := by
  have h : (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) OrderDual.toDual) t x =
      t (OrderDual.ofDual x) := by
    simpa [MeasurableEquiv.coe_piCongrLeft] using
      Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) OrderDual.toDual t (OrderDual.ofDual x)
  change 1 - (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) OrderDual.toDual) t x = _
  rw [h]

lemma measurePreserving_dualTimeEquiv (P : Type*) [Fintype P] :
    MeasurePreserving (dualTimeEquiv P) volume volume := by
  unfold dualTimeEquiv
  exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      MeasureTheory.Measure.measurePreserving_sub_left volume (1 : ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) OrderDual.toDual)

lemma dualTimeEquiv_preimage_orderPolytope (P : Type*) [Fintype P] [PartialOrder P] :
    dualTimeEquiv P ⁻¹' MultipleZeta.orderPolytope Pᵒᵈ = MultipleZeta.orderPolytope P := by
  ext t
  simp only [Set.mem_preimage, MultipleZeta.mem_orderPolytope_iff, dualTimeEquiv_apply]
  constructor
  · rintro ⟨hb, ho⟩
    refine ⟨fun x ↦ ?_, fun x y hlt ↦ ?_⟩
    · have h := hb (OrderDual.toDual x)
      simp only [OrderDual.ofDual_toDual, Set.mem_Ioo] at h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · have h := ho (OrderDual.toDual y) (OrderDual.toDual x) (OrderDual.toDual_lt_toDual.mpr hlt)
      simp only [OrderDual.ofDual_toDual] at h
      linarith
  · rintro ⟨hb, ho⟩
    refine ⟨fun x ↦ ?_, fun x y hlt ↦ ?_⟩
    · have h := hb (OrderDual.ofDual x)
      simp only [Set.mem_Ioo] at h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · have h := ho (OrderDual.ofDual y) (OrderDual.ofDual x) (OrderDual.ofDual_lt_ofDual.mp hlt)
      linarith

lemma posetSelbergKernelℂ_dual {P : Type*} [Fintype P] (p : ParamSpace P) (t : P → ℝ) :
    posetSelbergKernelℂ Pᵒᵈ (dualParam p) (dualTimeEquiv P t) = posetSelbergKernelℂ P p t := by
  unfold posetSelbergKernelℂ dualParam
  congr 1
  · refine Fintype.prod_equiv OrderDual.ofDual _ _ fun x ↦ ?_
    simp only [dualTimeEquiv_apply, sub_sub_cancel]
    ring
  · refine Finset.prod_bij (fun pq _ ↦ (OrderDual.ofDual pq.1, OrderDual.ofDual pq.2)) ?_ ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hpq ⊢
      exact fun h ↦ hpq (OrderDual.ofDual.injective h)
    · intro pq₁ _ pq₂ _ h
      ext
      · exact OrderDual.ofDual.injective (congrArg Prod.fst h)
      · exact OrderDual.ofDual.injective (congrArg Prod.snd h)
    · intro xy hxy
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hxy
      refine ⟨(OrderDual.toDual xy.1, OrderDual.toDual xy.2), ?_, by simp⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact fun h ↦ hxy (OrderDual.toDual.injective h)
    · intro pq _
      simp only [dualTimeEquiv_apply]
      congr 2
      have hsub : (1 - t (OrderDual.ofDual pq.1)) - (1 - t (OrderDual.ofDual pq.2)) =
          -(t (OrderDual.ofDual pq.1) - t (OrderDual.ofDual pq.2)) := by ring
      rw [hsub, abs_neg]

lemma posetSelbergIntegralℂ_dual {P : Type*} [Fintype P] [PartialOrder P] (p : ParamSpace P) :
    posetSelbergIntegralℂ Pᵒᵈ (dualParam p) = posetSelbergIntegralℂ P p := by
  unfold posetSelbergIntegralℂ
  rw [← (measurePreserving_dualTimeEquiv P).setIntegral_preimage_emb
    (dualTimeEquiv P).measurableEmbedding _ (MultipleZeta.orderPolytope Pᵒᵈ),
    dualTimeEquiv_preimage_orderPolytope P]
  exact setIntegral_congr_fun (measurableSet_orderPolytope P) fun t _ ↦
    posetSelbergKernelℂ_dual p t

open Classical in
/-- Bijection between irreducible walls of `P` and irreducible walls of `Pᵒᵈ`. -/
noncomputable def dualWallEquiv (P : Type*) [Fintype P] [PartialOrder P] : Wall P ≃ Wall Pᵒᵈ where
  toFun
    | Wall.upper U hU => Wall.lower (U.map OrderDual.toDual.toEmbedding) (by
        simp only [lowerWalls, Finset.mem_filter, Finset.mem_univ, true_and]
        have hU' := (Finset.mem_filter.mp hU).2
        refine ⟨hU'.1.map, fun x y hle hx ↦ ?_⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
        obtain ⟨u, hu, rfl⟩ := hx
        exact ⟨OrderDual.ofDual y, hU'.2 (OrderDual.ofDual_le_ofDual.mp hle) hu, by simp⟩)
    | Wall.lower D hD => Wall.upper (D.map OrderDual.toDual.toEmbedding) (by
        simp only [upperWalls, Finset.mem_filter, Finset.mem_univ, true_and]
        have hD' := (Finset.mem_filter.mp hD).2
        refine ⟨hD'.1.map, fun x y hle hx ↦ ?_⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
        obtain ⟨d, hd, rfl⟩ := hx
        exact ⟨OrderDual.ofDual y, hD'.2 (OrderDual.ofDual_le_ofDual.mp hle) hd, by simp⟩)
    | Wall.cvx K hK => Wall.cvx (K.map OrderDual.toDual.toEmbedding) (by
        simp only [cvxWalls, Finset.mem_filter, Finset.mem_univ, true_and]
        have hK' := (Finset.mem_filter.mp hK).2
        refine ⟨by simpa using hK'.1, ⟨fun x hx y hy z hz ↦ ?_⟩⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        have hmem : OrderDual.ofDual z ∈ Set.Icc b a :=
          ⟨OrderDual.ofDual_le_ofDual.mp hz.2, OrderDual.ofDual_le_ofDual.mp hz.1⟩
        exact ⟨OrderDual.ofDual z, hK'.2.out hb ha hmem, by simp⟩)
  invFun
    | Wall.upper U hU => Wall.lower (U.map OrderDual.ofDual.toEmbedding) (by
        simp only [lowerWalls, Finset.mem_filter, Finset.mem_univ, true_and]
        have hU' := (Finset.mem_filter.mp hU).2
        refine ⟨hU'.1.map, fun x y hle hx ↦ ?_⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
        obtain ⟨u, hu, rfl⟩ := hx
        exact ⟨OrderDual.toDual y, hU'.2 (OrderDual.toDual_le_toDual.mpr hle) hu, by simp⟩)
    | Wall.lower D hD => Wall.upper (D.map OrderDual.ofDual.toEmbedding) (by
        simp only [upperWalls, Finset.mem_filter, Finset.mem_univ, true_and]
        have hD' := (Finset.mem_filter.mp hD).2
        refine ⟨hD'.1.map, fun x y hle hx ↦ ?_⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
        obtain ⟨d, hd, rfl⟩ := hx
        exact ⟨OrderDual.toDual y, hD'.2 (OrderDual.toDual_le_toDual.mpr hle) hd, by simp⟩)
    | Wall.cvx K hK => Wall.cvx (K.map OrderDual.ofDual.toEmbedding) (by
        simp only [cvxWalls, Finset.mem_filter, Finset.mem_univ, true_and]
        have hK' := (Finset.mem_filter.mp hK).2
        refine ⟨by simpa using hK'.1, ⟨fun x hx y hy z hz ↦ ?_⟩⟩
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        have hmem : OrderDual.toDual z ∈ Set.Icc b a := ⟨hz.2, hz.1⟩
        exact ⟨OrderDual.toDual z, hK'.2.out hb ha hmem, by simp⟩)
  left_inv := fun w ↦ by
    cases w with
    | upper U hU => simp only [Wall.upper.injEq]; ext x; simp
    | lower D hD => simp only [Wall.lower.injEq]; ext x; simp
    | cvx K hK => simp only [Wall.cvx.injEq]; ext x; simp
  right_inv := fun w ↦ by
    cases w with
    | upper U hU => simp only [Wall.upper.injEq]; ext x; simp
    | lower D hD => simp only [Wall.lower.injEq]; ext x; simp
    | cvx K hK => simp only [Wall.cvx.injEq]; ext x; simp

lemma wallFunctional_dualWallEquiv {P : Type*} [Fintype P] [PartialOrder P]
    (w : Wall P) (p : ParamSpace P) :
    wallFunctional (dualWallEquiv P w) (dualParam p) = wallFunctional w p := by
  have hoff : ∀ S : Finset P,
      ∑ pq ∈ (S.map OrderDual.toDual.toEmbedding).offDiag,
          (dualParam p).2.2 pq.1 pq.2 =
      ∑ pq ∈ S.offDiag, p.2.2 pq.1 pq.2 := fun S ↦ by
    refine Finset.sum_bij (fun pq _ ↦ (OrderDual.ofDual pq.1, OrderDual.ofDual pq.2)) ?_ ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_offDiag, Finset.mem_map, Equiv.coe_toEmbedding] at hpq ⊢
      obtain ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩, hne⟩ := hpq
      refine ⟨by simpa [← hae] using ha, by simpa [← hbe] using hb, fun h ↦ hne (OrderDual.ofDual.injective h)⟩
    · intro pq₁ _ pq₂ _ h
      ext
      · exact OrderDual.ofDual.injective (congrArg Prod.fst h)
      · exact OrderDual.ofDual.injective (congrArg Prod.snd h)
    · intro xy hxy
      simp only [Finset.mem_offDiag] at hxy
      refine ⟨(OrderDual.toDual xy.1, OrderDual.toDual xy.2), ?_, by simp⟩
      simp only [Finset.mem_offDiag, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨⟨xy.1, hxy.1, rfl⟩, ⟨xy.2, hxy.2.1, rfl⟩, fun h ↦ hxy.2.2 (OrderDual.toDual.injective h)⟩
    · intro pq _; rfl
  cases w with
  | upper U hU =>
    simp only [dualWallEquiv, Equiv.coe_fn_mk, wallFunctional, lowerFunctional, upperFunctional,
      Finset.card_map]
    rw [hoff U]
    simp [Finset.sum_map, dualParam]
  | lower D hD =>
    simp only [dualWallEquiv, Equiv.coe_fn_mk, wallFunctional, lowerFunctional, upperFunctional,
      Finset.card_map]
    rw [hoff D]
    simp [Finset.sum_map, dualParam]
  | cvx K hK =>
    simp only [dualWallEquiv, Equiv.coe_fn_mk, wallFunctional, cvxFunctional,
      Finset.card_map, hoff]

lemma posetSelbergGammaProd_dual {P : Type*} [Fintype P] [PartialOrder P] (p : ParamSpace P) :
    posetSelbergGammaProd Pᵒᵈ (dualParam p) = posetSelbergGammaProd P p := by
  rw [posetSelbergGammaProd_eq_prod_wall, posetSelbergGammaProd_eq_prod_wall]
  rw [← (dualWallEquiv P).prod_comp]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [wallFunctional_dualWallEquiv]

lemma posetSelbergEntire_dual {P : Type*} [Fintype P] [PartialOrder P] (p : ParamSpace P) :
    posetSelbergEntire Pᵒᵈ (dualParam p) = posetSelbergEntire P p := by
  obtain ⟨F, ⟨hFd, hFeq⟩, hFuniq⟩ := existsUnique_entire_posetSelberg_regularization P
  have h1 : (fun q ↦ posetSelbergEntire Pᵒᵈ (dualParam q)) = F :=
    hFuniq _ ⟨(differentiable_posetSelbergEntire Pᵒᵈ).comp differentiable_dualParam, fun q hq ↦ by
      have hq' : dualParam q ∈ posetSelbergTube Pᵒᵈ := by
        have hwall : ∀ w' : Wall Pᵒᵈ, 0 < (wallFunctional w' (dualParam q)).re := fun w' ↦ by
          have h0 : 0 < (wallFunctional ((dualWallEquiv P).symm w') q).re := by
            cases (dualWallEquiv P).symm w' with
            | upper U hU => exact hq.1 U hU
            | lower D hD => exact hq.2.1 D hD
            | cvx K hK => exact hq.2.2 K hK
          rwa [← wallFunctional_dualWallEquiv, Equiv.apply_symm_apply] at h0
        exact ⟨fun U hU ↦ hwall (Wall.upper U hU),
          fun D hD ↦ hwall (Wall.lower D hD),
          fun K hK ↦ hwall (Wall.cvx K hK)⟩
      rw [← posetSelbergIntegralℂ_dual q, ← posetSelbergGammaProd_dual q]
      exact posetSelbergIntegralℂ_eq_entire_mul_gammaProd Pᵒᵈ hq'⟩
  have h2 : posetSelbergEntire P = F :=
    hFuniq _ ⟨differentiable_posetSelbergEntire P, fun q hq ↦
      posetSelbergIntegralℂ_eq_entire_mul_gammaProd P hq⟩
  rw [← h2] at h1
  exact congrFun h1 p

lemma posetSelbergExt_dual {P : Type*} [Fintype P] [PartialOrder P] (p : ParamSpace P) :
    posetSelbergExt Pᵒᵈ (dualParam p) = posetSelbergExt P p := by
  unfold posetSelbergExt
  rw [posetSelbergEntire_dual, posetSelbergGammaProd_dual]

/-! ### Section 2: Main Theorem 3b (Lower-Set Wall Complex Transverse Residue) -/

open Classical in
/-- Maximal elements of a lower set `D ⊆ P`. -/
noncomputable def lowerMaxFinset {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (D : Finset P) : Finset P :=
  D.filter fun m ↦ ∀ d ∈ D, m ≤ d → d = m

/-- Induced outer parameter on `P \ D` along the lower-set wall `L_D^{lo} = 0`. -/
def lowerOuterParam {P : Type*} (D : Finset P) (p₀ : ParamSpace P) :
    ParamSpace {x : P // x ∉ D} :=
  (fun x ↦ p₀.1 x.1,
   fun x ↦ p₀.2.1 x.1 + ∑ d ∈ D, (p₀.2.2 x.1 d + p₀.2.2 d x.1),
   fun x y ↦ p₀.2.2 x.1 y.1)

/-- Induced inner parameter on `D \ {m}` for a maximal element `m ∈ lowerMaxFinset D`. -/
def lowerInnerParam {P : Type*} (D : Finset P) (m : P) (p₀ : ParamSpace P) :
    ParamSpace {d : P // d ∈ D ∧ d ≠ m} :=
  (fun d ↦ p₀.2.2 m d.1 + p₀.2.2 d.1 m + 1,
   fun d ↦ p₀.2.1 d.1,
   fun d₁ d₂ ↦ p₀.2.2 d₁.1 d₂.1)

/-- **Main Theorem 3b (Lower Wall Complex Transverse Residue)**: for any interior point `p₀` of
the lower-set wall `L_D^{lo}(p₀) = 0` and any transverse complex direction `v` with
`L_D^{lo}(p₀ + v) ≠ 0`, `L_D^{lo}(p₀ + z v) * I_P^ext(p₀ + z v)` converges to the exact residue
factorization as `z → 0` (`z ≠ 0`). -/
theorem posetSelberg_residue_lower {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (D : Finset P) (hD : D ∈ lowerWalls P)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.lower D hD) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.lower D hD → 0 < (wallFunctional w p₀).re)
    {v : ParamSpace P} (hv : wallFunctional (Wall.lower D hD) (p₀ + v) ≠ 0) :
    Tendsto
      (fun z : ℂ ↦ wallFunctional (Wall.lower D hD) (p₀ + z • v) *
        posetSelbergExt P (p₀ + z • v))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (posetSelbergIntegralℂ {x : P // x ∉ D} (lowerOuterParam D p₀) *
          ∑ m ∈ lowerMaxFinset D,
            posetSelbergIntegralℂ {d : P // d ∈ D ∧ d ≠ m} (lowerInnerParam D m p₀))) := by
  classical
  let U : Finset Pᵒᵈ := D.map OrderDual.toDual.toEmbedding
  have hU : U ∈ upperWalls Pᵒᵈ := by
    simp only [upperWalls, Finset.mem_filter, Finset.mem_univ, true_and, U]
    have hD' := (Finset.mem_filter.mp hD).2
    refine ⟨hD'.1.map, fun x y hle hx ↦ ?_⟩
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx ⊢
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨OrderDual.ofDual y, hD'.2 (OrderDual.ofDual_le_ofDual.mp hle) hd, by simp⟩
  have hdw : dualWallEquiv P (Wall.lower D hD) = Wall.upper U hU := rfl
  have h0' : wallFunctional (Wall.upper U hU) (dualParam p₀) = 0 := by
    rw [← hdw, wallFunctional_dualWallEquiv, h0]
  have hpos' : ∀ w' : Wall Pᵒᵈ, w' ≠ Wall.upper U hU →
      0 < (wallFunctional w' (dualParam p₀)).re := by
    intro w' hw'
    have hne : (dualWallEquiv P).symm w' ≠ Wall.lower D hD := fun h ↦
      hw' (by rw [← (dualWallEquiv P).apply_symm_apply w', h, hdw])
    have := hpos ((dualWallEquiv P).symm w') hne
    rwa [← wallFunctional_dualWallEquiv, Equiv.apply_symm_apply] at this
  have hv' : wallFunctional (Wall.upper U hU) (dualParam p₀ + dualParam v) ≠ 0 := by
    rw [← dualParam_add, ← hdw, wallFunctional_dualWallEquiv]
    exact hv
  have hres := posetSelberg_residue_upper U hU h0' hpos' hv'
  -- Rewrite the LHS of `hres` back to `P`
  have hfun : (fun z : ℂ ↦ wallFunctional (Wall.upper U hU) (dualParam p₀ + z • dualParam v) *
        posetSelbergExt Pᵒᵈ (dualParam p₀ + z • dualParam v)) =
      (fun z : ℂ ↦ wallFunctional (Wall.lower D hD) (p₀ + z • v) *
        posetSelbergExt P (p₀ + z • v)) := by
    funext z
    rw [← dualParam_smul, ← dualParam_add, ← hdw, wallFunctional_dualWallEquiv, posetSelbergExt_dual]
  rw [hfun] at hres
  -- Rewrite the RHS of `hres` back to `P`
  have hout : posetSelbergIntegralℂ {x : Pᵒᵈ // x ∉ U} (upperOuterParam U (dualParam p₀)) =
      posetSelbergIntegralℂ {x : P // x ∉ D} (lowerOuterParam D p₀) := by
    let eOut : {x : Pᵒᵈ // x ∉ U} ≃o ({x : P // x ∉ D})ᵒᵈ :=
      { toFun := fun x ↦ OrderDual.toDual ⟨OrderDual.ofDual x.1, by
          intro hmem
          exact x.2 (Finset.mem_map.mpr ⟨OrderDual.ofDual x.1, hmem, by simp⟩)⟩
        invFun := fun x ↦ ⟨OrderDual.toDual (OrderDual.ofDual x).1, by
          intro hmem
          obtain ⟨d, hd, heq⟩ := Finset.mem_map.mp hmem
          have : d = (OrderDual.ofDual x).1 := OrderDual.toDual.injective heq
          exact (OrderDual.ofDual x).2 (this ▸ hd)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by ext; simp
        right_inv := fun x ↦ by
          apply OrderDual.ofDual.injective
          ext; simp
        map_rel_iff' := fun {x y} ↦ Iff.rfl }
    have hparam : upperOuterParam U (dualParam p₀) =
        reindexParam eOut.toEquiv (dualParam (lowerOuterParam D p₀)) := by
      refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ funext fun y ↦ ?_))
      · simp [upperOuterParam, reindexParam, dualParam, lowerOuterParam, eOut, U, Finset.sum_map,
          Equiv.coe_toEmbedding, add_comm]
      · simp [upperOuterParam, reindexParam, dualParam, lowerOuterParam, eOut]
      · simp [upperOuterParam, reindexParam, dualParam, lowerOuterParam, eOut]
    rw [hparam, posetSelbergIntegralℂ_orderIso eOut, posetSelbergIntegralℂ_dual]
  have hsum : ∑ m' ∈ upperMinFinset U,
        posetSelbergIntegralℂ {u : Pᵒᵈ // u ∈ U ∧ u ≠ m'} (upperInnerParam U m' (dualParam p₀)) =
      ∑ m ∈ lowerMaxFinset D,
        posetSelbergIntegralℂ {d : P // d ∈ D ∧ d ≠ m} (lowerInnerParam D m p₀) := by
    refine Finset.sum_bij (fun m' _ ↦ OrderDual.ofDual m') ?_ ?_ ?_ ?_
    · intro m' hm'
      simp only [upperMinFinset, lowerMaxFinset, Finset.mem_filter, U, Finset.mem_map,
        Equiv.coe_toEmbedding] at hm' ⊢
      obtain ⟨⟨d, hd, rfl⟩, hmin⟩ := hm'
      refine ⟨by simpa using hd, fun x hx hle ↦ ?_⟩
      have h := hmin (OrderDual.toDual x) ⟨x, hx, rfl⟩ (OrderDual.toDual_le_toDual.mpr hle)
      exact OrderDual.toDual.injective h
    · intro m₁ _ m₂ _ h
      exact OrderDual.ofDual.injective h
    · intro m hm
      simp only [lowerMaxFinset, Finset.mem_filter] at hm
      refine ⟨OrderDual.toDual m, ?_, by simp⟩
      simp only [upperMinFinset, Finset.mem_filter, U, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨⟨m, hm.1, rfl⟩, fun u hu hle ↦ ?_⟩
      obtain ⟨d, hd, rfl⟩ := hu
      have := hm.2 d hd (OrderDual.toDual_le_toDual.mp hle)
      rw [this]
    · intro m' _
      let m := OrderDual.ofDual m'
      let eIn : {u : Pᵒᵈ // u ∈ U ∧ u ≠ m'} ≃o ({d : P // d ∈ D ∧ d ≠ m})ᵒᵈ :=
        { toFun := fun u ↦ OrderDual.toDual ⟨OrderDual.ofDual u.1, by
            refine ⟨?_, fun h ↦ u.2.2 (OrderDual.ofDual.injective h)⟩
            obtain ⟨d, hd, heq⟩ := Finset.mem_map.mp u.2.1
            have : d = OrderDual.ofDual u.1 := by simpa using congrArg OrderDual.ofDual heq
            exact this ▸ hd⟩
          invFun := fun d ↦ ⟨OrderDual.toDual (OrderDual.ofDual d).1, by
            refine ⟨Finset.mem_map.mpr ⟨(OrderDual.ofDual d).1, (OrderDual.ofDual d).2.1, rfl⟩, ?_⟩
            intro h
            exact (OrderDual.ofDual d).2.2 (by simpa [m] using congrArg OrderDual.ofDual h)⟩
          left_inv := fun ⟨u, hu⟩ ↦ by ext; simp
          right_inv := fun d ↦ by
            apply OrderDual.ofDual.injective
            ext; simp
          map_rel_iff' := fun {u₁ u₂} ↦ Iff.rfl }
      have hparam : upperInnerParam U m' (dualParam p₀) =
          reindexParam eIn.toEquiv (dualParam (lowerInnerParam D m p₀)) := by
        refine Prod.ext (funext fun u ↦ ?_) (Prod.ext (funext fun u ↦ ?_) (funext fun u₁ ↦ funext fun u₂ ↦ ?_))
        · simp [upperInnerParam, reindexParam, dualParam, lowerInnerParam, eIn, m]
        · simp [upperInnerParam, reindexParam, dualParam, lowerInnerParam, eIn, m]; ring
        · simp [upperInnerParam, reindexParam, dualParam, lowerInnerParam, eIn, m]
      rw [hparam, posetSelbergIntegralℂ_orderIso eIn, posetSelbergIntegralℂ_dual]
  rw [hout, hsum] at hres
  exact hres

end PosetSelbergMeromorphic
