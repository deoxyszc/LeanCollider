import HelperD004
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

open MeasureTheory Set BigOperators Filter Topology
open scoped Classical

namespace PosetSelbergMeromorphic

section CoreDefinitions

/-- Complex parameter space for inhomogeneous signed Selberg–Beta integrals on a finite poset `P`. -/
abbrev ParamSpace (P : Type*) := (P → ℂ) × (P → ℂ) × (P → P → ℂ)

/-- Complex inhomogeneous signed Selberg–Beta kernel on `P → ℝ`. -/
noncomputable def posetSelbergKernelℂ (P : Type*) [Fintype P]
    (p : ParamSpace P) (t : P → ℝ) : ℂ :=
  (∏ x : P, ((t x : ℂ) ^ (p.1 x - 1) * ((1 - t x : ℝ) : ℂ) ^ (p.2.1 x - 1))) *
    ∏ pq ∈ (Finset.univ : Finset P).offDiag, ((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p.2.2 pq.1 pq.2)

/-- Real inhomogeneous signed Selberg–Beta kernel on `P → ℝ`. -/
noncomputable def posetSelbergKernelℝ (P : Type*) [Fintype P]
    (a b : P → ℝ) (c : P → P → ℝ) (t : P → ℝ) : ℝ :=
  (∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) *
    ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2)

/-- Complex poset Selberg–Beta integral over `MultipleZeta.orderPolytope P`. -/
noncomputable def posetSelbergIntegralℂ (P : Type*) [Fintype P] [PartialOrder P]
    (p : ParamSpace P) : ℂ :=
  ∫ t in MultipleZeta.orderPolytope P, posetSelbergKernelℂ P p t

/-- Irreducible upper-set walls `U ⊆ P` (`U.Nonempty` and `IsUpperSet U`). -/
noncomputable def upperWalls (P : Type*) [Fintype P] [PartialOrder P] : Finset (Finset P) :=
  Finset.univ.filter fun U : Finset P ↦ U.Nonempty ∧ IsUpperSet (U : Set P)

/-- Irreducible lower-set walls `D ⊆ P` (`D.Nonempty` and `IsLowerSet D`). -/
noncomputable def lowerWalls (P : Type*) [Fintype P] [PartialOrder P] : Finset (Finset P) :=
  Finset.univ.filter fun D : Finset P ↦ D.Nonempty ∧ IsLowerSet (D : Set P)

/-- Irreducible order-convex collision walls `K ⊆ P` (`2 ≤ K.card` and `Set.OrdConnected K`). -/
noncomputable def cvxWalls (P : Type*) [Fintype P] [PartialOrder P] : Finset (Finset P) :=
  Finset.univ.filter fun K : Finset P ↦ 2 ≤ K.card ∧ Set.OrdConnected (K : Set P)

/-- Upper-set wall linear functional `L_U^{up}(a, c)`. -/
def upperFunctional {P : Type*} (U : Finset P) (p : ParamSpace P) : ℂ :=
  (∑ u ∈ U, p.1 u) + ∑ pq ∈ U.offDiag, p.2.2 pq.1 pq.2

/-- Lower-set wall linear functional `L_D^{lo}(b, c)`. -/
def lowerFunctional {P : Type*} (D : Finset P) (p : ParamSpace P) : ℂ :=
  (∑ d ∈ D, p.2.1 d) + ∑ pq ∈ D.offDiag, p.2.2 pq.1 pq.2

/-- Order-convex collision wall affine functional `L_K^{cvx}(c)`. -/
def cvxFunctional {P : Type*} (K : Finset P) (p : ParamSpace P) : ℂ :=
  ((K.card : ℂ) - 1) + ∑ pq ∈ K.offDiag, p.2.2 pq.1 pq.2

/-- Tagged union of all irreducible walls `F_P = U_P ⊔ D_P ⊔ K_P`. -/
inductive Wall (P : Type*) [Fintype P] [PartialOrder P] where
  | upper (U : Finset P) (hU : U ∈ upperWalls P)
  | lower (D : Finset P) (hD : D ∈ lowerWalls P)
  | cvx (K : Finset P) (hK : K ∈ cvxWalls P)

noncomputable instance instFintypeWall (P : Type*) [Fintype P] [PartialOrder P] :
    Fintype (Wall P) :=
  Fintype.ofEquiv
    ({U : Finset P // U ∈ upperWalls P} ⊕
      ({D : Finset P // D ∈ lowerWalls P} ⊕ {K : Finset P // K ∈ cvxWalls P}))
    { toFun := fun s ↦ match s with
        | Sum.inl ⟨U, hU⟩ => Wall.upper U hU
        | Sum.inr (Sum.inl ⟨D, hD⟩) => Wall.lower D hD
        | Sum.inr (Sum.inr ⟨K, hK⟩) => Wall.cvx K hK
      invFun := fun w ↦ match w with
        | Wall.upper U hU => Sum.inl ⟨U, hU⟩
        | Wall.lower D hD => Sum.inr (Sum.inl ⟨D, hD⟩)
        | Wall.cvx K hK => Sum.inr (Sum.inr ⟨K, hK⟩)
      left_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun w ↦ by cases w <;> rfl }

/-- Evaluation of a wall functional at `p : ParamSpace P`. -/
def wallFunctional {P : Type*} [Fintype P] [PartialOrder P]
    (w : Wall P) (p : ParamSpace P) : ℂ :=
  match w with
  | Wall.upper U _ => upperFunctional U p
  | Wall.lower D _ => lowerFunctional D p
  | Wall.cvx K _ => cvxFunctional K p

/-- The open complex tube domain `Ω_P^ℂ` where all irreducible wall functionals have positive
real part. -/
def posetSelbergTube (P : Type*) [Fintype P] [PartialOrder P] : Set (ParamSpace P) :=
  {p | (∀ U ∈ upperWalls P, 0 < (upperFunctional U p).re) ∧
       (∀ D ∈ lowerWalls P, 0 < (lowerFunctional D p).re) ∧
       (∀ K ∈ cvxWalls P, 0 < (cvxFunctional K p).re)}

/-- Irreducible Gamma regularization product `G_P(p) = ∏_{w ∈ F_P} Γ(L_w(p))`. -/
noncomputable def posetSelbergGammaProd (P : Type*) [Fintype P] [PartialOrder P]
    (p : ParamSpace P) : ℂ :=
  (∏ U ∈ upperWalls P, Complex.Gamma (upperFunctional U p)) *
    (∏ D ∈ lowerWalls P, Complex.Gamma (lowerFunctional D p)) *
    (∏ K ∈ cvxWalls P, Complex.Gamma (cvxFunctional K p))

lemma mem_posetSelbergTube_iff_wall {P : Type*} [Fintype P] [PartialOrder P]
    {p : ParamSpace P} :
    p ∈ posetSelbergTube P ↔ ∀ w : Wall P, 0 < (wallFunctional w p).re := by
  constructor
  · rintro ⟨hU, hD, hK⟩ w
    cases w with
    | upper U h => exact hU U h
    | lower D h => exact hD D h
    | cvx K h => exact hK K h
  · intro hw
    exact ⟨fun U h ↦ hw (Wall.upper U h),
           fun D h ↦ hw (Wall.lower D h),
           fun K h ↦ hw (Wall.cvx K h)⟩

lemma posetSelbergGammaProd_eq_prod_wall {P : Type*} [Fintype P] [PartialOrder P]
    (p : ParamSpace P) :
    posetSelbergGammaProd P p = ∏ w : Wall P, Complex.Gamma (wallFunctional w p) := by
  unfold posetSelbergGammaProd
  let e : ({U : Finset P // U ∈ upperWalls P} ⊕
      ({D : Finset P // D ∈ lowerWalls P} ⊕ {K : Finset P // K ∈ cvxWalls P})) ≃ Wall P :=
    { toFun := fun s ↦ match s with
        | Sum.inl ⟨U, hU⟩ => Wall.upper U hU
        | Sum.inr (Sum.inl ⟨D, hD⟩) => Wall.lower D hD
        | Sum.inr (Sum.inr ⟨K, hK⟩) => Wall.cvx K hK
      invFun := fun w ↦ match w with
        | Wall.upper U hU => Sum.inl ⟨U, hU⟩
        | Wall.lower D hD => Sum.inr (Sum.inl ⟨D, hD⟩)
        | Wall.cvx K hK => Sum.inr (Sum.inr ⟨K, hK⟩)
      left_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun w ↦ by cases w <;> rfl }
  rw [← e.prod_comp]
  simp only [Fintype.prod_sum_type, e, Equiv.coe_fn_mk, wallFunctional, mul_assoc]
  rw [Finset.prod_coe_sort (upperWalls P) (fun U ↦ Complex.Gamma (upperFunctional U p)),
      Finset.prod_coe_sort (lowerWalls P) (fun D ↦ Complex.Gamma (lowerFunctional D p)),
      Finset.prod_coe_sort (cvxWalls P) (fun K ↦ Complex.Gamma (cvxFunctional K p))]

lemma upperFunctional_re {P : Type*} (U : Finset P) (p : ParamSpace P) :
    (upperFunctional U p).re = (∑ u ∈ U, (p.1 u).re) + ∑ pq ∈ U.offDiag, (p.2.2 pq.1 pq.2).re := by
  simp [upperFunctional]

lemma lowerFunctional_re {P : Type*} (D : Finset P) (p : ParamSpace P) :
    (lowerFunctional D p).re = (∑ d ∈ D, (p.2.1 d).re) + ∑ pq ∈ D.offDiag, (p.2.2 pq.1 pq.2).re := by
  simp [lowerFunctional]

lemma cvxFunctional_re {P : Type*} (K : Finset P) (p : ParamSpace P) :
    (cvxFunctional K p).re = ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, (p.2.2 pq.1 pq.2).re := by
  simp [cvxFunctional]

/-- Standard interior basepoint `(1, 1, 0)` in `posetSelbergTube P`. -/
def basePoint (P : Type*) : ParamSpace P :=
  (fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 0)

lemma basePoint_mem_tube (P : Type*) [Fintype P] [PartialOrder P] :
    basePoint P ∈ posetSelbergTube P := by
  refine ⟨fun U hU ↦ ?_, fun D hD ↦ ?_, fun K hK ↦ ?_⟩
  · have hne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
    simp only [upperFunctional_re, basePoint, Complex.one_re, Complex.zero_re,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hne.card_pos
  · have hne : D.Nonempty := (Finset.mem_filter.mp hD).2.1
    simp only [lowerFunctional_re, basePoint, Complex.one_re, Complex.zero_re,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hne.card_pos
  · have hcard : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
    simp only [cvxFunctional_re, basePoint, Complex.zero_re, Finset.sum_const_zero, add_zero]
    have : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hcard
    linarith

lemma continuous_upperFunctional {P : Type*} (U : Finset P) :
    Continuous (upperFunctional U) := by
  unfold upperFunctional
  refine Continuous.add (continuous_finsetSum U fun u _ ↦ (continuous_apply u).comp continuous_fst)
    (continuous_finsetSum U.offDiag fun pq _ ↦
      (continuous_apply pq.2).comp ((continuous_apply pq.1).comp (continuous_snd.comp continuous_snd)))

lemma continuous_lowerFunctional {P : Type*} (D : Finset P) :
    Continuous (lowerFunctional D) := by
  unfold lowerFunctional
  refine Continuous.add
    (continuous_finsetSum D fun d _ ↦ (continuous_apply d).comp (continuous_fst.comp continuous_snd))
    (continuous_finsetSum D.offDiag fun pq _ ↦
      (continuous_apply pq.2).comp ((continuous_apply pq.1).comp (continuous_snd.comp continuous_snd)))

lemma continuous_cvxFunctional {P : Type*} (K : Finset P) :
    Continuous (cvxFunctional K) := by
  unfold cvxFunctional
  refine Continuous.add continuous_const
    (continuous_finsetSum K.offDiag fun pq _ ↦
      (continuous_apply pq.2).comp ((continuous_apply pq.1).comp (continuous_snd.comp continuous_snd)))

lemma continuous_wallFunctional {P : Type*} [Fintype P] [PartialOrder P] (w : Wall P) :
    Continuous (wallFunctional w) := by
  cases w with
  | upper U _ => exact continuous_upperFunctional U
  | lower D _ => exact continuous_lowerFunctional D
  | cvx K _ => exact continuous_cvxFunctional K

lemma differentiable_upperFunctional {P : Type*} [Fintype P] (U : Finset P) :
    Differentiable ℂ (upperFunctional U) := by
  unfold upperFunctional
  have ha : Differentiable ℂ (fun p : ParamSpace P ↦ p.1) := differentiable_fst
  have hc : Differentiable ℂ (fun p : ParamSpace P ↦ p.2.2) :=
    differentiable_snd.fun_comp differentiable_snd
  refine Differentiable.add
    (Differentiable.fun_sum fun u _ ↦ (differentiable_apply u).fun_comp ha)
    (Differentiable.fun_sum fun pq _ ↦
      (differentiable_apply pq.2).fun_comp ((differentiable_apply pq.1).fun_comp hc))

lemma differentiable_lowerFunctional {P : Type*} [Fintype P] (D : Finset P) :
    Differentiable ℂ (lowerFunctional D) := by
  unfold lowerFunctional
  have hb : Differentiable ℂ (fun p : ParamSpace P ↦ p.2.1) :=
    differentiable_fst.fun_comp differentiable_snd
  have hc : Differentiable ℂ (fun p : ParamSpace P ↦ p.2.2) :=
    differentiable_snd.fun_comp differentiable_snd
  refine Differentiable.add
    (Differentiable.fun_sum fun d _ ↦ (differentiable_apply d).fun_comp hb)
    (Differentiable.fun_sum fun pq _ ↦
      (differentiable_apply pq.2).fun_comp ((differentiable_apply pq.1).fun_comp hc))

lemma differentiable_cvxFunctional {P : Type*} [Fintype P] (K : Finset P) :
    Differentiable ℂ (cvxFunctional K) := by
  unfold cvxFunctional
  have hc : Differentiable ℂ (fun p : ParamSpace P ↦ p.2.2) :=
    differentiable_snd.fun_comp differentiable_snd
  refine Differentiable.add (differentiable_const _)
    (Differentiable.fun_sum fun pq _ ↦
      (differentiable_apply pq.2).fun_comp ((differentiable_apply pq.1).fun_comp hc))

lemma differentiable_wallFunctional {P : Type*} [Fintype P] [PartialOrder P] (w : Wall P) :
    Differentiable ℂ (wallFunctional w) := by
  cases w with
  | upper U _ => exact differentiable_upperFunctional U
  | lower D _ => exact differentiable_lowerFunctional D
  | cvx K _ => exact differentiable_cvxFunctional K

/-- The complex convergence tube `posetSelbergTube P` is open in `ParamSpace P`. -/
theorem isOpen_posetSelbergTube (P : Type*) [Fintype P] [PartialOrder P] :
    IsOpen (posetSelbergTube P) := by
  have heq : posetSelbergTube P =
      ⋂ w : Wall P, {p : ParamSpace P | 0 < (wallFunctional w p).re} := by
    ext p; simp [mem_posetSelbergTube_iff_wall]
  rw [heq]
  exact isOpen_iInter_of_finite fun w ↦
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_wallFunctional w))

end CoreDefinitions

section IntegrabilityAndHolomorphy

/-- Diagonal hyperplane `{t : P → ℝ | ∃ p q, p ≠ q ∧ t p = t q}` has Lebesgue measure zero. -/
lemma volume_not_injective_eq_zero (P : Type*) [Fintype P] :
    volume {t : P → ℝ | ¬ Function.Injective t} = 0 := by
  have hsub : {t : P → ℝ | ¬ Function.Injective t} ⊆
      ⋃ pq ∈ (Finset.univ : Finset P).offDiag, {t : P → ℝ | t pq.1 = t pq.2} := by
    intro t ht
    simp only [Function.Injective, not_forall] at ht
    obtain ⟨p, q, hpq, hne⟩ := ht
    exact Set.mem_iUnion₂.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, hpq⟩
  refine measure_mono_null hsub ?_
  refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun pq hpq ↦ ?_
  have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
  let f : (P → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : P ↦ ℝ) pq.1) -
    (LinearMap.proj (R := ℝ) (φ := fun _ : P ↦ ℝ) pq.2)
  have hker : {t : P → ℝ | t pq.1 = t pq.2} = (LinearMap.ker f : Set (P → ℝ)) := by
    ext t; simp [f, sub_eq_zero]
  rw [hker]
  refine Measure.addHaar_submodule volume (LinearMap.ker f) ?_
  intro htop
  have hmem : (Pi.single pq.1 (1 : ℝ) : P → ℝ) ∈ LinearMap.ker f := by
    rw [htop]; trivial
  simp [f, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm] at hmem

/-- The open subset of `orderPolytope P` where all coordinates are pairwise distinct. -/
def orderPolytopeInj (P : Type*) [PartialOrder P] : Set (P → ℝ) :=
  MultipleZeta.orderPolytope P ∩ {t : P → ℝ | Function.Injective t}

lemma isOpen_orderPolytope (P : Type*) [Fintype P] [PartialOrder P] :
    IsOpen (MultipleZeta.orderPolytope P) := by
  have heq : MultipleZeta.orderPolytope P =
      (⋂ x : P, {t : P → ℝ | t x ∈ Set.Ioo (0 : ℝ) 1}) ∩
      (⋂ x : P, ⋂ y : P, {t : P → ℝ | y < x → t x < t y}) := by
    ext t
    simp only [MultipleZeta.mem_orderPolytope_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  refine IsOpen.inter
    (isOpen_iInter_of_finite fun x ↦ isOpen_Ioo.preimage (continuous_apply x))
    (isOpen_iInter_of_finite fun x ↦ isOpen_iInter_of_finite fun y ↦ ?_)
  by_cases h : y < x
  · simp only [h, forall_const]
    exact isOpen_lt (continuous_apply x) (continuous_apply y)
  · simp only [h, IsEmpty.forall_iff, Set.ofPred_true, isOpen_univ]

lemma measurableSet_orderPolytope (P : Type*) [Fintype P] [PartialOrder P] :
    MeasurableSet (MultipleZeta.orderPolytope P) :=
  (isOpen_orderPolytope P).measurableSet

lemma isOpen_orderPolytopeInj (P : Type*) [Fintype P] [PartialOrder P] :
    IsOpen (orderPolytopeInj P) := by
  have heq : orderPolytopeInj P = MultipleZeta.orderPolytope P ∩
      ⋂ pq ∈ (Finset.univ : Finset P).offDiag, {t : P → ℝ | t pq.1 ≠ t pq.2} := by
    ext t
    simp only [orderPolytopeInj, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Finset.mem_offDiag, Finset.mem_univ, true_and]
    refine and_congr_right fun _ ↦ ⟨fun hinj pq hne heq ↦ hne (hinj heq), fun h p q heq ↦ ?_⟩
    by_contra hne
    exact h (p, q) hne heq
  rw [heq]
  refine (isOpen_orderPolytope P).inter (isOpen_biInter_finset fun pq _ ↦ ?_)
  exact isOpen_ne_fun (continuous_apply pq.1) (continuous_apply pq.2)

lemma ae_mem_orderPolytopeInj (P : Type*) [Fintype P] [PartialOrder P] :
    ∀ᵐ t ∂(volume.restrict (MultipleZeta.orderPolytope P)), t ∈ orderPolytopeInj P := by
  have h1 : ∀ᵐ t ∂(volume.restrict (MultipleZeta.orderPolytope P)),
      t ∈ MultipleZeta.orderPolytope P :=
    ae_restrict_mem (measurableSet_orderPolytope P)
  have h2 : ∀ᵐ t ∂(volume.restrict (MultipleZeta.orderPolytope P)), Function.Injective t := by
    rw [ae_iff]
    rw [Measure.restrict_apply' (measurableSet_orderPolytope P)]
    exact measure_mono_null Set.inter_subset_left (volume_not_injective_eq_zero P)
  filter_upwards [h1, h2] with t ht1 ht2
  exact ⟨ht1, ht2⟩

lemma norm_posetSelbergKernelℂ_of_mem_inj {P : Type*} [Fintype P] [PartialOrder P]
    (p : ParamSpace P) {t : P → ℝ} (ht : t ∈ orderPolytopeInj P) :
    ‖posetSelbergKernelℂ P p t‖ =
      posetSelbergKernelℝ P (fun x ↦ (p.1 x).re) (fun x ↦ (p.2.1 x).re)
        (fun x y ↦ (p.2.2 x y).re) t := by
  unfold posetSelbergKernelℂ posetSelbergKernelℝ
  rw [norm_mul, norm_prod, norm_prod]
  congr 1
  · refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
    simp
  · refine Finset.prod_congr rfl fun pq hpq ↦ ?_
    have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
    have hpos : 0 < |t pq.1 - t pq.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (ht.2 h))
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]

lemma continuousOn_posetSelbergKernelℂ {P : Type*} [Fintype P] [PartialOrder P]
    (p : ParamSpace P) :
    ContinuousOn (posetSelbergKernelℂ P p) (orderPolytopeInj P) := by
  unfold posetSelbergKernelℂ
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_finsetProd Finset.univ fun x _ ↦ ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.cpow_const ?_ fun t ht ↦ ?_
      · exact Complex.continuous_ofReal.continuousOn.comp (continuous_apply x).continuousOn
          (fun _ _ ↦ Set.mem_univ _)
      · exact Or.inl (by exact_mod_cast (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x |>.1)
    · refine ContinuousOn.cpow_const ?_ fun t ht ↦ ?_
      · exact Complex.continuous_ofReal.continuousOn.comp
          (continuous_const.sub (continuous_apply x)).continuousOn (fun _ _ ↦ Set.mem_univ _)
      · exact Or.inl (by exact_mod_cast sub_pos.mpr ((MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x).2)
  · refine continuousOn_finsetProd _ fun pq hpq ↦ ?_
    have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
    refine ContinuousOn.cpow_const ?_ fun t ht ↦ ?_
    · exact Complex.continuous_ofReal.continuousOn.comp
        ((continuous_apply pq.1).sub (continuous_apply pq.2)).abs.continuousOn
        (fun _ _ ↦ Set.mem_univ _)
    · have hpos : 0 < |t pq.1 - t pq.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (ht.2 h))
      exact Or.inl (by exact_mod_cast hpos)

private lemma orderPolytopeInj_ae_eq (P : Type*) [Fintype P] [PartialOrder P] :
    orderPolytopeInj P =ᵐ[volume] MultipleZeta.orderPolytope P := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : orderPolytopeInj P \ MultipleZeta.orderPolytope P = ∅ := by
      ext t; simp only [Set.mem_sdiff, orderPolytopeInj, Set.mem_inter_iff, Set.mem_empty_iff_false,
        iff_false, not_and]; tauto
    rw [hsub, measure_empty]
  · refine measure_mono_null (fun t ht ↦ ?_) (volume_not_injective_eq_zero P)
    simp only [Set.mem_sdiff, orderPolytopeInj, Set.mem_inter_iff, Set.mem_ofPred_eq] at ht ⊢
    tauto

lemma aestronglyMeasurable_posetSelbergKernelℂ {P : Type*} [Fintype P] [PartialOrder P]
    (p : ParamSpace P) :
    AEStronglyMeasurable (posetSelbergKernelℂ P p) (volume.restrict (MultipleZeta.orderPolytope P)) := by
  have hmeas : AEStronglyMeasurable (posetSelbergKernelℂ P p)
      (volume.restrict (orderPolytopeInj P)) :=
    (continuousOn_posetSelbergKernelℂ p).aestronglyMeasurable
      (isOpen_orderPolytopeInj P).measurableSet
  rw [← Measure.restrict_congr_set (orderPolytopeInj_ae_eq P)]
  exact hmeas

/-- **Theorem 1a**: Exact complex integrability criterion for `posetSelbergKernelℂ` on
`MultipleZeta.orderPolytope P`. -/
theorem integrableOn_orderPolytope_selbergℂ_iff
    {P : Type*} [Fintype P] [PartialOrder P] (p : ParamSpace P) :
    IntegrableOn (posetSelbergKernelℂ P p) (MultipleZeta.orderPolytope P) ↔
      p ∈ posetSelbergTube P := by
  have hnorm_ae : (fun t ↦ ‖posetSelbergKernelℂ P p t‖) =ᵐ[volume.restrict (MultipleZeta.orderPolytope P)]
      posetSelbergKernelℝ P (fun x ↦ (p.1 x).re) (fun x ↦ (p.2.1 x).re)
        (fun x y ↦ (p.2.2 x y).re) := by
    filter_upwards [ae_mem_orderPolytopeInj P] with t ht
    exact norm_posetSelbergKernelℂ_of_mem_inj p ht
  have hiff_norm : IntegrableOn (posetSelbergKernelℂ P p) (MultipleZeta.orderPolytope P) ↔
      IntegrableOn (posetSelbergKernelℝ P (fun x ↦ (p.1 x).re) (fun x ↦ (p.2.1 x).re)
        (fun x y ↦ (p.2.2 x y).re)) (MultipleZeta.orderPolytope P) := by
    constructor
    · intro h; exact h.norm.congr hnorm_ae
    · intro h
      have h' : IntegrableOn (fun t ↦ ‖posetSelbergKernelℂ P p t‖) (MultipleZeta.orderPolytope P) :=
        h.congr hnorm_ae.symm
      exact (integrable_norm_iff (aestronglyMeasurable_posetSelbergKernelℂ p)).mp h'
  rw [hiff_norm]
  rw [show posetSelbergKernelℝ P (fun x ↦ (p.1 x).re) (fun x ↦ (p.2.1 x).re)
        (fun x y ↦ (p.2.2 x y).re) =
      (fun t : P → ℝ ↦
        (∏ x : P, (t x) ^ ((p.1 x).re - 1) * (1 - t x) ^ ((p.2.1 x).re - 1)) *
        ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (p.2.2 pq.1 pq.2).re) from rfl]
  rw [PosetSelbergIntegral.integrableOn_orderPolytope_selberg_iff
    (fun x ↦ (p.1 x).re) (fun x ↦ (p.2.1 x).re) (fun x y ↦ (p.2.2 x y).re)]
  simp only [posetSelbergTube, Set.mem_ofPred_eq, upperWalls, lowerWalls, cvxWalls,
    Finset.mem_filter, Finset.mem_univ, true_and, upperFunctional_re, lowerFunctional_re,
    cvxFunctional_re]
  tauto

/-- Elementary logarithmic domination bound: for `r ∈ (0, 1)` and `δ > 0`,
`|Real.log r| ≤ δ⁻¹ * r ^ (-δ)`. -/
private lemma abs_log_le_inv_mul_rpow_neg {r δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hδ : 0 < δ) :
    |Real.log r| ≤ δ⁻¹ * r ^ (-δ) := by
  have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  rw [abs_of_neg hlog_neg]
  have hpow : 0 < r ^ (-δ) := Real.rpow_pos_of_pos hr0 (-δ)
  have h1 : Real.log (r ^ (-δ)) ≤ r ^ (-δ) - 1 := Real.log_le_sub_one_of_pos hpow
  rw [Real.log_rpow hr0] at h1
  have h2 : δ * (-Real.log r) ≤ r ^ (-δ) := by linarith
  calc -Real.log r = δ⁻¹ * (δ * (-Real.log r)) := by field_simp
    _ ≤ δ⁻¹ * r ^ (-δ) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)

/-- Continuous linear functional representing the log-derivative of `posetSelbergKernelℂ` in `p`. -/
private noncomputable def kernelLogLinear {P : Type*} [Fintype P] (t : P → ℝ) :
    ParamSpace P →L[ℂ] ℂ :=
  (∑ x : P, ((Real.log (t x) : ℂ) • (ContinuousLinearMap.proj (R := ℂ) x).comp
      (ContinuousLinearMap.fst ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ))))) +
  (∑ x : P, ((Real.log (1 - t x) : ℂ) • (ContinuousLinearMap.proj (R := ℂ) x).comp
      ((ContinuousLinearMap.fst ℂ (P → ℂ) (P → P → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ)))))) +
  (∑ pq ∈ (Finset.univ : Finset P).offDiag,
    ((Real.log |t pq.1 - t pq.2| : ℂ) • (ContinuousLinearMap.proj (R := ℂ) pq.2).comp
      ((ContinuousLinearMap.proj (R := ℂ) pq.1).comp
        ((ContinuousLinearMap.snd ℂ (P → ℂ) (P → P → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ)))))))

private lemma posetSelbergKernelℂ_eq_exp_of_mem_inj {P : Type*} [Fintype P] [PartialOrder P]
    (p : ParamSpace P) {t : P → ℝ} (ht : t ∈ orderPolytopeInj P) :
    posetSelbergKernelℂ P p t =
      Complex.exp
        (kernelLogLinear t p -
          ((∑ x : P, (Real.log (t x) : ℂ)) + ∑ x : P, (Real.log (1 - t x) : ℂ))) := by
  have h1 : ∀ x : P, ((t x : ℂ) ^ (p.1 x - 1)) =
      Complex.exp ((p.1 x - 1) * (Real.log (t x) : ℂ)) := fun x ↦ by
    have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.1.ne'),
      ← Complex.ofReal_log hx.1.le, mul_comm]
  have h2 : ∀ x : P, (((1 - t x : ℝ) : ℂ) ^ (p.2.1 x - 1)) =
      Complex.exp ((p.2.1 x - 1) * (Real.log (1 - t x) : ℂ)) := fun x ↦ by
    have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
    have hpos : 0 < 1 - t x := sub_pos.mpr hx.2
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
      ← Complex.ofReal_log hpos.le, mul_comm]
  have h3 : ∀ pq ∈ (Finset.univ : Finset P).offDiag,
      (((|t pq.1 - t pq.2| : ℝ) : ℂ) ^ (p.2.2 pq.1 pq.2)) =
      Complex.exp (p.2.2 pq.1 pq.2 * (Real.log |t pq.1 - t pq.2| : ℂ)) := fun pq hpq ↦ by
    have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
    have hpos : 0 < |t pq.1 - t pq.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (ht.2 h))
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
      ← Complex.ofReal_log hpos.le, mul_comm]
  unfold posetSelbergKernelℂ
  rw [Finset.prod_congr rfl fun x _ ↦ by rw [h1 x, h2 x, ← Complex.exp_add],
    Finset.prod_congr rfl h3, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [kernelLogLinear, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hsplit : ∑ x : P, ((p.1 x - 1) * ↑(Real.log (t x)) + (p.2.1 x - 1) * ↑(Real.log (1 - t x))) =
      (∑ x : P, ↑(Real.log (t x)) * p.1 x) + (∑ x : P, ↑(Real.log (1 - t x)) * p.2.1 x) -
      ((∑ x : P, ↑(Real.log (t x))) + ∑ x : P, ↑(Real.log (1 - t x))) := by
    rw [Finset.sum_add_distrib]
    have ha : ∑ x : P, (p.1 x - 1) * ↑(Real.log (t x)) =
        (∑ x : P, ↑(Real.log (t x)) * p.1 x) - ∑ x : P, ↑(Real.log (t x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hb : ∑ x : P, (p.2.1 x - 1) * ↑(Real.log (1 - t x)) =
        (∑ x : P, ↑(Real.log (1 - t x)) * p.2.1 x) - ∑ x : P, ↑(Real.log (1 - t x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [ha, hb]; ring
  rw [hsplit]
  have hc : ∑ pq ∈ (Finset.univ : Finset P).offDiag, p.2.2 pq.1 pq.2 * ↑(Real.log |t pq.1 - t pq.2|) =
      ∑ pq ∈ (Finset.univ : Finset P).offDiag, ↑(Real.log |t pq.1 - t pq.2|) * p.2.2 pq.1 pq.2 :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hc]; ring

private lemma hasFDerivAt_posetSelbergKernelℂ {P : Type*} [Fintype P] [PartialOrder P]
    (p : ParamSpace P) {t : P → ℝ} (ht : t ∈ orderPolytopeInj P) :
    HasFDerivAt (fun q ↦ posetSelbergKernelℂ P q t)
      (posetSelbergKernelℂ P p t • kernelLogLinear t) p := by
  have heq : (fun q ↦ posetSelbergKernelℂ P q t) =
      fun q ↦ Complex.exp (kernelLogLinear t q -
        ((∑ x : P, (Real.log (t x) : ℂ)) + ∑ x : P, (Real.log (1 - t x) : ℂ))) := by
    ext q; exact posetSelbergKernelℂ_eq_exp_of_mem_inj q ht
  rw [heq]
  have hlin : HasFDerivAt
      (fun q ↦ kernelLogLinear t q -
        ((∑ x : P, (Real.log (t x) : ℂ)) + ∑ x : P, (Real.log (1 - t x) : ℂ)))
      (kernelLogLinear t) p :=
    (kernelLogLinear t).hasFDerivAt.sub_const _
  simpa [posetSelbergKernelℂ_eq_exp_of_mem_inj p ht] using hlin.cexp

private lemma norm_kernelLogLinear_le {P : Type*} [Fintype P] (t : P → ℝ) :
    ‖kernelLogLinear t‖ ≤
      (∑ x : P, |Real.log (t x)|) + (∑ x : P, |Real.log (1 - t x)|) +
      (∑ pq ∈ (Finset.univ : Finset P).offDiag, |Real.log (|t pq.1 - t pq.2|)|) := by
  unfold kernelLogLinear
  have h1 : ‖∑ x : P, ((Real.log (t x) : ℂ) • (ContinuousLinearMap.proj (R := ℂ) x).comp
      (ContinuousLinearMap.fst ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ))))‖ ≤
      ∑ x : P, |Real.log (t x)| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', one_mul]
    exact (norm_le_pi_norm q.1 x).trans (norm_fst_le q)
  have h2 : ‖∑ x : P, ((Real.log (1 - t x) : ℂ) • (ContinuousLinearMap.proj (R := ℂ) x).comp
      ((ContinuousLinearMap.fst ℂ (P → ℂ) (P → P → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ)))))‖ ≤
      ∑ x : P, |Real.log (1 - t x)| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_mul]
    exact (norm_le_pi_norm q.2.1 x).trans ((norm_fst_le q.2).trans (norm_snd_le q))
  have h3 : ‖∑ pq ∈ (Finset.univ : Finset P).offDiag,
      ((Real.log (|t pq.1 - t pq.2|) : ℂ) • (ContinuousLinearMap.proj (R := ℂ) pq.2).comp
        ((ContinuousLinearMap.proj (R := ℂ) pq.1).comp
          ((ContinuousLinearMap.snd ℂ (P → ℂ) (P → P → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (P → ℂ) ((P → ℂ) × (P → P → ℂ))))))‖ ≤
      ∑ pq ∈ (Finset.univ : Finset P).offDiag, |Real.log (|t pq.1 - t pq.2|)| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun pq _ ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd', one_mul]
    exact (norm_le_pi_norm (q.2.2 pq.1) pq.2).trans
      ((norm_le_pi_norm q.2.2 pq.1).trans ((norm_snd_le q.2).trans (norm_snd_le q)))
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

private lemma continuousOn_smul_const_clm {α E F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set α} {g : α → ℂ} (hg : ContinuousOn g s) (L : E →L[ℂ] F) :
    ContinuousOn (fun t ↦ g t • L) s :=
  hg.smul continuousOn_const

private lemma continuousOn_kernelLogLinear (P : Type*) [Fintype P] [PartialOrder P] :
    ContinuousOn (kernelLogLinear (P := P)) (orderPolytopeInj P) := by
  unfold kernelLogLinear
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
  · refine continuousOn_finsetSum Finset.univ fun x _ ↦ continuousOn_smul_const_clm ?_ _
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
    exact Real.continuousOn_log.comp (continuous_apply x).continuousOn
      fun t ht ↦ ((MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x).1.ne'
  · refine continuousOn_finsetSum Finset.univ fun x _ ↦ continuousOn_smul_const_clm ?_ _
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
    exact Real.continuousOn_log.comp (continuous_const.sub (continuous_apply x)).continuousOn
      fun t ht ↦ (sub_pos.mpr ((MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x).2).ne'
  · refine continuousOn_finsetSum _ fun pq hpq ↦ continuousOn_smul_const_clm ?_ _
    have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
    exact Real.continuousOn_log.comp
      ((continuous_apply pq.1).sub (continuous_apply pq.2)).abs.continuousOn
      fun t ht ↦ (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (ht.2 h))).ne'

/-- **Theorem 1b**: Joint holomorphy of `posetSelbergIntegralℂ P` on `posetSelbergTube P`. -/
theorem differentiableOn_posetSelbergIntegralℂ (P : Type*) [Fintype P] [PartialOrder P] :
    DifferentiableOn ℂ (posetSelbergIntegralℂ P) (posetSelbergTube P) := by
  intro p₀ hp₀
  refine (DifferentiableAt.differentiableWithinAt ?_)
  -- Find δ > 0 so that shifting all real parts down by 2δ stays inside `posetSelbergTube P`.
  let shift : ℝ → ParamSpace P := fun r ↦
    (fun x ↦ p₀.1 x - (r : ℂ), fun x ↦ p₀.2.1 x - (r : ℂ), fun x y ↦ p₀.2.2 x y - (r : ℂ))
  have hshift_cont : Continuous shift := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun x ↦ continuous_const.sub Complex.continuous_ofReal
    · exact continuous_pi fun x ↦ continuous_const.sub Complex.continuous_ofReal
    · exact continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_const.sub Complex.continuous_ofReal
  have hshift0 : shift 0 = p₀ := by
    ext x <;> simp [shift]
  have hnhds : shift ⁻¹' posetSelbergTube P ∈ 𝓝 (0 : ℝ) :=
    hshift_cont.continuousAt.preimage_mem_nhds (by rw [hshift0]; exact (isOpen_posetSelbergTube P).mem_nhds hp₀)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  have h2δ_mem : shift (2 * δ) ∈ posetSelbergTube P := by
    apply hε_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    dsimp [δ]; linarith
  have hbound_int : IntegrableOn
      (posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - 2 * δ)
        (fun x ↦ (p₀.2.1 x).re - 2 * δ) (fun x y ↦ (p₀.2.2 x y).re - 2 * δ))
      (MultipleZeta.orderPolytope P) := by
    have h := (integrableOn_orderPolytope_selbergℂ_iff (shift (2 * δ))).mpr h2δ_mem
    have hnorm := h.norm
    have hae : (fun t ↦ ‖posetSelbergKernelℂ P (shift (2 * δ)) t‖) =ᵐ[volume.restrict (MultipleZeta.orderPolytope P)]
        posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - 2 * δ)
          (fun x ↦ (p₀.2.1 x).re - 2 * δ) (fun x y ↦ (p₀.2.2 x y).re - 2 * δ) := by
      filter_upwards [ae_mem_orderPolytopeInj P] with t ht
      rw [norm_posetSelbergKernelℂ_of_mem_inj (shift (2 * δ)) ht]
      simp [shift]
    exact hnorm.congr hae
  let C : ℝ := ((2 * Fintype.card P + (Finset.univ : Finset P).offDiag.card : ℕ) : ℝ) * δ⁻¹
  let bound : (P → ℝ) → ℝ := fun t ↦
    C * posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - 2 * δ)
      (fun x ↦ (p₀.2.1 x).re - 2 * δ) (fun x y ↦ (p₀.2.2 x y).re - 2 * δ) t
  have hbound_int' : Integrable bound (volume.restrict (MultipleZeta.orderPolytope P)) :=
    hbound_int.const_mul C
  have hF'_meas : AEStronglyMeasurable
      (fun t ↦ posetSelbergKernelℂ P p₀ t • kernelLogLinear t)
      (volume.restrict (MultipleZeta.orderPolytope P)) := by
    have hcont : ContinuousOn (fun t ↦ posetSelbergKernelℂ P p₀ t • kernelLogLinear t)
        (orderPolytopeInj P) :=
      (continuousOn_posetSelbergKernelℂ p₀).smul (continuousOn_kernelLogLinear P)
    rw [← Measure.restrict_congr_set (orderPolytopeInj_ae_eq P)]
    exact hcont.aestronglyMeasurable (isOpen_orderPolytopeInj P).measurableSet
  -- Apply dominated differentiation under the integral sign.
  have hderiv : HasFDerivAt (posetSelbergIntegralℂ P)
      (∫ t in MultipleZeta.orderPolytope P, posetSelbergKernelℂ P p₀ t • kernelLogLinear t) p₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball p₀ δ)
      (F := fun p t ↦ posetSelbergKernelℂ P p t)
      (F' := fun p t ↦ posetSelbergKernelℂ P p t • kernelLogLinear t)
      (bound := bound)
      (Metric.ball_mem_nhds p₀ hδ_pos)
      (Filter.Eventually.of_forall fun p ↦ aestronglyMeasurable_posetSelbergKernelℂ p)
      ((integrableOn_orderPolytope_selbergℂ_iff p₀).mpr hp₀)
      hF'_meas
      ?_
      hbound_int'
      ?_
    · filter_upwards [ae_mem_orderPolytopeInj P] with t ht p hp
      rw [norm_smul, norm_posetSelbergKernelℂ_of_mem_inj p ht]
      have hdist : ‖p - p₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hp
      have ha_ge : ∀ x : P, (p₀.1 x).re - δ ≤ (p.1 x).re := fun x ↦ by
        have h1 : ‖p.1 x - p₀.1 x‖ ≤ ‖p - p₀‖ :=
          (norm_le_pi_norm (p.1 - p₀.1) x).trans (norm_fst_le (p - p₀))
        have h2 : |(p.1 x - p₀.1 x).re| ≤ ‖p.1 x - p₀.1 x‖ := Complex.abs_re_le_norm _
        rw [Complex.sub_re] at h2
        linarith [abs_le.mp (h2.trans (h1.trans hdist.le))]
      have hb_ge : ∀ x : P, (p₀.2.1 x).re - δ ≤ (p.2.1 x).re := fun x ↦ by
        have h1 : ‖p.2.1 x - p₀.2.1 x‖ ≤ ‖p - p₀‖ :=
          (norm_le_pi_norm (p.2.1 - p₀.2.1) x).trans
            ((norm_fst_le (p.2 - p₀.2)).trans (norm_snd_le (p - p₀)))
        have h2 : |(p.2.1 x - p₀.2.1 x).re| ≤ ‖p.2.1 x - p₀.2.1 x‖ := Complex.abs_re_le_norm _
        rw [Complex.sub_re] at h2
        linarith [abs_le.mp (h2.trans (h1.trans hdist.le))]
      have hc_ge : ∀ x y : P, (p₀.2.2 x y).re - δ ≤ (p.2.2 x y).re := fun x y ↦ by
        have h1 : ‖p.2.2 x y - p₀.2.2 x y‖ ≤ ‖p - p₀‖ :=
          (norm_le_pi_norm (p.2.2 x - p₀.2.2 x) y).trans
            ((norm_le_pi_norm (p.2.2 - p₀.2.2) x).trans
              ((norm_snd_le (p.2 - p₀.2)).trans (norm_snd_le (p - p₀))))
        have h2 : |(p.2.2 x y - p₀.2.2 x y).re| ≤ ‖p.2.2 x y - p₀.2.2 x y‖ :=
          Complex.abs_re_le_norm _
        rw [Complex.sub_re] at h2
        linarith [abs_le.mp (h2.trans (h1.trans hdist.le))]
      -- Each factor in the real kernel is monotonically decreasing in the exponent since base ∈ (0,1).
      have hK_le : posetSelbergKernelℝ P (fun x ↦ (p.1 x).re) (fun x ↦ (p.2.1 x).re)
            (fun x y ↦ (p.2.2 x y).re) t ≤
          posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - δ) (fun x ↦ (p₀.2.1 x).re - δ)
            (fun x y ↦ (p₀.2.2 x y).re - δ) t := by
        unfold posetSelbergKernelℝ
        refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun pq hpq ↦ ?_) (Finset.prod_nonneg fun x _ ↦ ?_)
        · refine Finset.prod_le_prod₀ (fun x _ ↦ ?_) (fun x _ ↦ ?_)
          · have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
            exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
          · have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
            refine mul_le_mul
              (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [ha_ge x]))
              (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx.2) (by linarith [hx.1]) (by linarith [hb_ge x]))
              (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
              (Real.rpow_nonneg hx.1.le _)
        · refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun pq hpq ↦ ?_)
          have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
          have hpos : 0 < |t pq.1 - t pq.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (ht.2 h))
          have hlt1 : |t pq.1 - t pq.2| < 1 := by
            have h1 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 pq.1
            have h2 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 pq.2
            rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le (hc_ge pq.1 pq.2)
        · exact Real.rpow_nonneg (abs_nonneg _) _
        · have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
          exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
      -- Direct product inequality: `K(-δ) / K(-2δ) = ∏ (t x)^δ (1 - t x)^δ ∏ |t p - t q|^δ`.
      have hfactor_le :
          posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - δ) (fun x ↦ (p₀.2.1 x).re - δ)
              (fun x y ↦ (p₀.2.2 x y).re - δ) t =
            posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - 2 * δ) (fun x ↦ (p₀.2.1 x).re - 2 * δ)
              (fun x y ↦ (p₀.2.2 x y).re - 2 * δ) t *
            ((∏ x : P, (t x) ^ δ * (1 - t x) ^ δ) *
              ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ δ) := by
        unfold posetSelbergKernelℝ
        rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun x _ ↦ ?_
          have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
          rw [mul_mul_mul_comm, ← Real.rpow_add hx.1, ← Real.rpow_add (sub_pos.mpr hx.2)]
          congr 2 <;> ring
        · refine Finset.prod_congr rfl fun pq hpq ↦ ?_
          have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
          have hpos : 0 < |t pq.1 - t pq.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (ht.2 h))
          rw [← Real.rpow_add hpos]
          congr 1; ring
      let Pδ : ℝ := (∏ x : P, (t x) ^ δ * (1 - t x) ^ δ) *
        ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ δ
      have hterm1_nn : ∀ x : P, 0 ≤ (t x) ^ δ * (1 - t x) ^ δ := fun x ↦ by
        have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
        exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
      have hterm1_le1 : ∀ x : P, (t x) ^ δ * (1 - t x) ^ δ ≤ 1 := fun x ↦ by
        have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
        exact (mul_le_mul (Real.rpow_le_one hx.1.le hx.2.le hδ_pos.le)
          (Real.rpow_le_one (sub_pos.mpr hx.2).le (by linarith [hx.1]) hδ_pos.le)
          (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) zero_le_one).trans (by norm_num)
      have hterm2_le1 : ∀ pq : P × P, |t pq.1 - t pq.2| ^ δ ≤ 1 := fun pq ↦ by
        have h1 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 pq.1
        have h2 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 pq.2
        have hle : |t pq.1 - t pq.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        exact Real.rpow_le_one (abs_nonneg _) hle hδ_pos.le
      have hprod1_le1 : ∀ s : Finset P, ∏ x ∈ s, (t x) ^ δ * (1 - t x) ^ δ ≤ 1 := fun s ↦
        Finset.prod_le_one₀ (fun x _ ↦ hterm1_nn x) (fun x _ ↦ hterm1_le1 x)
      have hprod2_le1 : ∀ s : Finset (P × P), ∏ pq ∈ s, |t pq.1 - t pq.2| ^ δ ≤ 1 := fun s ↦
        Finset.prod_le_one₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun pq _ ↦ hterm2_le1 pq)
      have hP_le_tx : ∀ x₀ : P, Pδ ≤ (t x₀) ^ δ := fun x₀ ↦ by
        have hprod1 : ∏ x : P, (t x) ^ δ * (1 - t x) ^ δ ≤ (t x₀) ^ δ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀)]
          have hx₀ := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x₀
          have h1m : (1 - t x₀) ^ δ ≤ 1 :=
            Real.rpow_le_one (sub_pos.mpr hx₀.2).le (by linarith [hx₀.1]) hδ_pos.le
          calc ((t x₀) ^ δ * (1 - t x₀) ^ δ) * ∏ x ∈ Finset.univ.erase x₀, (t x) ^ δ * (1 - t x) ^ δ
              ≤ ((t x₀) ^ δ * (1 - t x₀) ^ δ) * 1 :=
                mul_le_mul_of_nonneg_left (hprod1_le1 _) (hterm1_nn x₀)
            _ = (t x₀) ^ δ * (1 - t x₀) ^ δ := mul_one _
            _ ≤ (t x₀) ^ δ * 1 := mul_le_mul_of_nonneg_left h1m (Real.rpow_nonneg hx₀.1.le _)
            _ = (t x₀) ^ δ := mul_one _
        exact (mul_le_of_le_one_right (Finset.prod_nonneg fun x _ ↦ hterm1_nn x) (hprod2_le1 _)).trans hprod1
      have hP_le_1mtx : ∀ x₀ : P, Pδ ≤ (1 - t x₀) ^ δ := fun x₀ ↦ by
        have hprod1 : ∏ x : P, (t x) ^ δ * (1 - t x) ^ δ ≤ (1 - t x₀) ^ δ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀)]
          have hx₀ := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x₀
          have ht0 : (t x₀) ^ δ ≤ 1 := Real.rpow_le_one hx₀.1.le hx₀.2.le hδ_pos.le
          calc ((t x₀) ^ δ * (1 - t x₀) ^ δ) * ∏ x ∈ Finset.univ.erase x₀, (t x) ^ δ * (1 - t x) ^ δ
              ≤ ((t x₀) ^ δ * (1 - t x₀) ^ δ) * 1 :=
                mul_le_mul_of_nonneg_left (hprod1_le1 _) (hterm1_nn x₀)
            _ = (t x₀) ^ δ * (1 - t x₀) ^ δ := mul_one _
            _ ≤ 1 * (1 - t x₀) ^ δ := mul_le_mul_of_nonneg_right ht0 (Real.rpow_nonneg (sub_pos.mpr hx₀.2).le _)
            _ = (1 - t x₀) ^ δ := one_mul _
        exact (mul_le_of_le_one_right (Finset.prod_nonneg fun x _ ↦ hterm1_nn x) (hprod2_le1 _)).trans hprod1
      have hP_le_diff : ∀ pq₀ ∈ (Finset.univ : Finset P).offDiag, Pδ ≤ |t pq₀.1 - t pq₀.2| ^ δ := fun pq₀ hpq₀ ↦ by
        have hprod2 : ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ δ ≤
            |t pq₀.1 - t pq₀.2| ^ δ := by
          rw [← Finset.mul_prod_erase _ _ hpq₀]
          exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) (hprod2_le1 _)
        exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (hprod1_le1 _)).trans hprod2
      have hP_mul_log : Pδ * ‖kernelLogLinear t‖ ≤ C := by
        have hP_nn : 0 ≤ Pδ := mul_nonneg
          (Finset.prod_nonneg fun x _ ↦ by
            have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
            exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _))
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        refine (mul_le_mul_of_nonneg_left (norm_kernelLogLinear_le t) hP_nn).trans ?_
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        have s1 : ∑ x : P, Pδ * |Real.log (t x)| ≤ (Fintype.card P : ℝ) * δ⁻¹ := by
          calc ∑ x : P, Pδ * |Real.log (t x)|
              ≤ ∑ _x : P, δ⁻¹ := Finset.sum_le_sum fun x _ ↦ by
                have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
                calc Pδ * |Real.log (t x)|
                    ≤ (t x) ^ δ * (δ⁻¹ * (t x) ^ (-δ)) :=
                      mul_le_mul (hP_le_tx x) (abs_log_le_inv_mul_rpow_neg hx.1 hx.2 hδ_pos)
                        (abs_nonneg _) (Real.rpow_nonneg hx.1.le _)
                  _ = δ⁻¹ * ((t x) ^ δ * (t x) ^ (-δ)) := by ring
                  _ = δ⁻¹ := by rw [← Real.rpow_add hx.1, add_neg_cancel, Real.rpow_zero, mul_one]
            _ = (Fintype.card P : ℝ) * δ⁻¹ := by simp [Finset.sum_const]
        have s2 : ∑ x : P, Pδ * |Real.log (1 - t x)| ≤ (Fintype.card P : ℝ) * δ⁻¹ := by
          calc ∑ x : P, Pδ * |Real.log (1 - t x)|
              ≤ ∑ _x : P, δ⁻¹ := Finset.sum_le_sum fun x _ ↦ by
                have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
                have hpos : 0 < 1 - t x := sub_pos.mpr hx.2
                have hlt1 : 1 - t x < 1 := by linarith [hx.1]
                calc Pδ * |Real.log (1 - t x)|
                    ≤ (1 - t x) ^ δ * (δ⁻¹ * (1 - t x) ^ (-δ)) :=
                      mul_le_mul (hP_le_1mtx x) (abs_log_le_inv_mul_rpow_neg hpos hlt1 hδ_pos)
                        (abs_nonneg _) (Real.rpow_nonneg hpos.le _)
                  _ = δ⁻¹ * ((1 - t x) ^ δ * (1 - t x) ^ (-δ)) := by ring
                  _ = δ⁻¹ := by rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
            _ = (Fintype.card P : ℝ) * δ⁻¹ := by simp [Finset.sum_const]
        have s3 : ∑ pq ∈ (Finset.univ : Finset P).offDiag, Pδ * |Real.log (|t pq.1 - t pq.2|)| ≤
            ((Finset.univ : Finset P).offDiag.card : ℝ) * δ⁻¹ := by
          calc ∑ pq ∈ (Finset.univ : Finset P).offDiag, Pδ * |Real.log (|t pq.1 - t pq.2|)|
              ≤ ∑ _pq ∈ (Finset.univ : Finset P).offDiag, δ⁻¹ := Finset.sum_le_sum fun pq hpq ↦ by
                have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
                have hpos : 0 < |t pq.1 - t pq.2| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (ht.2 h))
                have hlt1 : |t pq.1 - t pq.2| < 1 := by
                  have h1 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 pq.1
                  have h2 := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 pq.2
                  rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
                calc Pδ * |Real.log (|t pq.1 - t pq.2|)|
                    ≤ |t pq.1 - t pq.2| ^ δ * (δ⁻¹ * |t pq.1 - t pq.2| ^ (-δ)) :=
                      mul_le_mul (hP_le_diff pq hpq) (abs_log_le_inv_mul_rpow_neg hpos hlt1 hδ_pos)
                        (abs_nonneg _) (Real.rpow_nonneg hpos.le _)
                  _ = δ⁻¹ * (|t pq.1 - t pq.2| ^ δ * |t pq.1 - t pq.2| ^ (-δ)) := by ring
                  _ = δ⁻¹ := by rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
            _ = ((Finset.univ : Finset P).offDiag.card : ℝ) * δ⁻¹ := by simp [Finset.sum_const]
        dsimp [C]
        push_cast
        linarith
      have hK2_nn : 0 ≤ posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - 2 * δ)
          (fun x ↦ (p₀.2.1 x).re - 2 * δ) (fun x y ↦ (p₀.2.2 x y).re - 2 * δ) t := by
        unfold posetSelbergKernelℝ
        refine mul_nonneg (Finset.prod_nonneg fun x _ ↦ ?_) (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        have hx := (MultipleZeta.mem_orderPolytope_iff.mp ht.1).1 x
        exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
      calc posetSelbergKernelℝ P (fun x ↦ (p.1 x).re) (fun x ↦ (p.2.1 x).re)
              (fun x y ↦ (p.2.2 x y).re) t * ‖kernelLogLinear t‖
          ≤ posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - δ) (fun x ↦ (p₀.2.1 x).re - δ)
              (fun x y ↦ (p₀.2.2 x y).re - δ) t * ‖kernelLogLinear t‖ :=
            mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
        _ = posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - 2 * δ) (fun x ↦ (p₀.2.1 x).re - 2 * δ)
              (fun x y ↦ (p₀.2.2 x y).re - 2 * δ) t * (Pδ * ‖kernelLogLinear t‖) := by
            rw [hfactor_le, mul_assoc]
        _ ≤ posetSelbergKernelℝ P (fun x ↦ (p₀.1 x).re - 2 * δ) (fun x ↦ (p₀.2.1 x).re - 2 * δ)
              (fun x y ↦ (p₀.2.2 x y).re - 2 * δ) t * C :=
            mul_le_mul_of_nonneg_left hP_mul_log hK2_nn
        _ = bound t := mul_comm _ _
    · filter_upwards [ae_mem_orderPolytopeInj P] with t ht p _
      exact hasFDerivAt_posetSelbergKernelℂ p ht
  exact hderiv.differentiableAt

end IntegrabilityAndHolomorphy

section QuotientPoset

/-- The quotient poset `P / K` obtained by collapsing an order-convex subset `K ⊆ P` to a single
vertex `none`, keeping `some x` for `x ∉ K`. -/
structure QuotientPoset (P : Type*) [PartialOrder P] (K : Finset P)
    (hK : Set.OrdConnected (K : Set P)) where
  val : Option {x : P // x ∉ K}

/-- Quotient order relation on `P / K`, including the transitive closure term across `K`. -/
def quotientLE {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : Set.OrdConnected (K : Set P)) (u v : QuotientPoset P K hK) : Prop :=
  match u.val, v.val with
  | none, none => True
  | some x, none => ∃ k ∈ K, x.1 ≤ k
  | none, some y => ∃ k ∈ K, k ≤ y.1
  | some x, some y => x.1 ≤ y.1 ∨ (∃ k₁ ∈ K, ∃ k₂ ∈ K, x.1 ≤ k₁ ∧ k₂ ≤ y.1)

instance instPartialOrderQuotientPoset {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : Set.OrdConnected (K : Set P)) : PartialOrder (QuotientPoset P K hK) where
  le := quotientLE hK
  le_refl u := by
    rcases u with ⟨u⟩
    cases u with
    | none => trivial
    | some x => exact Or.inl le_rfl
  le_trans u v w huv hvw := by
    rcases u with ⟨u⟩; rcases v with ⟨v⟩; rcases w with ⟨w⟩
    cases u with
    | none =>
      cases v with
      | none =>
        cases w with
        | none => trivial
        | some z => exact hvw
      | some y =>
        cases w with
        | none => trivial
        | some z =>
          obtain ⟨k, hk, hky⟩ := huv
          rcases hvw with hyz | ⟨k₁, hk₁, k₂, hk₂, _, hk₂z⟩
          · exact ⟨k, hk, hky.trans hyz⟩
          · exact ⟨k₂, hk₂, hk₂z⟩
    | some x =>
      cases v with
      | none =>
        cases w with
        | none => exact huv
        | some z =>
          obtain ⟨k₁, hk₁, hxk₁⟩ := huv
          obtain ⟨k₂, hk₂, hk₂z⟩ := hvw
          exact Or.inr ⟨k₁, hk₁, k₂, hk₂, hxk₁, hk₂z⟩
      | some y =>
        cases w with
        | none =>
          rcases huv with hxy | ⟨k₁, hk₁, _, _, hxk₁, _⟩
          · obtain ⟨k, hk, hyk⟩ := hvw
            exact ⟨k, hk, hxy.trans hyk⟩
          · exact ⟨k₁, hk₁, hxk₁⟩
        | some z =>
          rcases huv with hxy | ⟨k₁, hk₁, k₂, hk₂, hxk₁, hk₂y⟩
          · rcases hvw with hyz | ⟨k₁', hk₁', k₂', hk₂', hyk₁', hk₂'z⟩
            · exact Or.inl (hxy.trans hyz)
            · exact Or.inr ⟨k₁', hk₁', k₂', hk₂', hxy.trans hyk₁', hk₂'z⟩
          · rcases hvw with hyz | ⟨k₁', hk₁', k₂', hk₂', hyk₁', hk₂'z⟩
            · exact Or.inr ⟨k₁, hk₁, k₂, hk₂, hxk₁, hk₂y.trans hyz⟩
            · exact Or.inr ⟨k₁, hk₁, k₂', hk₂', hxk₁, hk₂'z⟩
  le_antisymm u v huv hvu := by
    rcases u with ⟨u⟩; rcases v with ⟨v⟩
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some y =>
        obtain ⟨k₁, hk₁, hk₁y⟩ := huv
        obtain ⟨k₂, hk₂, hyk₂⟩ := hvu
        have hyK : y.1 ∈ (K : Set P) := hK.out hk₁ hk₂ ⟨hk₁y, hyk₂⟩
        exact absurd hyK y.2
    | some x =>
      cases v with
      | none =>
        obtain ⟨k₁, hk₁, hxk₁⟩ := huv
        obtain ⟨k₂, hk₂, hk₂x⟩ := hvu
        have hxK : x.1 ∈ (K : Set P) := hK.out hk₂ hk₁ ⟨hk₂x, hxk₁⟩
        exact absurd hxK x.2
      | some y =>
        rcases huv with hxy | ⟨k₁, hk₁, k₂, hk₂, hxk₁, hk₂y⟩
        · rcases hvu with hyx | ⟨k₁', hk₁', k₂', hk₂', hyk₁', hk₂'x⟩
          · exact congrArg QuotientPoset.mk (congrArg some (Subtype.ext (le_antisymm hxy hyx)))
          · have hxK : x.1 ∈ (K : Set P) := hK.out hk₂' hk₁' ⟨hk₂'x, hxy.trans hyk₁'⟩
            exact absurd hxK x.2
        · rcases hvu with hyx | ⟨k₁', hk₁', k₂', hk₂', hyk₁', hk₂'x⟩
          · have hxK : x.1 ∈ (K : Set P) := hK.out hk₂ hk₁ ⟨hk₂y.trans hyx, hxk₁⟩
            exact absurd hxK x.2
          · have hxK : x.1 ∈ (K : Set P) := hK.out hk₂' hk₁ ⟨hk₂'x, hxk₁⟩
            exact absurd hxK x.2

noncomputable instance instFintypeQuotientPoset {P : Type*} [Fintype P] [PartialOrder P]
    {K : Finset P} (hK : Set.OrdConnected (K : Set P)) :
    Fintype (QuotientPoset P K hK) :=
  Fintype.ofEquiv (Option {x : P // x ∉ K})
    ⟨QuotientPoset.mk, QuotientPoset.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical quotient projection `P → QuotientPoset P K hK`. -/
noncomputable def quotientProj {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : Set.OrdConnected (K : Set P)) (x : P) : QuotientPoset P K hK :=
  if h : x ∈ K then ⟨none⟩ else ⟨some ⟨x, h⟩⟩

lemma quotientProj_monotone {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : Set.OrdConnected (K : Set P)) : Monotone (quotientProj hK) := by
  intro x y hxy
  unfold quotientProj
  split_ifs with hx hy hy
  · trivial
  · exact ⟨x, hx, hxy⟩
  · exact ⟨y, hy, hxy⟩
  · exact Or.inl hxy

lemma quotientProj_surjective {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : Set.OrdConnected (K : Set P)) (hKne : K.Nonempty) :
    Function.Surjective (quotientProj hK) := by
  rintro ⟨_ | ⟨x, hx⟩⟩
  · obtain ⟨k, hk⟩ := hKne
    exact ⟨k, by simp [quotientProj, hk]⟩
  · exact ⟨x, by simp [quotientProj, hx]⟩

lemma preimage_quotientProj_isUpperSet {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : Set.OrdConnected (K : Set P)) {U : Set (QuotientPoset P K hK)}
    (hU : IsUpperSet U) : IsUpperSet (quotientProj hK ⁻¹' U) :=
  fun _ _ hxy hx ↦ hU (quotientProj_monotone hK hxy) hx

lemma preimage_quotientProj_isLowerSet {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : Set.OrdConnected (K : Set P)) {D : Set (QuotientPoset P K hK)}
    (hD : IsLowerSet D) : IsLowerSet (quotientProj hK ⁻¹' D) :=
  fun _ _ hxy hx ↦ hD (quotientProj_monotone hK hxy) hx

lemma preimage_quotientProj_ordConnected {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : Set.OrdConnected (K : Set P)) {S : Set (QuotientPoset P K hK)}
    (hS : Set.OrdConnected S) : Set.OrdConnected (quotientProj hK ⁻¹' S) :=
  ⟨fun _ hx _ hy _z hz ↦ hS.out hx hy ⟨quotientProj_monotone hK hz.1, quotientProj_monotone hK hz.2⟩⟩

end QuotientPoset

end PosetSelbergMeromorphic
