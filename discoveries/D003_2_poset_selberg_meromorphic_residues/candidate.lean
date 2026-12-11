import HelperIrredundancySelberg
import PaperLib.NumberTheory.MultipleZeta.PosetIntegral

/-!
# Meromorphic Continuation, Zero-Spurious-Pole Entire Regularization,
# and Operadic Wall Residues for Poset Selberg–Beta Integrals

For any finite poset `P`, let `MultipleZeta.orderPolytope P ⊆ (0, 1)^P` be its open order polytope
(under the order-reversing convention `y < x → t x < t y`) and consider the complex-parameter
inhomogeneous signed Selberg–Beta integral
$$I_P^{\mathbb{C}}(a, b, c) = \int_{\Delta_P}
  \Bigl(\prod_{x \in P} t_x^{a_x - 1} (1 - t_x)^{b_x - 1}\Bigr)
  \Bigl(\prod_{x \ne y} |t_x - t_y|^{c_{xy}}\Bigr)\,dt.$$

This file exposes the five main theorems proved across the precompiled helper stack
(`HelperD004`, `HelperCore`, `HelperMellin`, `HelperCartesianTree`, `HelperCartesian`,
`HelperResiduesBase`, `HelperResiduesLower`, `HelperResiduesCvx`, `HelperIrredundancySelberg`),
together with three non-degenerate top-level `example` verifications:
1. **Main Theorem 1**: Exact complex convergence tube `Ω_P^ℂ` and joint holomorphy on `Ω_P^ℂ`.
2. **Main Theorem 2**: Unique global entire regularization `Ĩ_P : ParamSpace P → ℂ` with
   `I_P^ℂ = Ĩ_P · G_P` on `Ω_P^ℂ` (eliminating all reducible-subset spurious poles via
   Cartesian-tree / associahedron monomialization and recursive Mellin integration by parts).
3. **Main Theorem 3**: Exact operadic residue factorization along all three wall families —
   upper-set walls `L_U^up = 0`, lower-set walls `L_D^lo = 0` (via `Pᵒᵈ` duality), and
   order-convex collision walls `L_K^cvx = 0` (via the transitive-closure quotient poset `P / K`).
4. **Main Theorem 4**: Complete irredundancy of the pole hyperplane arrangement — every wall
   `w : Wall P` carries an explicit real interior point with strictly positive real residue,
   `Ĩ_P(p₀) ≠ 0`, and a genuine unremovable simple pole along every transverse complex direction.
5. **Main Theorem 5**: Classical Selberg specialization on the discrete antichain `AntichainPoset n`
   and exact `n = 2` collision-wall residue `2 B(2σ - 1, 2τ - 1)` at `θ = -1/2`.
-/

namespace PosetSelbergMeromorphic

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical

/-! ### Main Theorem 1: Exact Complex Convergence Tube & Joint Holomorphy -/

/-- **Main Theorem 1a (Exact Complex Integrability Criterion)**:
`posetSelbergKernelℂ P p` is integrable on `MultipleZeta.orderPolytope P` if and only if
`p ∈ posetSelbergTube P`. -/
theorem main_integrableOn_orderPolytope_selbergℂ_iff
    {P : Type*} [Fintype P] [PartialOrder P] (p : ParamSpace P) :
    IntegrableOn (posetSelbergKernelℂ P p) (MultipleZeta.orderPolytope P) ↔
      p ∈ posetSelbergTube P :=
  integrableOn_orderPolytope_selbergℂ_iff p

/-- **Main Theorem 1b (Joint Holomorphy on the Convergence Tube)**:
`posetSelbergIntegralℂ P` is complex-differentiable on the open tube `posetSelbergTube P`. -/
theorem main_differentiableOn_posetSelbergIntegralℂ
    (P : Type*) [Fintype P] [PartialOrder P] :
    IsOpen (posetSelbergTube P) ∧
    DifferentiableOn ℂ (posetSelbergIntegralℂ P) (posetSelbergTube P) :=
  ⟨isOpen_posetSelbergTube P, differentiableOn_posetSelbergIntegralℂ P⟩

/-! ### Main Theorem 2: Unique Global Entire Regularization (Zero Spurious Poles) -/

/-- **Main Theorem 2 (Global Entire Regularization & Uniqueness)**:
There exists a unique entire function `F : ParamSpace P → ℂ` (`Differentiable ℂ F`) such that
`posetSelbergIntegralℂ P p = F p * posetSelbergGammaProd P p` for all `p ∈ posetSelbergTube P`,
namely `posetSelbergEntire P`. -/
theorem main_existsUnique_entire_posetSelberg_regularization
    (P : Type*) [Fintype P] [PartialOrder P] :
    ∃! F : ParamSpace P → ℂ,
      Differentiable ℂ F ∧
      ∀ p ∈ posetSelbergTube P,
        posetSelbergIntegralℂ P p = F p * posetSelbergGammaProd P p :=
  existsUnique_entire_posetSelberg_regularization P

/-! ### Main Theorem 3: Exact Operadic Wall Residues (Upper, Lower, Order-Convex) -/

/-- **Main Theorem 3a (Upper-Set Wall Residue)**:
At any interior point `p₀` of an upper-set wall `Wall.upper U hU` and along any transverse complex
direction `v`, the simple-pole residue of `posetSelbergExt P` factors as the outer integral on
`P \ U` times the sum of inner integrals on `U \ {m}` over `m ∈ min(U)`. -/
theorem main_posetSelberg_residue_upper
    {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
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
            posetSelbergIntegralℂ {u : P // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀))) :=
  posetSelberg_residue_upper U hU h0 hpos hv

/-- **Main Theorem 3b (Lower-Set Wall Residue)**:
At any interior point `p₀` of a lower-set wall `Wall.lower D hD` and along any transverse complex
direction `v`, the simple-pole residue of `posetSelbergExt P` factors as the outer integral on
`P \ D` times the sum of inner integrals on `D \ {m}` over `m ∈ max(D)`. -/
theorem main_posetSelberg_residue_lower
    {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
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
            posetSelbergIntegralℂ {d : P // d ∈ D ∧ d ≠ m} (lowerInnerParam D m p₀))) :=
  posetSelberg_residue_lower D hD h0 hpos hv

/-- **Main Theorem 3c (Order-Convex Collision Wall Residue via Quotient Poset `P / K`)**:
At any interior point `p₀` of an order-convex collision wall `Wall.cvx K hK` (`|K| ≥ 2`) and along
any transverse complex direction `v`, the simple-pole residue of `posetSelbergExt P` factors as
the outer integral on the quotient poset `QuotientPoset P K` times the sum of inner integrals on
`K \ {m, M}` over `(m, M) ∈ min(K) × max(K)` (`m ≠ M`). -/
theorem main_posetSelberg_residue_ordConnected
    {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (K : Finset P) (hK : K ∈ cvxWalls P)
    {p₀ : ParamSpace P}
    (h0 : wallFunctional (Wall.cvx K hK) p₀ = 0)
    (hpos : ∀ w : Wall P, w ≠ Wall.cvx K hK → 0 < (wallFunctional w p₀).re)
    {v : ParamSpace P} (hv : wallFunctional (Wall.cvx K hK) (p₀ + v) ≠ 0) :
    Tendsto
      (fun z : ℂ ↦ wallFunctional (Wall.cvx K hK) (p₀ + z • v) *
        posetSelbergExt P (p₀ + z • v))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (posetSelbergIntegralℂ (QuotientPoset P K (Finset.mem_filter.mp hK).2.2)
            (cvxOuterParam K (Finset.mem_filter.mp hK).2.2 p₀) *
          ∑ p ∈ cvxMinMaxFinset K,
            posetSelbergIntegralℂ {x : P // x ∈ K ∧ x ≠ p.1 ∧ x ≠ p.2}
              (cvxInnerParam K p.1 p.2 p₀))) :=
  posetSelberg_residue_ordConnected K hK h0 hpos hv

/-! ### Main Theorem 4: Complete Irredundancy of the Pole Hyperplane Arrangement -/

/-- **Main Theorem 4 (Pole Hyperplane Irredundancy)**:
Every wall `w : Wall P` is a genuine, unremovable simple-pole hyperplane of `posetSelbergExt P`. -/
theorem main_posetSelberg_poleHyperplanes_irredundant
    {P : Type*} [Fintype P] [PartialOrder P]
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
        ¬ ContinuousAt (fun z : ℂ ↦ posetSelbergExt P (p₀ + z • v)) 0 :=
  posetSelberg_poleHyperplanes_irredundant w

/-! ### Main Theorem 5: Classical Selberg Specialization & `n = 2` Collision Wall Residue -/

/-- **Main Theorem 5a (Classical Selberg Global Entire Regularization)**:
The regularized classical `n`-dimensional Selberg integral is entire on `ℂ³` and agrees with
the classical Selberg integral on the convergence tube. -/
theorem main_selberg_entire_regularization (n : ℕ) :
    Differentiable ℂ (fun q : ℂ × ℂ × ℂ ↦ selbergEntire n q.1 q.2.1 q.2.2) ∧
    ∀ σ τ θ : ℂ, selbergParam n σ τ θ ∈ posetSelbergTube (AntichainPoset n) →
      selbergExt n σ τ θ = posetSelbergIntegralℂ (AntichainPoset n) (selbergParam n σ τ θ) :=
  selberg_entire_regularization n

/-- **Main Theorem 5b (`n = 2` Classical Selberg Collision Residue at `θ = -1/2`)**:
For `1/2 < σ.re` and `1/2 < τ.re`, `(2 * z) * selbergExt 2 σ τ (-1/2 + z)` tends to
`2 * B(2σ - 1, 2τ - 1) = 2 * Γ(2σ - 1) Γ(2τ - 1) / Γ(2σ + 2τ - 2)` as `z → 0`. -/
theorem main_selberg2_collision_residue {σ τ : ℂ}
    (hσ : (1 / 2 : ℝ) < σ.re) (hτ : (1 / 2 : ℝ) < τ.re) :
    Tendsto (fun z : ℂ ↦ (2 * z) * selbergExt 2 σ τ (-1 / 2 + z))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (2 * Complex.betaIntegral (2 * σ - 1) (2 * τ - 1))) ∧
    2 * Complex.betaIntegral (2 * σ - 1) (2 * τ - 1) =
      2 * (Complex.Gamma (2 * σ - 1) * Complex.Gamma (2 * τ - 1) /
        Complex.Gamma (2 * σ + 2 * τ - 2)) :=
  selberg2_collision_residue hσ hτ

/-! ### Concrete Non-Degenerate Top-Level Examples -/

/-- **Example 1 (`P = Fin 1`)**:
At `(a, b, c) = (0, 1, 0)` along the transverse direction `v = (1, 0, 0)`, the meromorphic
continuation `posetSelbergExt (Fin 1)` has an exact simple pole with residue `1`. -/
example :
    Tendsto
      (fun z : ℂ ↦
        z * posetSelbergExt (Fin 1)
          ((fun _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ 0) + z • (fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
  let U : Finset (Fin 1) := Finset.univ
  have hU : U ∈ upperWalls (Fin 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty,
      fun _ _ _ _ ↦ Finset.mem_univ _⟩
  let p₀ : ParamSpace (Fin 1) := (fun _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ 0)
  let v : ParamSpace (Fin 1) := (fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0)
  have h0 : wallFunctional (Wall.upper U hU) p₀ = 0 := by
    simp [wallFunctional, upperFunctional, U, p₀]
  have hpos : ∀ w : Wall (Fin 1), w ≠ Wall.upper U hU → 0 < (wallFunctional w p₀).re := by
    intro w hw
    cases w with
    | upper U' hU' =>
      exfalso
      apply hw
      have hU'eq : U' = U := by
        ext x
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hU').2.1
        have hxy : x = y := Subsingleton.elim x y
        subst hxy
        simp only [U, Finset.mem_univ, iff_true]
        exact hy
      subst hU'eq; rfl
    | lower D hD =>
      have hDeq : D = Finset.univ := by
        ext x
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hD).2.1
        have hxy : x = y := Subsingleton.elim x y
        subst hxy
        simp only [Finset.mem_univ, iff_true]
        exact hy
      subst hDeq
      simp [wallFunctional, lowerFunctional, p₀]
    | cvx K hK =>
      have hcard := (Finset.mem_filter.mp hK).2.1
      have hle : K.card ≤ 1 := by simpa using Finset.card_le_univ K
      omega
  have hv : wallFunctional (Wall.upper U hU) (p₀ + v) ≠ 0 := by
    simp [wallFunctional, upperFunctional, U, p₀, v]
  have hres := main_posetSelberg_residue_upper U hU h0 hpos hv
  have hfun : ∀ z : ℂ, wallFunctional (Wall.upper U hU) (p₀ + z • v) = z := fun z ↦ by
    simp [wallFunctional, upperFunctional, U, p₀, v]
  have hL : (fun z : ℂ ↦ wallFunctional (Wall.upper U hU) (p₀ + z • v) *
      posetSelbergExt (Fin 1) (p₀ + z • v)) =
      (fun z : ℂ ↦ z * posetSelbergExt (Fin 1) (p₀ + z • v)) := by
    funext z; rw [hfun z]
  rw [hL] at hres
  have hEmptyOut : IsEmpty {x : Fin 1 // x ∉ U} := ⟨fun x ↦ x.2 (Finset.mem_univ _)⟩
  have hEmptyIn : ∀ m : Fin 1, IsEmpty {u : Fin 1 // u ∈ U ∧ u ≠ m} := fun m ↦
    ⟨fun u ↦ u.2.2 (Subsingleton.elim u.1 m)⟩
  have hmin : upperMinFinset U = {(0 : Fin 1)} := by
    ext x
    simp only [upperMinFinset, Finset.mem_filter, Finset.mem_singleton, U, Finset.mem_univ,
      true_and]
    constructor
    · intro _; exact Subsingleton.elim x 0
    · intro _ y _ _; exact Subsingleton.elim y x
  have hout1 : posetSelbergIntegralℂ {x : Fin 1 // x ∉ U} (upperOuterParam U p₀) = 1 :=
    @posetSelbergIntegralℂ_of_isEmpty _ _ _ _ hEmptyOut _
  have hin1 : ∀ m : Fin 1,
      posetSelbergIntegralℂ {u : Fin 1 // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) = 1 := fun m ↦
    @posetSelbergIntegralℂ_of_isEmpty _ _ _ _ (hEmptyIn m) _
  rw [hout1, one_mul] at hres
  have hsum1 : ∑ m ∈ upperMinFinset U,
      posetSelbergIntegralℂ {u : Fin 1 // u ∈ U ∧ u ≠ m} (upperInnerParam U m p₀) = 1 := by
    rw [hmin, Finset.sum_singleton]; exact hin1 0
  have hres' : Tendsto (fun z : ℂ ↦ z * posetSelbergExt (Fin 1) (p₀ + z • v))
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    convert hres using 2
    convert hsum1.symm
  exact hres'

/-- **Example 2 (`P = AntichainPoset 2`, Classical 2D Selberg Integral at `θ = -1/2`)**:
At `σ = 1, τ = 1`, the collision wall `θ = -1/2` has exact residue `2 * B(1, 1) = 2`. -/
example :
    Tendsto (fun z : ℂ ↦ (2 * z) * selbergExt 2 1 1 (-1 / 2 + z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (2 : ℂ)) := by
  have h := (main_selberg2_collision_residue (σ := 1) (τ := 1) (by norm_num) (by norm_num))
  have hval : 2 * Complex.betaIntegral (2 * (1 : ℂ) - 1) (2 * (1 : ℂ) - 1) = 2 := by
    rw [h.2]
    norm_num [Complex.Gamma_one, Complex.Gamma_nat_eq_factorial]
  have h1 := h.1
  rwa [hval] at h1

/-- 3-element V-shaped poset `{bot, left, right}` with `bot < left`, `bot < right`, and
`left ∥ right` — a non-chain, non-antichain poset. -/
inductive VPoset
  | bot
  | left
  | right
  deriving DecidableEq

instance : Fintype VPoset where
  elems := {.bot, .left, .right}
  complete x := by cases x <;> simp

instance : PartialOrder VPoset where
  le a b := a = .bot ∨ a = b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with rfl | h
      · rfl
      · exact h.symm
    · rfl

instance : DecidableRel (· ≤ · : VPoset → VPoset → Prop) := fun a b ↦
  inferInstanceAs (Decidable (a = .bot ∨ a = b))

/-- **Example 3 (Non-Chain, Non-Antichain V-Poset & Quotient Poset `VPoset / {bot, left}`)**:
On `VPoset` (where `bot < left` and `left ∥ right`), the order-convex subset `K = {bot, left}`
yields a 2-element quotient poset `QuotientPoset VPoset K` and a genuine unremovable simple-pole
hyperplane `Wall.cvx K hK` with strictly positive real residue and `Ĩ_{VPoset}(p₀) ≠ 0`. -/
example :
    (VPoset.bot < VPoset.left) ∧
    (¬ VPoset.left ≤ VPoset.right ∧ ¬ VPoset.right ≤ VPoset.left) ∧
    ∃ (hKord : Set.OrdConnected (({VPoset.bot, VPoset.left} : Finset VPoset) : Set VPoset))
      (hK : ({VPoset.bot, VPoset.left} : Finset VPoset) ∈ cvxWalls VPoset),
      Fintype.card (QuotientPoset VPoset {VPoset.bot, VPoset.left} hKord) = 2 ∧
      ∃ p₀ : ParamSpace VPoset,
        IsRealParam p₀ ∧
        wallFunctional (Wall.cvx {VPoset.bot, VPoset.left} hK) p₀ = 0 ∧
        0 < (wallResidueValue (Wall.cvx {VPoset.bot, VPoset.left} hK) p₀).re ∧
        posetSelbergEntire VPoset p₀ ≠ 0 ∧
        ∀ v : ParamSpace VPoset,
          wallFunctional (Wall.cvx {VPoset.bot, VPoset.left} hK) (p₀ + v) ≠ 0 →
            Tendsto (fun z : ℂ ↦ ‖posetSelbergExt VPoset (p₀ + z • v)‖) (𝓝[≠] (0 : ℂ)) atTop := by
  have hlt : VPoset.bot < VPoset.left := by
    refine ⟨Or.inl rfl, ?_⟩
    intro h; rcases h with h | h <;> cases h
  have hincomp : ¬ VPoset.left ≤ VPoset.right ∧ ¬ VPoset.right ≤ VPoset.left := by
    constructor <;> (intro h; rcases h with h | h <;> cases h)
  let K : Finset VPoset := {.bot, .left}
  have hKord : Set.OrdConnected (K : Set VPoset) := by
    refine ⟨fun x hx y hy z ⟨hxz, hzy⟩ ↦ ?_⟩
    rcases hzy with rfl | rfl
    · simp [K]
    · exact hy
  have hKcard : 2 ≤ K.card := by decide
  have hK : K ∈ cvxWalls VPoset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKcard, hKord⟩
  have hQcard : Fintype.card (QuotientPoset VPoset K hKord) = 2 := by
    have e : QuotientPoset VPoset K hKord ≃ Option {x : VPoset // x ∉ K} :=
      ⟨QuotientPoset.val, QuotientPoset.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_option]
    have hcomp : Fintype.card {x : VPoset // x ∉ K} = 1 := by
      have e1 : {x : VPoset // x ∉ K} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨.right, by decide⟩,
         fun ⟨x, hx⟩ ↦ by cases x <;> first | exact absurd (by decide : _ ∈ K) hx | rfl,
         fun _ ↦ rfl⟩
      rw [Fintype.card_congr e1, Fintype.card_unit]
    omega
  obtain ⟨p₀, hreal, h0, _, _, hre, hent, hblow⟩ :=
    main_posetSelberg_poleHyperplanes_irredundant (Wall.cvx K hK)
  exact ⟨hlt, hincomp, hKord, hK, hQcard, p₀, hreal, h0, hre, hent, fun v hv ↦ (hblow v hv).1⟩

end PosetSelbergMeromorphic
