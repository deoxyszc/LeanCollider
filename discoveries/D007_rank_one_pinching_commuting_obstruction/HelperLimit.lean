import HelperExact
import HelperFixed
import HelperUpper

namespace HelperLimit

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperGram HelperUnitary HelperExact HelperFixed
  HelperUpper

/-! ### Fixed-endpoint commuting repair distance -/

/-- Set of operator-norm distances `‖pinchOp A - pinchOp C‖` over all unitary matrices `C`
whose rank-one pinching commutes with the standard pinching `pinchOp 1`. -/
def fixedEndpointRepairDistances
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Set ℝ :=
  { d : ℝ | ∃ C : Matrix ι ι ℂ,
      Cᴴ * C = 1 ∧
      Commute (pinchOp (1 : Matrix ι ι ℂ)) (pinchOp C) ∧
      d = ‖pinchOp A - pinchOp C‖ }

/-- Fixed-endpoint commuting repair distance for `A`, defined as the infimum over all
unitary `C` with `Commute (pinchOp 1) (pinchOp C)`. -/
noncomputable def fixedEndpointRepairDist
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  sInf (fixedEndpointRepairDistances A)

lemma fixedEndpointRepairDistances_nonempty
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (fixedEndpointRepairDistances A).Nonempty :=
  ⟨‖pinchOp A - pinchOp (1 : Matrix ι ι ℂ)‖,
    1, by simp, Commute.refl _, rfl⟩

lemma fixedEndpointRepairDistances_bddBelow
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    BddBelow (fixedEndpointRepairDistances A) := by
  refine ⟨0, ?_⟩
  rintro d ⟨C, _, _, rfl⟩
  exact norm_nonneg _

/-! ### Fixed-endpoint lower bound `√(1 - 1 / q)` without extra norm hypotheses -/

theorem fixed_endpoint_commuting_distance_lower_bound
    (q : ℕ) [Fact q.Prime]
    (C : Matrix (Idx q) (Idx q) ℂ)
    (hC : Cᴴ * C = 1)
    (hcomm : Commute (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)) (pinchOp C)) :
    Real.sqrt (1 - 1 / (q : ℝ)) ≤ ‖pinchOp (U q) - pinchOp C‖ := by
  have hsq : 1 - 1 / (q : ℝ) ≤ ‖pinchOp (U q) - pinchOp C‖ ^ 2 :=
    commute_one_pinchOp_distance_bound q C hC hcomm
      (le_of_eq (norm_centered_one_mul_U q))
  calc
    Real.sqrt (1 - 1 / (q : ℝ))
        ≤ Real.sqrt (‖pinchOp (U q) - pinchOp C‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖pinchOp (U q) - pinchOp C‖ := Real.sqrt_sq (norm_nonneg _)

theorem fixedEndpointRepairDist_U_ge (q : ℕ) [Fact q.Prime] :
    Real.sqrt (1 - 1 / (q : ℝ)) ≤ fixedEndpointRepairDist (U q) := by
  refine le_csInf (fixedEndpointRepairDistances_nonempty (U q)) ?_
  rintro d ⟨C, hC, hcomm, rfl⟩
  exact fixed_endpoint_commuting_distance_lower_bound q C hC hcomm

/-! ### Arbitrary-precision prime witness for fixed-endpoint obstruction -/

theorem exists_prime_commutator_depol_lt_and_fixedEndpointRepairDist_gt
    (ε r : ℝ) (hε : 0 < ε) (hr : r < 1) :
    ∃ (q : ℕ) (_ : Fact q.Prime),
      ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) -
        pinchOp (U q) * pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)‖ < ε ∧
      ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - depol‖ < ε ∧
      r < fixedEndpointRepairDist (U q) := by
  set r0 : ℝ := max r 0
  have hr0_nonneg : 0 ≤ r0 := le_max_right r 0
  have hr0_lt_one : r0 < 1 := max_lt hr zero_lt_one
  have h1_sub_r0_sq_pos : 0 < 1 - r0 ^ 2 := by nlinarith
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  set δ : ℝ := min (ε ^ 2) (1 - r0 ^ 2)
  have hδ_pos : 0 < δ := lt_min hε_sq_pos h1_sub_r0_sq_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  obtain ⟨q, hNq, hq_prime⟩ := Nat.exists_infinite_primes N
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_ge_N : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hNq
  have h_inv_δ_lt_q : 1 / δ < (q : ℝ) := lt_of_lt_of_le hN hq_ge_N
  have h_inv_q_lt_δ : 1 / (q : ℝ) < δ := by
    rw [div_lt_iff₀ hq_pos]
    have h1 : 1 < (q : ℝ) * δ := by
      have h2 := (div_lt_iff₀ hδ_pos).mp h_inv_δ_lt_q
      linarith
    linarith
  have h_inv_q_lt_ε_sq : 1 / (q : ℝ) < ε ^ 2 := lt_of_lt_of_le h_inv_q_lt_δ (min_le_left _ _)
  have h_inv_q_lt_r0 : 1 / (q : ℝ) < 1 - r0 ^ 2 := lt_of_lt_of_le h_inv_q_lt_δ (min_le_right _ _)
  have h_depol :
      ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - depol‖ < ε := by
    rw [norm_pinchOp_one_mul_U_sub_depol q]
    have h_lhs_nonneg : 0 ≤ 1 / Real.sqrt (q : ℝ) := by positivity
    have h_sq_lt : (1 / Real.sqrt (q : ℝ)) ^ 2 < ε ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
      exact h_inv_q_lt_ε_sq
    nlinarith
  have h_comm :
      ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) -
        pinchOp (U q) * pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)‖ < ε := by
    rw [norm_pinchOp_commutator_one_U q]
    have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_lt.le
    have h_lhs_nonneg : 0 ≤ Real.sqrt ((q : ℝ) - 1) / (q : ℝ) := by positivity
    have h_sq_lt_inv_q : (Real.sqrt ((q : ℝ) - 1) / (q : ℝ)) ^ 2 < 1 / (q : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
      have h_eq : 1 / (q : ℝ) = (q : ℝ) / (q : ℝ) ^ 2 := by
        field_simp [ne_of_gt hq_pos]
      rw [h_eq]
      exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hq_pos)
    have h_sq_lt : (Real.sqrt ((q : ℝ) - 1) / (q : ℝ)) ^ 2 < ε ^ 2 :=
      lt_trans h_sq_lt_inv_q h_inv_q_lt_ε_sq
    nlinarith
  have h_dist : r < fixedEndpointRepairDist (U q) := by
    have hr0_sq_lt : r0 ^ 2 < 1 - 1 / (q : ℝ) := by linarith
    have hr0_lt_sqrt : r0 < Real.sqrt (1 - 1 / (q : ℝ)) := by
      calc
        r0 = Real.sqrt (r0 ^ 2) := (Real.sqrt_sq hr0_nonneg).symm
        _ < Real.sqrt (1 - 1 / (q : ℝ)) := Real.sqrt_lt_sqrt (sq_nonneg r0) hr0_sq_lt
    exact lt_of_le_of_lt (le_max_left r 0) (lt_of_lt_of_le hr0_lt_sqrt (fixedEndpointRepairDist_U_ge q))
  exact ⟨q, inferInstance, h_comm, h_depol, h_dist⟩

/-! ### Universal upper bound `≤ 1` and exact least upper bound `IsLUB 1` -/

theorem fixedEndpointRepairDist_le_one
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    fixedEndpointRepairDist A ≤ 1 := by
  refine le_trans (csInf_le (fixedEndpointRepairDistances_bddBelow A) ?_)
    (norm_pinchOp_sub_pinchOp_le_one A (1 : Matrix ι ι ℂ) hA (by simp))
  exact ⟨1, by simp, Commute.refl _, rfl⟩

/-- Set of fixed-endpoint commuting repair distances `fixedEndpointRepairDist A` over all
nonempty finite-dimensional unitary matrices `A` whose rank-one pinching has actual
commutator norm at most `ε` with `pinchOp 1`. -/
def fixedEndpointRepairDistSet (ε : ℝ) : Set ℝ :=
  { d : ℝ | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : DecidableEq ι)
      (A : Matrix ι ι ℂ),
      Aᴴ * A = 1 ∧
      ‖pinchOp (1 : Matrix ι ι ℂ) * pinchOp A -
        pinchOp A * pinchOp (1 : Matrix ι ι ℂ)‖ ≤ ε ∧
      d = fixedEndpointRepairDist A }

theorem isLUB_fixedEndpointRepairDistSet (ε : ℝ) (hε : 0 < ε) :
    IsLUB (fixedEndpointRepairDistSet ε) 1 := by
  refine ⟨?_, ?_⟩
  · rintro d ⟨ι, _, _, _, A, hA, _, rfl⟩
    exact fixedEndpointRepairDist_le_one A hA
  · intro r hr
    by_contra hle
    have hlt : r < 1 := lt_of_not_ge hle
    obtain ⟨q, _, hcomm, _, hdist⟩ :=
      exists_prime_commutator_depol_lt_and_fixedEndpointRepairDist_gt ε r hε hlt
    have hmem : fixedEndpointRepairDist (U q) ∈ fixedEndpointRepairDistSet ε :=
      ⟨Idx q, inferInstance, inferInstance, inferInstance, U q,
        U_conjTranspose_mul q, hcomm.le, rfl⟩
    exact not_le_of_gt hdist (hr hmem)

theorem sSup_fixedEndpointRepairDistSet (ε : ℝ) (hε : 0 < ε) :
    sSup (fixedEndpointRepairDistSet ε) = 1 :=
  (isLUB_fixedEndpointRepairDistSet ε hε).csSup_eq
    ⟨fixedEndpointRepairDist (1 : Matrix Unit Unit ℂ),
      Unit, inferInstance, inferInstance, inferInstance,
      1, by simp, by simp [hε.le], rfl⟩

end HelperLimit
