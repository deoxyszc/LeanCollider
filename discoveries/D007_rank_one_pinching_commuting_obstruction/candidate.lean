import HelperExact
import HelperDistance
import HelperLimit

namespace RankOnePinchingObstruction

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperGram HelperUnitary HelperExact HelperDistance
  HelperLimit

/-! ### Unitarity and exact Hilbert-Schmidt operator norms for the prime family `(1, U q)` -/

theorem U_unitary (q : ℕ) [Fact q.Prime] :
    (U q)ᴴ * U q = 1 :=
  U_conjTranspose_mul q

theorem exact_centered_product_norm (q : ℕ) [Fact q.Prime] :
    ‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q)‖ = 1 / Real.sqrt (q : ℝ) :=
  norm_centered_one_mul_U q

theorem exact_composite_to_depol_norm (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - depol‖ = 1 / Real.sqrt (q : ℝ) :=
  norm_pinchOp_one_mul_U_sub_depol q

theorem exact_commutator_norm (q : ℕ) [Fact q.Prime] :
    ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) -
      pinchOp (U q) * pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)‖ =
        Real.sqrt ((q : ℝ) - 1) / (q : ℝ) :=
  norm_pinchOp_commutator_one_U q

/-! ### Two-sided commuting rank-one pinching obstruction (no extra assumptions) -/

theorem two_sided_commuting_distance_lower_bound
    (q : ℕ) [Fact q.Prime]
    (B C : Matrix (Idx q) (Idx q) ℂ)
    (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1)
    (hcomm : Commute (pinchOp B) (pinchOp C)) :
    Real.sqrt ((1 - 1 / Real.sqrt (q : ℝ)) / 2) ≤
      max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
        ‖pinchOp (U q) - pinchOp C‖ := by
  set d : ℝ :=
    max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
      ‖pinchOp (U q) - pinchOp C‖
  have hd_nonneg : 0 ≤ d := le_trans (norm_nonneg _) (le_max_left _ _)
  have hquad : 1 - 1 / Real.sqrt (q : ℝ) ≤ 2 * d ^ 2 :=
    commute_pinchOp_distance_bound q B C hB hC hcomm
      (le_max_left _ _) (le_max_right _ _)
      (le_of_eq (norm_centered_one_mul_U q))
  have hsq : (1 - 1 / Real.sqrt (q : ℝ)) / 2 ≤ d ^ 2 := by linarith
  calc
    Real.sqrt ((1 - 1 / Real.sqrt (q : ℝ)) / 2)
        ≤ Real.sqrt (d ^ 2) := Real.sqrt_le_sqrt hsq
    _ = d := Real.sqrt_sq hd_nonneg

/-! ### Fixed-endpoint commuting repair obstruction (`√(1 - 1 / q)` and limit lower bound `1`) -/

theorem fixed_endpoint_commuting_distance_lower_bound
    (q : ℕ) [Fact q.Prime]
    (C : Matrix (Idx q) (Idx q) ℂ)
    (hC : Cᴴ * C = 1)
    (hcomm : Commute (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)) (pinchOp C)) :
    Real.sqrt (1 - 1 / (q : ℝ)) ≤ ‖pinchOp (U q) - pinchOp C‖ :=
  HelperLimit.fixed_endpoint_commuting_distance_lower_bound q C hC hcomm

theorem fixed_endpoint_repair_dist_lower_bound (q : ℕ) [Fact q.Prime] :
    Real.sqrt (1 - 1 / (q : ℝ)) ≤ fixedEndpointRepairDist (U q) :=
  HelperLimit.fixedEndpointRepairDist_U_ge q

theorem fixed_endpoint_repair_dist_arbitrarily_close_to_one
    (ε r : ℝ) (hε : 0 < ε) (hr : r < 1) :
    ∃ (q : ℕ) (_ : Fact q.Prime),
      ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) -
        pinchOp (U q) * pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)‖ < ε ∧
      ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - depol‖ < ε ∧
      r < fixedEndpointRepairDist (U q) :=
  HelperLimit.exists_prime_commutator_depol_lt_and_fixedEndpointRepairDist_gt ε r hε hr

theorem fixed_endpoint_repair_dist_le_one
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    fixedEndpointRepairDist A ≤ 1 :=
  HelperLimit.fixedEndpointRepairDist_le_one A hA

theorem fixed_endpoint_repair_dist_isLUB_one (ε : ℝ) (hε : 0 < ε) :
    IsLUB (fixedEndpointRepairDistSet ε) 1 :=
  HelperLimit.isLUB_fixedEndpointRepairDistSet ε hε

theorem sSup_fixed_endpoint_repair_dist_eq_one (ε : ℝ) (hε : 0 < ε) :
    sSup (fixedEndpointRepairDistSet ε) = 1 :=
  HelperLimit.sSup_fixedEndpointRepairDistSet ε hε

/-! ### Bundled main theorem for all primes `q` -/

theorem rank_one_pinching_two_sided_obstruction (q : ℕ) [Fact q.Prime] :
    ((U q)ᴴ * U q = 1) ∧
    (‖centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q)‖ = 1 / Real.sqrt (q : ℝ)) ∧
    (‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) - depol‖ =
      1 / Real.sqrt (q : ℝ)) ∧
    (‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) -
      pinchOp (U q) * pinchOp (1 : Matrix (Idx q) (Idx q) ℂ)‖ =
        Real.sqrt ((q : ℝ) - 1) / (q : ℝ)) ∧
    (∀ (B C : Matrix (Idx q) (Idx q) ℂ),
      Bᴴ * B = 1 → Cᴴ * C = 1 → Commute (pinchOp B) (pinchOp C) →
      Real.sqrt ((1 - 1 / Real.sqrt (q : ℝ)) / 2) ≤
        max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
          ‖pinchOp (U q) - pinchOp C‖) :=
  ⟨U_unitary q,
   exact_centered_product_norm q,
   exact_composite_to_depol_norm q,
   exact_commutator_norm q,
   fun B C hB hC hcomm => two_sided_commuting_distance_lower_bound q B C hB hC hcomm⟩

end RankOnePinchingObstruction

/-! ### Top-level non-degenerate witness at `q = 2` (dimension `n = 8`) -/

section WitnessQ2

open scoped Matrix
open HelperAtom HelperCommon HelperCentered HelperGram HelperUnitary HelperLimit
  RankOnePinchingObstruction

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

example :
    ((U 2)ᴴ * U 2 = 1) ∧
    (‖centered (1 : Matrix (Idx 2) (Idx 2) ℂ) * centered (U 2)‖ = 1 / Real.sqrt 2) ∧
    (‖pinchOp (1 : Matrix (Idx 2) (Idx 2) ℂ) * pinchOp (U 2) - depol‖ = 1 / Real.sqrt 2) ∧
    (‖pinchOp (1 : Matrix (Idx 2) (Idx 2) ℂ) * pinchOp (U 2) -
      pinchOp (U 2) * pinchOp (1 : Matrix (Idx 2) (Idx 2) ℂ)‖ = 1 / 2) ∧
    (0 < Real.sqrt ((1 - 1 / Real.sqrt 2) / 2)) ∧
    (1 / Real.sqrt 2 ≤ fixedEndpointRepairDist (U 2)) ∧
    (fixedEndpointRepairDist (U 2) ≤ 1) ∧
    (IsLUB (fixedEndpointRepairDistSet (1 / 2)) 1) ∧
    (∀ (B C : Matrix (Idx 2) (Idx 2) ℂ),
      Bᴴ * B = 1 → Cᴴ * C = 1 → Commute (pinchOp B) (pinchOp C) →
      Real.sqrt ((1 - 1 / Real.sqrt 2) / 2) ≤
        max ‖pinchOp (1 : Matrix (Idx 2) (Idx 2) ℂ) - pinchOp B‖
          ‖pinchOp (U 2) - pinchOp C‖) := by
  obtain ⟨hU, hcent, hcomp, hcomm, hbound⟩ := rank_one_pinching_two_sided_obstruction 2
  have hcomm2 :
      ‖pinchOp (1 : Matrix (Idx 2) (Idx 2) ℂ) * pinchOp (U 2) -
        pinchOp (U 2) * pinchOp (1 : Matrix (Idx 2) (Idx 2) ℂ)‖ = 1 / 2 := by
    rw [hcomm]
    norm_num
  have hpos : 0 < Real.sqrt ((1 - 1 / Real.sqrt 2) / 2) := by
    have hsqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    have hinv_lt_one : 1 / Real.sqrt 2 < 1 :=
      (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt2_gt_one
    exact Real.sqrt_pos.mpr (by linarith)
  have hfixed2 : 1 / Real.sqrt 2 ≤ fixedEndpointRepairDist (U 2) := by
    have h := fixed_endpoint_repair_dist_lower_bound 2
    simpa [one_div] using (by norm_num at h; exact h : (Real.sqrt 2)⁻¹ ≤ fixedEndpointRepairDist (U 2))
  have hfixed2_le : fixedEndpointRepairDist (U 2) ≤ 1 :=
    fixed_endpoint_repair_dist_le_one (U 2) hU
  have hlub : IsLUB (fixedEndpointRepairDistSet (1 / 2)) 1 :=
    fixed_endpoint_repair_dist_isLUB_one (1 / 2) (by norm_num)
  exact ⟨hU, by simpa using hcent, by simpa using hcomp, hcomm2, hpos, hfixed2, hfixed2_le, hlub,
    by simpa using hbound⟩

end WitnessQ2
