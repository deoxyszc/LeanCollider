import HelperCommutingPair
import HelperMidpoint
import HelperExact
import HelperUnitary

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperExact HelperGram HelperUnitary HelperMidpoint
open HelperCommutingPair

/-!
# Asymptotic Optimality of `√3 / 2` for Arbitrary Commuting Unitary Pinching Pairs on the Affine-Plane Family

This file exports the two main theorems for the prime affine-plane unitary family `(I, U q)`:
1. `affine_commuting_pair_eventually_ge`: For every `ε > 0` and all sufficiently large primes `q`,
   every pair of unitaries `B, C` (`Bᴴ * B = 1`, `Cᴴ * C = 1`) whose diagonal pinching operators
   commute (`pinchOp B * pinchOp C = pinchOp C * pinchOp B`) incurs two-sided pinching error
   `max ‖E_I - E_B‖ ‖E_{U q} - E_C‖ ≥ √3 / 2 - ε`, with no common-basis, block-rank, flatness, or
   support assumptions.
2. `affine_commuting_pair_asymptotically_optimal`: Matching the universal commuting-pair lower bound
   with the explicit Hermitian midpoint unitary `M_q = midpointUnitary (Wq q)` from `HelperMidpoint`
   (taken as the commuting pair `(M_q, M_q)`), for every `ε > 0` there exists a single threshold `Q`
   such that for every prime `q ≥ Q`, all commuting unitary pinching pairs `(B, C)` satisfy
   `√3 / 2 - ε ≤ max ‖E_I - E_B‖ ‖E_{U q} - E_C‖`, while `M_q` is unitary and achieves
   `max ‖E_I - E_{M_q}‖ ‖E_{U q} - E_{M_q}‖ ≤ √3 / 2 + ε`.
-/

/-- Universal asymptotic lower bound for any commuting pair of unitary pinching operators
approximating `(I, U q)` on the prime affine-plane family. -/
theorem affine_commuting_pair_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      ∀ B C : Matrix (Idx q) (Idx q) ℂ, Bᴴ * B = 1 → Cᴴ * C = 1 →
        pinchOp B * pinchOp C = pinchOp C * pinchOp B →
        Real.sqrt 3 / 2 - ε ≤
          max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
              ‖pinchOp (U q) - pinchOp C‖ :=
  HelperCommutingPair.affine_commuting_pair_eventually_ge hε

/-- Asymptotic optimality of the constant `√3 / 2` for arbitrary commuting unitary pinching pairs
on the prime affine-plane family `(I, U q)`: distinct commuting bases yield no asymptotic gain over
the common midpoint basis `M_q = midpointUnitary (Wq q)`. -/
theorem affine_commuting_pair_asymptotically_optimal :
    ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
        (∀ B C : Matrix (Idx q) (Idx q) ℂ, Bᴴ * B = 1 → Cᴴ * C = 1 →
          pinchOp B * pinchOp C = pinchOp C * pinchOp B →
          Real.sqrt 3 / 2 - ε ≤
            max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
                ‖pinchOp (U q) - pinchOp C‖) ∧
        (midpointUnitary (Wq q))ᴴ * midpointUnitary (Wq q) = 1 ∧
        max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp (midpointUnitary (Wq q))‖
            ‖pinchOp (U q) - pinchOp (midpointUnitary (Wq q))‖ ≤
          Real.sqrt 3 / 2 + ε := by
  intro ε hε
  obtain ⟨Q₁, hQ₁⟩ := HelperCommutingPair.affine_commuting_pair_eventually_ge hε
  obtain ⟨Q₂, hQ₂⟩ := HelperMidpoint.affine_midpoint_eventually_le hε
  refine ⟨max Q₁ Q₂, fun q _ hq => ?_⟩
  have hq1 : Q₁ ≤ q := le_trans (le_max_left Q₁ Q₂) hq
  have hq2 : Q₂ ≤ q := le_trans (le_max_right Q₁ Q₂) hq
  have hunit : (midpointUnitary (Wq q))ᴴ * midpointUnitary (Wq q) = 1 :=
    (HelperMidpoint.affine_two_sided_midpoint_bound q).2.2.2.1
  exact ⟨hQ₁ q hq1, hunit, hQ₂ q hq2⟩

/-! ### Non-degenerate concrete example -/

/-- Non-degenerate concrete witness combining the explicit `q = 3` midpoint repair with the
asymptotic commuting-pair optimality theorem at `ε = 1 / 10` (where `√3 / 2 - 1 / 10 > 0`). -/
example :
    (letI : Fact (Nat.Prime 3) := ⟨by decide⟩
     let M3 := midpointUnitary (Wq 3)
     M3ᴴ * M3 = 1 ∧
     max ‖pinchOp (1 : Matrix (Idx 3) (Idx 3) ℂ) - pinchOp M3‖
         ‖pinchOp (U 3) - pinchOp M3‖ < 1) ∧
    (0 < Real.sqrt 3 / 2 - (1 / 10 : ℝ)) ∧
    (∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      (∀ B C : Matrix (Idx q) (Idx q) ℂ, Bᴴ * B = 1 → Cᴴ * C = 1 →
        pinchOp B * pinchOp C = pinchOp C * pinchOp B →
        Real.sqrt 3 / 2 - (1 / 10 : ℝ) ≤
          max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
              ‖pinchOp (U q) - pinchOp C‖) ∧
      (midpointUnitary (Wq q))ᴴ * midpointUnitary (Wq q) = 1 ∧
      max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp (midpointUnitary (Wq q))‖
          ‖pinchOp (U q) - pinchOp (midpointUnitary (Wq q))‖ ≤
        Real.sqrt 3 / 2 + (1 / 10 : ℝ)) := by
  refine ⟨?_, ?_, _root_.affine_commuting_pair_asymptotically_optimal (1 / 10) (by norm_num)⟩
  · let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨_, _, _, hunit, _, _, _, hle, hlt⟩ := HelperMidpoint.affine_two_sided_midpoint_bound 3
    exact ⟨hunit, lt_of_le_of_lt hle hlt⟩
  · have hsq : (1 / 5 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]

#print axioms _root_.affine_commuting_pair_eventually_ge
#print axioms _root_.affine_commuting_pair_asymptotically_optimal
