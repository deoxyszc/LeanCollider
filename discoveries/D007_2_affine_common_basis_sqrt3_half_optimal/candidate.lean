import HelperCommonBasis
import HelperMidpoint
import HelperExact
import HelperUnitary

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperExact HelperGram HelperUnitary HelperMidpoint
open HelperCommonBasis

/-!
# Asymptotic Optimality of `√3 / 2` for Common-Basis MASA Repair on the Affine-Plane Family

This file exports the two main theorems for the prime affine-plane unitary family `(I, U q)`:
1. `affine_common_basis_eventually_ge`: For every `ε > 0` and all sufficiently large primes `q`,
   every common unitary basis `B` (`Bᴴ * B = 1`) incurs two-sided pinching error
   `max ‖E_I - E_B‖ ‖E_{U q} - E_B‖ ≥ √3 / 2 - ε`.
2. `affine_common_basis_asymptotically_optimal`: Matching the universal lower bound with the
   explicit Hermitian midpoint unitary `M_q = midpointUnitary (Wq q)` from `HelperMidpoint`,
   for every `ε > 0` there exists a single threshold `Q` such that for every prime `q ≥ Q`,
   all unitaries `B` satisfy `√3 / 2 - ε ≤ D_q(B)`, while `M_q` is unitary and achieves
   `D_q(M_q) ≤ √3 / 2 + ε`.
-/

/-- Universal asymptotic lower bound for any common unitary basis repair of `(I, U q)`. -/
theorem affine_common_basis_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      ∀ B : Matrix (Idx q) (Idx q) ℂ, Bᴴ * B = 1 →
        Real.sqrt 3 / 2 - ε ≤
          max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
              ‖pinchOp (U q) - pinchOp B‖ :=
  HelperCommonBasis.affine_common_basis_eventually_ge hε

/-- Asymptotic optimality of the constant `√3 / 2` for single-basis (common MASA) repair
on the prime affine-plane family `(I, U q)`. -/
theorem affine_common_basis_asymptotically_optimal :
    ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
        (∀ B : Matrix (Idx q) (Idx q) ℂ, Bᴴ * B = 1 →
          Real.sqrt 3 / 2 - ε ≤
            max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
                ‖pinchOp (U q) - pinchOp B‖) ∧
        (midpointUnitary (Wq q))ᴴ * midpointUnitary (Wq q) = 1 ∧
        max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp (midpointUnitary (Wq q))‖
            ‖pinchOp (U q) - pinchOp (midpointUnitary (Wq q))‖ ≤
          Real.sqrt 3 / 2 + ε := by
  intro ε hε
  obtain ⟨Q₁, hQ₁⟩ := HelperCommonBasis.affine_common_basis_eventually_ge hε
  obtain ⟨Q₂, hQ₂⟩ := HelperMidpoint.affine_midpoint_eventually_le hε
  refine ⟨max Q₁ Q₂, fun q _ hq => ?_⟩
  have hq1 : Q₁ ≤ q := le_trans (le_max_left Q₁ Q₂) hq
  have hq2 : Q₂ ≤ q := le_trans (le_max_right Q₁ Q₂) hq
  have hunit : (midpointUnitary (Wq q))ᴴ * midpointUnitary (Wq q) = 1 :=
    (HelperMidpoint.affine_two_sided_midpoint_bound q).2.2.2.1
  exact ⟨hQ₁ q hq1, hunit, hQ₂ q hq2⟩

/-! ### Non-degenerate concrete example -/

/-- Non-degenerate concrete witness combining the explicit `q = 3` midpoint repair with the
asymptotic optimality theorem at `ε = 1 / 10` (where `√3 / 2 - 1 / 10 > 0`). -/
example :
    (letI : Fact (Nat.Prime 3) := ⟨by decide⟩
     let M3 := midpointUnitary (Wq 3)
     M3ᴴ * M3 = 1 ∧
     max ‖pinchOp (1 : Matrix (Idx 3) (Idx 3) ℂ) - pinchOp M3‖
         ‖pinchOp (U 3) - pinchOp M3‖ < 1) ∧
    (0 < Real.sqrt 3 / 2 - (1 / 10 : ℝ)) ∧
    (∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      (∀ B : Matrix (Idx q) (Idx q) ℂ, Bᴴ * B = 1 →
        Real.sqrt 3 / 2 - (1 / 10 : ℝ) ≤
          max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
              ‖pinchOp (U q) - pinchOp B‖) ∧
      (midpointUnitary (Wq q))ᴴ * midpointUnitary (Wq q) = 1 ∧
      max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp (midpointUnitary (Wq q))‖
          ‖pinchOp (U q) - pinchOp (midpointUnitary (Wq q))‖ ≤
        Real.sqrt 3 / 2 + (1 / 10 : ℝ)) := by
  refine ⟨?_, ?_, _root_.affine_common_basis_asymptotically_optimal (1 / 10) (by norm_num)⟩
  · let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨_, _, _, hunit, _, _, _, hle, hlt⟩ := HelperMidpoint.affine_two_sided_midpoint_bound 3
    exact ⟨hunit, lt_of_le_of_lt hle hlt⟩
  · have hsq : (1 / 5 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]

#print axioms _root_.affine_common_basis_eventually_ge
#print axioms _root_.affine_common_basis_asymptotically_optimal
