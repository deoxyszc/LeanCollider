import HelperMidpoint
import HelperExact
import HelperUnitary

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperExact HelperGram HelperUnitary HelperMidpoint

/-!
# Hermitian Midpoint Repair for MASA Pinchings and the Affine-Plane Family

This file exports the three main theorems:
1. `hermitian_midpoint_repair`: For any finite nonempty index type `ι`, Hermitian complex
   unitary `W`, and `0 ≤ ρ < 1` with `‖(E_I - D)(E_W - D)‖_{HS→HS} ≤ ρ`, the midpoint
   unitary `B = (I + i W) / √2` satisfies `M_B = M_{Wᴴ B} = (I + M_W) / 2` and
   `max ‖E_I - E_B‖ ‖E_W - E_B‖ ≤ √(1 - ((1 - ρ) / 2)²) < 1`.
2. `affine_two_sided_midpoint_bound`: For every prime `q`, the column-permuted unitary
   `W_q(a, b) = U_q(a, σ(b))` with `σ(m, b, k) = (m, -b, -k)` is Hermitian unitary with
   `E_{W_q} = E_{U_q}`, yielding an explicit commuting repair `(E_{B_q}, E_{B_q})` with
   `max ‖E_I - E_{B_q}‖ ‖E_{U_q} - E_{B_q}‖ ≤ √(1 - ((1 - 1/√q)/2)²) < 1`.
3. `affine_midpoint_eventually_le`: For every `ε > 0` and all sufficiently large primes `q`,
   `max ‖E_I - E_{B_q}‖ ‖E_{U_q} - E_{B_q}‖ ≤ √3 / 2 + ε`.
-/

/-- Abstract Hermitian midpoint repair theorem for rank-one MASA pinching operators. -/
theorem hermitian_midpoint_repair
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : ‖centered (1 : Matrix ι ι ℂ) * centered W‖ ≤ ρ) :
    let B := midpointUnitary W
    Bᴴ * B = 1 ∧
    sqModMat B = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) ∧
    sqModMat (Wᴴ * B) = (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + sqModMat W) ∧
    max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp W - pinchOp B‖ ≤ midpointBound ρ ∧
    midpointBound ρ < 1 :=
  HelperMidpoint.hermitian_midpoint_repair W hWherm hWunit hρ0 hρ1 hρ

/-- Prime affine-plane family specialization: column permutation `(m, b, k) ↦ (m, -b, -k)`
Hermitianizes `U q` without changing `pinchOp`, giving an explicit strictly-sub-unit
commuting repair `(E_{B_q}, E_{B_q})` for every prime `q`. -/
theorem affine_two_sided_midpoint_bound (q : ℕ) [Fact q.Prime] :
    let B := midpointUnitary (Wq q)
    (Wq q)ᴴ = Wq q ∧
    (Wq q)ᴴ * Wq q = 1 ∧
    pinchOp (Wq q) = pinchOp (U q) ∧
    Bᴴ * B = 1 ∧
    sqModMat B = (1 / 2 : ℝ) • ((1 : Matrix (Idx q) (Idx q) ℝ) + sqModMat (Wq q)) ∧
    sqModMat ((Wq q)ᴴ * B) = (1 / 2 : ℝ) • ((1 : Matrix (Idx q) (Idx q) ℝ) + sqModMat (Wq q)) ∧
    Commute (pinchOp B) (pinchOp B) ∧
    max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖ ‖pinchOp (U q) - pinchOp B‖ ≤
      midpointBound (1 / Real.sqrt (q : ℝ)) ∧
    midpointBound (1 / Real.sqrt (q : ℝ)) < 1 :=
  HelperMidpoint.affine_two_sided_midpoint_bound q

/-- Asymptotic bound for the prime affine-plane family: for every `ε > 0`, eventually
`max ‖E_I - E_{B_q}‖ ‖E_{U_q} - E_{B_q}‖ ≤ √3 / 2 + ε`. -/
theorem affine_midpoint_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp (midpointUnitary (Wq q))‖
          ‖pinchOp (U q) - pinchOp (midpointUnitary (Wq q))‖ ≤
        Real.sqrt 3 / 2 + ε :=
  HelperMidpoint.affine_midpoint_eventually_le hε

/-! ### Non-degenerate concrete witness for `q = 3` -/

/-- Non-degenerate `q = 3` witness verifying both nontrivial signs in `(m, -b, -k)` over `ZMod 3`,
both squared-modulus overlap identities, exact commutation, and the strict `< 1` two-sided bound. -/
example :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let B := midpointUnitary (Wq 3)
    flipEquiv 3 ((1 : ZMod 3), (1 : ZMod 3), (1 : ZMod 3)) =
      ((1 : ZMod 3), (2 : ZMod 3), (2 : ZMod 3)) ∧
    ((2 : ZMod 3) ≠ (1 : ZMod 3)) ∧
    (Wq 3)ᴴ = Wq 3 ∧
    (Wq 3)ᴴ * Wq 3 = 1 ∧
    pinchOp (Wq 3) = pinchOp (U 3) ∧
    Bᴴ * B = 1 ∧
    sqModMat B = (1 / 2 : ℝ) • ((1 : Matrix (Idx 3) (Idx 3) ℝ) + sqModMat (Wq 3)) ∧
    sqModMat ((Wq 3)ᴴ * B) = (1 / 2 : ℝ) • ((1 : Matrix (Idx 3) (Idx 3) ℝ) + sqModMat (Wq 3)) ∧
    Commute (pinchOp B) (pinchOp B) ∧
    max ‖pinchOp (1 : Matrix (Idx 3) (Idx 3) ℂ) - pinchOp B‖ ‖pinchOp (U 3) - pinchOp B‖ ≤
      midpointBound (1 / Real.sqrt 3) ∧
    midpointBound (1 / Real.sqrt 3) < 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hflip : flipEquiv 3 ((1 : ZMod 3), (1 : ZMod 3), (1 : ZMod 3)) =
      ((1 : ZMod 3), (2 : ZMod 3), (2 : ZMod 3)) := by
    decide
  have hne : (2 : ZMod 3) ≠ (1 : ZMod 3) := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := _root_.affine_two_sided_midpoint_bound 3
  exact ⟨hflip, hne, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

#print axioms _root_.hermitian_midpoint_repair
#print axioms _root_.affine_two_sided_midpoint_bound
#print axioms _root_.affine_midpoint_eventually_le
