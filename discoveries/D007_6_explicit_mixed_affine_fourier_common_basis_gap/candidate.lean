import HelperMixedAffine

open scoped Matrix BigOperators InnerProductSpace ComplexOrder
open HelperRigidity (pinchOp)
open HelperMixedAffine (MixedIdx mixedW card_mixedIdx)

/-- Unconditional modulus-asymmetry lower bound for the explicit `N = 2 q^3` mixed affine-Fourier
unitary family `mixedW q = 2^(-1/2) [A A; F -F]` (for any prime `q`). Across all pairs of
independent index permutations `α, β : Equiv.Perm (MixedIdx q)`, every flat-block row contributes
exactly `1 - 1 / √q > 1 / 5`, yielding a total squared modulus-asymmetry defect strictly exceeding
`N / 10`. -/
theorem mixed_affine_modulus_asymmetry (q : ℕ) [Fact q.Prime]
    (α β : Equiv.Perm (MixedIdx q)) :
    (Fintype.card (MixedIdx q) : ℝ) / 10 <
      ∑ i : MixedIdx q, ∑ j : MixedIdx q,
        (‖mixedW q (α i) (β j)‖ - ‖mixedW q (α j) (β i)‖) ^ 2 :=
  HelperMixedAffine.mixed_affine_modulus_asymmetry q α β

/-- Main theorem (Unconditional common-basis strict separation above `3 / 4`):
For every prime `q ≥ 10 ^ 8`, the explicit `2 q ^ 3 × 2 q ^ 3` unitary matrix
`mixedW q = 2^(-1/2) [A A; F -F]` satisfies:
1. Unitarity: `(mixedW q)ᴴ * mixedW q = 1`.
2. Almost-commuting MASA pinchings in HS operator norm:
   `‖pinchOp 1 * pinchOp (mixedW q) - pinchOp (mixedW q) * pinchOp 1‖ ≤ 1 / √q`.
3. Strict common-basis repair gap above `3 / 4` (breaking the `√3 / 2` barrier):
   for every unitary basis `B` of dimension `2 q ^ 3`,
   `3 / 4 + 1 / 10000 < max ‖pinchOp 1 - pinchOp B‖ ‖pinchOp (mixedW q) - pinchOp B‖ ^ 2`. -/
theorem mixed_affine_common_basis_gap (q : ℕ) [Fact q.Prime] (hq : 10 ^ 8 ≤ q) :
    (mixedW q)ᴴ * mixedW q = 1 ∧
    ‖pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * pinchOp (mixedW q) -
      pinchOp (mixedW q) * pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)‖ ≤
      1 / Real.sqrt (q : ℝ) ∧
    ∀ B : Matrix (MixedIdx q) (MixedIdx q) ℂ, Bᴴ * B = 1 →
      3 / 4 + 1 / 10000 <
        max ‖pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) - pinchOp B‖
          ‖pinchOp (mixedW q) - pinchOp B‖ ^ 2 :=
  HelperMixedAffine.mixed_affine_common_basis_gap q hq

-- Non-degenerate concrete finite-dimensional witness at `q = 2` (`N = 16`):
-- `mixedW 2` is a `16 × 16` unitary whose modulus-asymmetry defect strictly exceeds `16 / 10`
-- across every pair of independent permutations `(α, β)`.
example (α β : Equiv.Perm (MixedIdx 2)) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Fintype.card (MixedIdx 2) = 16 ∧
    (mixedW 2)ᴴ * mixedW 2 = 1 ∧
    (16 : ℝ) / 10 <
      ∑ i : MixedIdx 2, ∑ j : MixedIdx 2,
        (‖mixedW 2 (α i) (β j)‖ - ‖mixedW 2 (α j) (β i)‖) ^ 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by rw [card_mixedIdx 2]; norm_num, HelperMixedAffine.mixedW_unitary 2, ?_⟩
  have h := mixed_affine_modulus_asymmetry 2 α β
  rw [card_mixedIdx 2] at h
  norm_num at h ⊢
  exact h

-- Non-degenerate witness of the commutator upper bound `≤ 1 / 10000` and strict common-basis
-- gap `> 3 / 4 + 1 / 10000` for every prime `q ≥ 10 ^ 8` (including for the canonical basis `B = 1`).
example (q : ℕ) [Fact q.Prime] (hq : 10 ^ 8 ≤ q) :
    ‖pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) * pinchOp (mixedW q) -
      pinchOp (mixedW q) * pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)‖ ≤
      (1 : ℝ) / 10000 ∧
    3 / 4 + 1 / 10000 <
      max ‖pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ) -
            pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)‖
        ‖pinchOp (mixedW q) - pinchOp (1 : Matrix (MixedIdx q) (MixedIdx q) ℂ)‖ ^ 2 := by
  obtain ⟨_, hcomm, hgap⟩ := mixed_affine_common_basis_gap q hq
  refine ⟨?_, hgap 1 (by simp)⟩
  have hq_real : (10 ^ 8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt_ge : (10000 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hinv : 1 / Real.sqrt (q : ℝ) ≤ 1 / 10000 :=
    one_div_le_one_div_of_le (by norm_num) hsqrt_ge
  exact hcomm.trans hinv

#print axioms mixed_affine_modulus_asymmetry
#print axioms mixed_affine_common_basis_gap
