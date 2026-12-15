import HelperRankTwo

open Matrix HelperRigidity HelperRankTwo

/-!
# D-007.6: Rank-Two Strict Separation Between Single-Basis and Two-Basis Commuting MASA Repairs

For every prime `q ≥ 10^8`, on the `2 q^6`-dimensional Hilbert space indexed by
`RankTwoIdx q := Bool × ((ZMod q × ZMod q × ZMod q) × (ZMod q × ZMod q × ZMod q))`,
the explicit non-Hermitian unitary `U q = W q * H q` (with `W q` an involution built from the
`q^3`-dimensional affine-plane unitary `A q` and its conjugate-transpose, and `H q` a block-diagonal
tensor-squared affine-plane unitary) satisfies:
1. `U q`, `B q`, and `C q` are unitary;
2. `0 < ‖[E_I, E_U]‖ ≤ 1 / √q` in Hilbert-Schmidt operator norm (strictly almost-commuting);
3. For every unitary `D`, the single-basis (common-basis) repair distance satisfies
   `repairDist (U q) D D ^ 2 > 3 / 4 + 1 / 10000` (indeed strictly exceeding `3 / 4 + 10⁻⁴`);
4. The explicit rank-two commuting repair pair `(B q, C q)` satisfies `(B q)ᴴ * C q = H q`,
   `E_{B q} * E_{C q} = E_{C q} * E_{B q}`, and
   `repairDist (U q) (B q) (C q) ^ 2 ≤ 1 - (1 - 1 / √q) ^ 2 / 4 < 3 / 4 + 1 / 10000`.

This yields a strict quantitative separation in Hilbert-Schmidt operator norm between
single-basis MASA repairs and rank-two commuting MASA repair pairs on finite-dimensional
almost-commuting non-Hermitian unitaries.
-/

theorem rank_two_strict_repair_separation
    (q : ℕ) [Fact q.Prime] (hq : 10 ^ 8 ≤ q) :
    (U q)ᴴ * U q = 1 ∧
    (B q)ᴴ * B q = 1 ∧
    (C q)ᴴ * C q = 1 ∧
    0 < ‖pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ) * pinchOp (U q) -
          pinchOp (U q) * pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ)‖ ∧
    ‖pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ) * pinchOp (U q) -
          pinchOp (U q) * pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ)‖ ≤
      1 / Real.sqrt (q : ℝ) ∧
    (∀ D : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ, Dᴴ * D = 1 →
      3 / 4 + (1 / 10000 : ℝ) <
        repairDist (U q) D D ^ 2) ∧
    (B q)ᴴ * C q = H q ∧
    pinchOp (B q) * pinchOp (C q) = pinchOp (C q) * pinchOp (B q) ∧
    repairDist (U q) (B q) (C q) ^ 2 ≤
      1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 ∧
    1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 < 3 / 4 + (1 / 10000 : ℝ) :=
  HelperRankTwo.rank_two_strict_repair_separation q hq

/-- Non-degenerate concrete small-prime witness (`q = 3`, dimension `2 * 3^6 = 1458`):
verifies unitarity, strict non-commutativity, exact commuting rank-two repair `(B q, C q)`,
and the explicit repair distance upper bound at `q = 3`. -/
example :
    ∃ q : ℕ, ∃ (_ : Fact q.Prime), q = 3 ∧
      (U q)ᴴ * U q = 1 ∧
      (B q)ᴴ * B q = 1 ∧
      (C q)ᴴ * C q = 1 ∧
      0 < ‖pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ) * pinchOp (U q) -
            pinchOp (U q) * pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ)‖ ∧
      ‖pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ) * pinchOp (U q) -
            pinchOp (U q) * pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ)‖ ≤
        1 / Real.sqrt (q : ℝ) ∧
      (B q)ᴴ * C q = H q ∧
      pinchOp (B q) * pinchOp (C q) = pinchOp (C q) * pinchOp (B q) ∧
      repairDist (U q) (B q) (C q) ^ 2 ≤
        1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by
  have h3 : ∀ (q : ℕ) [Fact q.Prime], q = 3 →
      ∃ q' : ℕ, ∃ (_ : Fact q'.Prime), q' = 3 ∧
        (U q')ᴴ * U q' = 1 ∧
        (B q')ᴴ * B q' = 1 ∧
        (C q')ᴴ * C q' = 1 ∧
        0 < ‖pinchOp (1 : Matrix (RankTwoIdx q') (RankTwoIdx q') ℂ) * pinchOp (U q') -
              pinchOp (U q') * pinchOp (1 : Matrix (RankTwoIdx q') (RankTwoIdx q') ℂ)‖ ∧
        ‖pinchOp (1 : Matrix (RankTwoIdx q') (RankTwoIdx q') ℂ) * pinchOp (U q') -
              pinchOp (U q') * pinchOp (1 : Matrix (RankTwoIdx q') (RankTwoIdx q') ℂ)‖ ≤
          1 / Real.sqrt (q' : ℝ) ∧
        (B q')ᴴ * C q' = H q' ∧
        pinchOp (B q') * pinchOp (C q') = pinchOp (C q') * pinchOp (B q') ∧
        repairDist (U q') (B q') (C q') ^ 2 ≤
          1 - (1 - 1 / Real.sqrt (q' : ℝ)) ^ 2 / 4 := fun q hq hEq =>
    ⟨q, hq, hEq, U_unitary q, B_unitary q, C_unitary q,
      commutator_E_I_E_U_pos q, commutator_E_I_E_U_le q,
      B_conjTranspose_mul_C q, pinchOp_B_comm_C q, repairDist_B_C_sq_le q⟩
  exact @h3 3 ⟨Nat.prime_three⟩ rfl

/-- Non-vacuous existence witness for the full strict separation theorem `q ≥ 10^8`:
confirms infinitely many (hence at least one) prime `q ≥ 10^8` satisfy all hypotheses and
conclusions of `rank_two_strict_repair_separation`. -/
example :
    ∃ q : ℕ, ∃ (_ : Fact q.Prime), 10 ^ 8 ≤ q ∧
      (U q)ᴴ * U q = 1 ∧
      0 < ‖pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ) * pinchOp (U q) -
            pinchOp (U q) * pinchOp (1 : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ)‖ ∧
      (∀ D : Matrix (RankTwoIdx q) (RankTwoIdx q) ℂ, Dᴴ * D = 1 →
        3 / 4 + (1 / 10000 : ℝ) < repairDist (U q) D D ^ 2) ∧
      pinchOp (B q) * pinchOp (C q) = pinchOp (C q) * pinchOp (B q) ∧
      repairDist (U q) (B q) (C q) ^ 2 < 3 / 4 + (1 / 10000 : ℝ) := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (10 ^ 8)
  have : Fact q.Prime := ⟨hprime⟩
  obtain ⟨hU, _, _, hpos, _, hgap, _, hcomm, hle, hlt⟩ :=
    _root_.rank_two_strict_repair_separation q hq
  exact ⟨q, ⟨hprime⟩, hq, hU, hpos, hgap, hcomm, lt_of_le_of_lt hle hlt⟩

#print axioms _root_.rank_two_strict_repair_separation
