import HelperDualSparse
import HelperAllRank

open Matrix HelperRigidity HelperDualSparse HelperAllRank

local instance (q : ℕ) [Fact q.Prime] : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩

/-!
# D-007.7: All-Rank Sharp Commuting MASA Repair Separation on a Non-Hermitian Dual-Sparse Family

For every prime `q`, on the `N = 2 q^9`-dimensional Hilbert space indexed by
`DualSparseIdx q := Bool × ((Idx q × Idx q) × Idx q)`, the explicit non-Hermitian unitary
`U q = W q * H q` (built from `S q = A0 ⊗ A0 ⊗ A0`, `T q = A0 ⊗ F`, `W q = diag(S q, T q)`,
and the two-point Hadamard `H q = H₂ ⊗ I_{q^9}`) satisfies:
1. `U q`, `B q`, and `C q` are unitary;
2. `0 < ‖[E_I, E_{U q}]‖ ≤ 1 / √q` in Hilbert-Schmidt operator norm (strictly almost-commuting);
3. The explicit rank-two commuting repair pair `(B q, C q)` satisfies `(B q)ᴴ * C q = H q`,
   `pinchOp (B q) * pinchOp (C q) = pinchOp (C q) * pinchOp (B q)`, and
   `repairDist (U q) (B q) (C q) ^ 2 ≤ 1 - (1 - 1 / √q) ^ 2 / 4 → 3 / 4`;
4. For every `ε > 0` and all sufficiently large primes `q`, every commuting unitary pinching pair
   `(pinchOp D, pinchOp G)` of arbitrary block ranks satisfies `3 / 4 - ε ≤ repairDist (U q) D G ^ 2`
   (matching the `3 / 4` upper bound asymptotically);
5. For every prime `q ≥ 10^8` and every unitary `D`, every single-basis (common-basis) repair
   satisfies `3 / 4 + 1 / 10000 < repairDist (U q) D D ^ 2`.

This establishes that the unrestricted commuting two-MASA repair infimum converges sharply to
`√3 / 2` on an explicit non-Hermitian almost-commuting family whose single-basis repair infimum
remains uniformly bounded strictly above `√3 / 2`.
-/

theorem rank_two_all_rank_sharp_separation :
    ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
        ((U q)ᴴ * U q = 1 ∧ (B q)ᴴ * B q = 1 ∧ (C q)ᴴ * C q = 1) ∧
        (0 < ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
              pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ ∧
         ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
              pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ ≤ ε) ∧
        ((B q)ᴴ * C q = H q ∧
         pinchOp (B q) * pinchOp (C q) = pinchOp (C q) * pinchOp (B q)) ∧
        (repairDist (U q) (B q) (C q) ^ 2 ≤ 3 / 4 + ε) ∧
        (∀ D G : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ,
          Dᴴ * D = 1 → Gᴴ * G = 1 →
          pinchOp D * pinchOp G = pinchOp G * pinchOp D →
            3 / 4 - ε ≤ repairDist (U q) D G ^ 2) ∧
        (∀ D : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ,
          Dᴴ * D = 1 →
            3 / 4 + (1 / 10000 : ℝ) < repairDist (U q) D D ^ 2) := by
  intro ε hε
  obtain ⟨Q_low, hQ_low⟩ := dualSparse_commuting_pair_eventually_ge hε
  let Q_eps : ℕ := Nat.ceil (1 / ε ^ 2) + 1
  refine ⟨max (10 ^ 8) (max Q_low Q_eps), fun q _ hq => ?_⟩
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_108 : 10 ^ 8 ≤ q := le_trans (le_max_left _ _) hq
  have hq_low : Q_low ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hq_eps : Q_eps ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  have h_inv_sqrt_le : 1 / Real.sqrt (q : ℝ) ≤ ε := by
    have hceil : 1 / ε ^ 2 ≤ (Nat.ceil (1 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have hq_ge : 1 / ε ^ 2 ≤ (q : ℝ) := by
      have hcast : (Nat.ceil (1 / ε ^ 2) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hq_eps
      linarith
    have hsqrt : 1 / ε ≤ Real.sqrt (q : ℝ) := by
      calc 1 / ε = Real.sqrt ((1 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (1 / ε ^ 2) := by rw [div_pow, one_pow]
        _ ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hq_ge
    have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    rw [div_le_iff₀ hsqrt_pos]
    have hmul := (div_le_iff₀ hε).mp hsqrt
    linarith
  have hcomm_le : ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
      pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ ≤ ε :=
    le_trans (commutator_E_I_E_U_le q) h_inv_sqrt_le
  have hupper : repairDist (U q) (B q) (C q) ^ 2 ≤ 3 / 4 + ε := by
    have hbc := repairDist_B_C_sq_le q
    have hsq_nn : 0 ≤ (1 / Real.sqrt (q : ℝ)) ^ 2 := sq_nonneg _
    have halg : 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 ≤ 3 / 4 + 1 / Real.sqrt (q : ℝ) := by
      nlinarith [hsq_nn, div_nonneg zero_le_one (Real.sqrt_nonneg (q : ℝ))]
    linarith
  exact ⟨⟨U_unitary q, B_unitary q, C_unitary q⟩,
    ⟨commutator_E_I_E_U_pos q, hcomm_le⟩,
    ⟨B_conjTranspose_mul_C q, pinchOp_B_comm_C q⟩,
    hupper,
    hQ_low q hq_low,
    common_basis_gap_dualSparse q hq_108⟩

/-- Non-degenerate concrete small-prime witness (`q = 3`, dimension `2 * 3^9 = 39366`):
verifies unitarity, strict non-commutativity, exact commuting rank-two repair `(B q, C q)`,
and the explicit repair distance upper bound at `q = 3`. -/
example :
    ∃ q : ℕ, ∃ (_ : Fact q.Prime), q = 3 ∧
      (U q)ᴴ * U q = 1 ∧
      (B q)ᴴ * B q = 1 ∧
      (C q)ᴴ * C q = 1 ∧
      0 < ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
            pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ ∧
      ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
            pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ ≤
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
        0 < ‖pinchOp (1 : Matrix (DualSparseIdx q') (DualSparseIdx q') ℂ) * pinchOp (U q') -
              pinchOp (U q') * pinchOp (1 : Matrix (DualSparseIdx q') (DualSparseIdx q') ℂ)‖ ∧
        ‖pinchOp (1 : Matrix (DualSparseIdx q') (DualSparseIdx q') ℂ) * pinchOp (U q') -
              pinchOp (U q') * pinchOp (1 : Matrix (DualSparseIdx q') (DualSparseIdx q') ℂ)‖ ≤
          1 / Real.sqrt (q' : ℝ) ∧
        (B q')ᴴ * C q' = H q' ∧
        pinchOp (B q') * pinchOp (C q') = pinchOp (C q') * pinchOp (B q') ∧
        repairDist (U q') (B q') (C q') ^ 2 ≤
          1 - (1 - 1 / Real.sqrt (q' : ℝ)) ^ 2 / 4 := fun q hq hEq =>
    ⟨q, hq, hEq, U_unitary q, B_unitary q, C_unitary q,
      commutator_E_I_E_U_pos q, commutator_E_I_E_U_le q,
      B_conjTranspose_mul_C q, pinchOp_B_comm_C q, repairDist_B_C_sq_le q⟩
  exact @h3 3 ⟨Nat.prime_three⟩ rfl

/-- Non-vacuous existence witness for `rank_two_all_rank_sharp_separation` at `ε = 1 / 100000`:
confirms a prime `q` simultaneously realizing strict almost-commutativity, the rank-two upper bound
`≤ 3/4 + 10⁻⁵`, the universal all-rank commuting lower bound `≥ 3/4 - 10⁻⁵`, and the strict
common-basis obstruction `> 3/4 + 10⁻⁴`. -/
example :
    ∃ q : ℕ, ∃ (_ : Fact q.Prime),
      (U q)ᴴ * U q = 1 ∧
      0 < ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
            pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ ∧
      ‖pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ) * pinchOp (U q) -
            pinchOp (U q) * pinchOp (1 : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ)‖ ≤
        (1 / 100000 : ℝ) ∧
      pinchOp (B q) * pinchOp (C q) = pinchOp (C q) * pinchOp (B q) ∧
      repairDist (U q) (B q) (C q) ^ 2 ≤ 3 / 4 + (1 / 100000 : ℝ) ∧
      (∀ D G : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ,
        Dᴴ * D = 1 → Gᴴ * G = 1 →
        pinchOp D * pinchOp G = pinchOp G * pinchOp D →
          3 / 4 - (1 / 100000 : ℝ) ≤ repairDist (U q) D G ^ 2) ∧
      (∀ D : Matrix (DualSparseIdx q) (DualSparseIdx q) ℂ,
        Dᴴ * D = 1 →
          3 / 4 + (1 / 10000 : ℝ) < repairDist (U q) D D ^ 2) := by
  obtain ⟨Q, hQ⟩ := _root_.rank_two_all_rank_sharp_separation (1 / 100000) (by norm_num)
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes Q
  have : Fact q.Prime := ⟨hprime⟩
  obtain ⟨⟨hU, _, _⟩, ⟨hpos, hle⟩, ⟨_, hcomm⟩, hup, hlow, hgap⟩ := hQ q hq
  exact ⟨q, ⟨hprime⟩, hU, hpos, hle, hcomm, hup, hlow, hgap⟩

#print axioms _root_.rank_two_all_rank_sharp_separation
