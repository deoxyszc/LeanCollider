import HelperMultiscaleTensor
import HelperFourierRepair
import HelperHierarchyLower

open scoped BigOperators Matrix
open Matrix HelperMultiscaleTensor

/-!
# D-007.12: Exact Rank-m Fourier Upper Bound and All-Rank Commuting MASA Repair Hierarchy

For every integer `m ≥ 2` and every prime `q`, `U m q` is an explicit unitary matrix on
`MultiscaleIdx m q` with `m` color-balanced multiscale scales, centered `q^(-1/2)`-mixing,
and directed multiscale separation `δ = 1 / q`.

This file establishes the exact rank-`m` phase transition for commuting MASA bilateral
repairs of `U m q`:

1. `fourier_multiscale_repair_upper`: the explicit rank-`m` Fourier-coupled commuting MASA
   pair `(B m q, C m q)` achieves `maxRowSupport ((B m q)ᴴ * C m q) = m` and
   `repairDist (U m q) (B m q) (C m q) ^ 2 ≤ 1 - (1 - 1 / √q) ^ 2 / 4 ≤ 3 / 4 + 1 / (2 √q)`.
2. `multiscale_masa_repair_rank_hierarchy`: combines the exact rank-`m` upper bound with
   a universal all-rank lower bound `repairDist (U m q) D G ^ 2 ≥ 3 / 4 - C₀ q^(-1/8)`
   and the strict sub-rank-`m` lower bound (`r / m + 2 r / q + A t < 1 → repairDist² > 3/4 + t`).
3. `fixed_rank_repair_gap`: for every fixed `m ≥ 2`, rank `≤ m - 1` commuting repairs suffer
   a uniform strict penalty `> 3/4 + t₀` for all sufficiently large primes `q`, whereas
   rank `m` achieves `3/4 + O(q^(-1/2))`.
4. `growing_rank_repair_gap`: for every fixed fraction `0 < α < 1`, along `m = ⌊√q⌋ → ∞`,
   every commuting repair of rank `≤ α m` suffers a uniform strict penalty `> 3/4 + t₀` for
   all sufficiently large primes `q`.
-/

/-- Exact rank-`m` Fourier-coupled commuting MASA repair upper bound on `U m q`:
`(B m q, C m q)` are unitary with commuting MASA pinchings, exact row support
`maxRowSupport ((B m q)ᴴ * C m q) = m`, and squared bilateral repair distance
`≤ 1 - (1 - 1 / √q) ^ 2 / 4` (which is `≤ 3 / 4 + 1 / (2 √q)`). -/
theorem fourier_multiscale_repair_upper (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    (B m q)ᴴ * B m q = 1 ∧
    (C m q)ᴴ * C m q = 1 ∧
    pinchOp (B m q) * pinchOp (C m q) = pinchOp (C m q) * pinchOp (B m q) ∧
    maxRowSupport ((B m q)ᴴ * C m q) = m ∧
    repairDist (U m q) (B m q) (C m q) ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 := by
  refine ⟨B_unitary m q, C_unitary m q hm, pinchOp_B_comm_C m q hm, ?_,
    MultiscaleMASARepair.fourier_multiscale_repair_upper m q hm⟩
  rw [B_conjTranspose_mul_C m q]
  exact maxRowSupport_H m q hm

/-- Main theorem (Exact Rank-`m` Phase Transition and All-Rank Hierarchy for Commuting MASA
Repairs): there exist absolute constants `C₀ > 0` and `A > 0` such that for every `m ≥ 2`
and every prime `q`, the explicit unitary `U m q` satisfies:
1. Exact rank-`m` upper bound: `(B m q, C m q)` is a commuting MASA repair of row support `m`
   with `repairDist (U m q) (B m q) (C m q) ^ 2 ≤ 1 - (1 - 1 / √q) ^ 2 / 4`;
2. Universal all-rank lower bound: every commuting MASA repair `(D, G)` of `U m q` (of
   arbitrary block rank) satisfies `3 / 4 - C₀ * q^(-1/8) ≤ repairDist (U m q) D G ^ 2`;
3. Strict sub-rank-`m` lower bound: whenever `0 < t ≤ 1 / 1000` and `q^(-1/2) ≤ t^5`, any
   commuting MASA repair `(D, G)` with `r = maxRowSupport (Dᴴ * G)` satisfying
   `r / m + 2 * r / q + A * t < 1` obeys `3 / 4 + t < repairDist (U m q) D G ^ 2`. -/
theorem multiscale_masa_repair_rank_hierarchy :
    ∃ C₀ A : ℝ, 0 < C₀ ∧ 0 < A ∧
      ∀ (m q : ℕ) [Fact q.Prime], 2 ≤ m →
        ((B m q)ᴴ * B m q = 1 ∧
         (C m q)ᴴ * C m q = 1 ∧
         pinchOp (B m q) * pinchOp (C m q) = pinchOp (C m q) * pinchOp (B m q) ∧
         maxRowSupport ((B m q)ᴴ * C m q) = m ∧
         repairDist (U m q) (B m q) (C m q) ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4) ∧
        (∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
          Dᴴ * D = 1 → Gᴴ * G = 1 →
          pinchOp D * pinchOp G = pinchOp G * pinchOp D →
          3 / 4 - C₀ * (q : ℝ) ^ (-(1 : ℝ) / 8) ≤ repairDist (U m q) D G ^ 2) ∧
        (∀ {t : ℝ}, 0 < t → t ≤ 1 / 1000 → (q : ℝ) ^ (-(1 : ℝ) / 2) ≤ t ^ 5 →
          ∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
            Dᴴ * D = 1 → Gᴴ * G = 1 →
            pinchOp D * pinchOp G = pinchOp G * pinchOp D →
            (maxRowSupport (Dᴴ * G) : ℝ) / (m : ℝ) +
              2 * (maxRowSupport (Dᴴ * G) : ℝ) / (q : ℝ) + A * t < 1 →
            3 / 4 + t < repairDist (U m q) D G ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hall⟩ := MultiscaleMASARepair.all_rank_repair_lower_bound
  obtain ⟨A, hA_pos, hsub⟩ := MultiscaleMASARepair.multiscale_rank_lower_bound
  refine ⟨C₀, A, hC₀_pos, hA_pos, ?_⟩
  intro m q _ hm
  exact ⟨fourier_multiscale_repair_upper m q (by omega), hall m q hm, hsub m q hm⟩

/-- Fixed-rank repair gap: for every fixed `m ≥ 2`, there exist `t₀ > 0` and `Q : ℕ` such that
for every prime `q ≥ Q`, every commuting MASA repair `(D, G)` of `U m q` with row support
`maxRowSupport (Dᴴ * G) ≤ m - 1` suffers a uniform strict penalty
`repairDist (U m q) D G ^ 2 > 3 / 4 + t₀`. -/
theorem fixed_rank_repair_gap :
    ∀ m : ℕ, 2 ≤ m →
      ∃ t₀ : ℝ, 0 < t₀ ∧
        ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
          ∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
            Dᴴ * D = 1 → Gᴴ * G = 1 →
            pinchOp D * pinchOp G = pinchOp G * pinchOp D →
            maxRowSupport (Dᴴ * G) ≤ m - 1 →
            3 / 4 + t₀ < repairDist (U m q) D G ^ 2 :=
  MultiscaleMASARepair.fixed_rank_repair_gap

/-- Growing-rank repair gap: for every fixed fraction `0 < α < 1`, there exist `t₀ > 0` and
`Q : ℕ` such that for every prime `q ≥ Q`, with `m = ⌊√q⌋` (`≥ 2`), every commuting MASA
repair `(D, G)` of `U m q` with row support `maxRowSupport (Dᴴ * G) ≤ α * m` suffers a
uniform strict penalty `repairDist (U m q) D G ^ 2 > 3 / 4 + t₀`. -/
theorem growing_rank_repair_gap :
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ t₀ : ℝ, 0 < t₀ ∧
        ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
          let m : ℕ := Nat.sqrt q
          2 ≤ m ∧
            ∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
              Dᴴ * D = 1 → Gᴴ * G = 1 →
              pinchOp D * pinchOp G = pinchOp G * pinchOp D →
              (maxRowSupport (Dᴴ * G) : ℝ) ≤ α * (m : ℝ) →
              3 / 4 + t₀ < repairDist (U m q) D G ^ 2 :=
  MultiscaleMASARepair.growing_rank_repair_gap

/-! ### Non-Degenerate Concrete Witnesses -/

/-- Witness 1 (Concrete rank-`2` Fourier repair at `m = 2, q = 2`):
instantiates `fourier_multiscale_repair_upper` on the explicit prime `q = 2` and scale count
`m = 2`, verifying unitarity, commuting MASA pinchings, exact row support `2`, and the
explicit upper bound `repairDist (U 2 2) (B 2 2) (C 2 2) ^ 2 ≤ 1 - (1 - 1 / √2) ^ 2 / 4`. -/
example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (U 2 2)ᴴ * U 2 2 = 1 ∧
    (B 2 2)ᴴ * B 2 2 = 1 ∧
    (C 2 2)ᴴ * C 2 2 = 1 ∧
    pinchOp (B 2 2) * pinchOp (C 2 2) = pinchOp (C 2 2) * pinchOp (B 2 2) ∧
    maxRowSupport ((B 2 2)ᴴ * C 2 2) = 2 ∧
    repairDist (U 2 2) (B 2 2) (C 2 2) ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (2 : ℝ)) ^ 2 / 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hup := fourier_multiscale_repair_upper 2 2 (by decide)
  exact ⟨U_unitary 2 2 (by decide), hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hup.2.2.2.2⟩

/-- Witness 2 (Concrete rank-`3` vs. rank-`≤ 2` separation from `fixed_rank_repair_gap`):
at `m = 3`, every commuting MASA repair of `U 3 q` with row support `≤ 2` exceeds `3/4 + t₀`
uniformly for all primes `q ≥ Q`. -/
example :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
        ∀ D G : Matrix (MultiscaleIdx 3 q) (MultiscaleIdx 3 q) ℂ,
          Dᴴ * D = 1 → Gᴴ * G = 1 →
          pinchOp D * pinchOp G = pinchOp G * pinchOp D →
          maxRowSupport (Dᴴ * G) ≤ 2 →
          3 / 4 + t₀ < repairDist (U 3 q) D G ^ 2 :=
  fixed_rank_repair_gap 3 (by decide)

/-- Witness 3 (Concrete growing-rank separation at `α = 1 / 2` from `growing_rank_repair_gap`):
along `m = Nat.sqrt q → ∞`, every commuting MASA repair of `U m q` with row support
`≤ (1 / 2) * m` exceeds `3/4 + t₀` uniformly for all primes `q ≥ Q`. -/
example :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
        let m : ℕ := Nat.sqrt q
        2 ≤ m ∧
          ∀ D G : Matrix (MultiscaleIdx m q) (MultiscaleIdx m q) ℂ,
            Dᴴ * D = 1 → Gᴴ * G = 1 →
            pinchOp D * pinchOp G = pinchOp G * pinchOp D →
            (maxRowSupport (Dᴴ * G) : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) →
            3 / 4 + t₀ < repairDist (U m q) D G ^ 2 :=
  growing_rank_repair_gap (1 / 2) (by norm_num) (by norm_num)

#print axioms fourier_multiscale_repair_upper
#print axioms multiscale_masa_repair_rank_hierarchy
#print axioms fixed_rank_repair_gap
#print axioms growing_rank_repair_gap
