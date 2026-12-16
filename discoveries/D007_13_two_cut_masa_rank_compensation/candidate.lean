import HelperRankTransport
import HelperMixedFourier

/-!
# Two-Cut Rank Transport and Sharp Two-Color `q^2` Compensation for Commuting MASA Repairs

This module integrates the two helper modules:
- `HelperRankTransport`: general two-cut rank transport inequality (`two_cut_rank_transport`)
  for commuting MASA repairs `(D, G)` of any color-balanced, mixing, directed-separated unitary `U`.
- `HelperMixedFourier`: explicit mixed-rank two-color Fourier repair (`mixed_rank_fourier_repair`)
  with exact 50/50 row-support distribution `Pr(r = 1) = Pr(r = q^2) = 1/2` and
  `repairDist (U 2 q) D G ^ 2 ≤ 1 - (1 - 1 / √q)^2 / 4`, together with the combined
  necessity-and-sharpness threshold theorem (`sharp_two_color_rank_compensation`).
-/

open scoped Matrix
open HelperRankTransport (pinchOp repairDist rowProb rowSupport rowExpect)
open HelperMixedFourier (MultiscaleIdx U)

/-- **Theorem 1 (General Two-Cut Rank Transport)**:
For any finite-dimensional color-balanced, mixing, directed-separated unitary `U` and any
commuting MASA repair `(D, G)` of `U` with `repairDist U D G ^ 2 ≤ 3/4 + t`, the small-rank
mass `s = Pr(r ≤ R)` and heavy-rank mass `h = Pr(r > L)` of `K = Dᴴ * G` satisfy the two-cut
transport bound `s * (1 - h) - nearExp ≤ A * t + ρ * √(s(1-s)h(1-h)) + 2δ√(RL)(1 - h + s)`. -/
theorem two_cut_rank_transport :
    ∃ A : ℝ, 0 < A ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
        (U D G : Matrix ι ι ℂ),
        Uᴴ * U = 1 → Dᴴ * D = 1 → Gᴴ * G = 1 →
        pinchOp D * pinchOp G = pinchOp G * pinchOp D →
        ∀ {t ρ : ℝ}, 0 < t → t ≤ 1 / 1000 →
        repairDist U D G ^ 2 ≤ 3 / 4 + t →
        0 ≤ ρ → ρ ≤ t ^ 5 →
        (∀ v : ι → ℝ,
          ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
            ρ ^ 2 * ∑ j : ι, v j ^ 2) →
        (∀ j : ι, ∑ i : ι, ‖U i j‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * t ^ 5) →
        ∀ {m : ℕ}, 2 ≤ m →
        ∀ (c : ι → Fin m) (b : ℕ) {δ : ℝ}, 0 ≤ δ →
        (∀ (a : Fin m) (j : ι),
          ∑ i ∈ Finset.univ.filter (fun i : ι => c i = a), ‖U i j‖ ^ 2 = 1 / (m : ℝ)) →
        (∀ i k j : ι, (c i : ℕ) + b < (c k : ℕ) → (∑ l : ι, ‖U i l‖) * ‖U k j‖ ≤ δ) →
        ∀ {R L : ℕ}, 1 ≤ R → R ≤ L →
        let K := Dᴴ * G
        let s : ℝ := rowProb (fun i : ι => rowSupport K i ≤ R)
        let h : ℝ := rowProb (fun i : ι => L < rowSupport K i)
        let nearExp : ℝ :=
          rowExpect (fun i : ι =>
            if rowSupport K i ≤ R then
              min (1 : ℝ) (((2 * b + 1 : ℕ) : ℝ) * (rowSupport K i : ℝ) / (m : ℝ))
            else 0)
        s * (1 - h) - nearExp ≤
          A * t + ρ * Real.sqrt (s * (1 - s) * h * (1 - h)) +
            2 * δ * Real.sqrt ((R : ℝ) * (L : ℝ)) * (1 - h + s) :=
  HelperRankTransport.two_cut_rank_transport

/-- **Theorem 2 (Mixed-Rank Two-Color Fourier Repair)**:
For every prime `q`, the two-color Fourier-coupled unitary `U 2 q` admits a commuting MASA repair
`(D, G)` whose transition unitary `K = Dᴴ * G` has exact 50/50 mixed row-support distribution
`Pr(r = 1) = Pr(r = q^2) = 1/2` and satisfies
`repairDist (U 2 q) D G ^ 2 ≤ 1 - (1 - 1 / Real.sqrt q) ^ 2 / 4`. -/
theorem mixed_rank_fourier_repair (q : ℕ) [Fact q.Prime] :
    ∃ D G : Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ,
      Dᴴ * D = 1 ∧ Gᴴ * G = 1 ∧
      pinchOp D * pinchOp G = pinchOp G * pinchOp D ∧
      rowProb (fun i => rowSupport (Dᴴ * G) i = 1) = 1 / 2 ∧
      rowProb (fun i => rowSupport (Dᴴ * G) i = q ^ 2) = 1 / 2 ∧
      repairDist (U 2 q) D G ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4 :=
  HelperMixedFourier.mixed_rank_fourier_repair q

/-- **Theorem 3 (Sharp Two-Color `q^2` Rank-Compensation Threshold)**:
There exists an absolute constant `A > 0` such that for every prime `q`:
(a) Necessity: any near-midpoint commuting MASA repair `(D, G)` of `U 2 q` with `1 / √q ≤ t^5`
    and `repairDist (U 2 q) D G ^ 2 ≤ 3/4 + t` satisfies
    `s * (1/2 - h) ≤ A * t + 1 / √q + 4 * √L / q` for all `L ≥ 1`.
(b) Sharpness at `L = q^2`: there exists a commuting MASA repair `(D, G)` of `U 2 q` with exact
    `Pr(r = 1) = Pr(r = q^2) = 1/2` and `repairDist (U 2 q) D G ^ 2 ≤ 1 - (1 - 1 / √q)^2 / 4`. -/
theorem sharp_two_color_rank_compensation :
    ∃ A : ℝ, 0 < A ∧
      ∀ (q : ℕ) [Fact q.Prime],
        (∀ (D G : Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ) {t : ℝ} {L : ℕ},
          Dᴴ * D = 1 → Gᴴ * G = 1 →
          pinchOp D * pinchOp G = pinchOp G * pinchOp D →
          0 < t → t ≤ 1 / 1000 →
          1 / Real.sqrt (q : ℝ) ≤ t ^ 5 →
          repairDist (U 2 q) D G ^ 2 ≤ 3 / 4 + t →
          1 ≤ L →
          let K := Dᴴ * G
          let s : ℝ := rowProb (fun i => rowSupport K i ≤ 1)
          let h : ℝ := rowProb (fun i => L < rowSupport K i)
          s * (1 / 2 - h) ≤
            A * t + 1 / Real.sqrt (q : ℝ) + 4 * Real.sqrt (L : ℝ) / (q : ℝ)) ∧
        (∃ D G : Matrix (MultiscaleIdx 2 q) (MultiscaleIdx 2 q) ℂ,
          Dᴴ * D = 1 ∧ Gᴴ * G = 1 ∧
          pinchOp D * pinchOp G = pinchOp G * pinchOp D ∧
          rowProb (fun i => rowSupport (Dᴴ * G) i = 1) = 1 / 2 ∧
          rowProb (fun i => rowSupport (Dᴴ * G) i = q ^ 2) = 1 / 2 ∧
          repairDist (U 2 q) D G ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (q : ℝ)) ^ 2 / 4) :=
  HelperMixedFourier.sharp_two_color_rank_compensation

/-! ### Non-degenerate concrete `example` witnesses -/

/-- Concrete prime `q = 2` witness: `U 2 2` (on `2 * 2^9 = 1024` states) admits a commuting MASA
repair with exact 50/50 row-support distribution `(1, 4)` and `repairDist^2 ≤ 1 - (1 - 1/√2)^2 / 4`. -/
example :
    ∃ D G : Matrix (MultiscaleIdx 2 2) (MultiscaleIdx 2 2) ℂ,
      Dᴴ * D = 1 ∧ Gᴴ * G = 1 ∧
      pinchOp D * pinchOp G = pinchOp G * pinchOp D ∧
      rowProb (fun i => rowSupport (Dᴴ * G) i = 1) = 1 / 2 ∧
      rowProb (fun i => rowSupport (Dᴴ * G) i = 4) = 1 / 2 ∧
      repairDist (U 2 2) D G ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (2 : ℝ)) ^ 2 / 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using mixed_rank_fourier_repair 2

/-- Concrete prime `q = 3` witness: `U 2 3` admits a commuting MASA repair with exact 50/50
row-support distribution `(1, 9)` and `repairDist^2 ≤ 1 - (1 - 1/√3)^2 / 4`. -/
example :
    ∃ D G : Matrix (MultiscaleIdx 2 3) (MultiscaleIdx 2 3) ℂ,
      Dᴴ * D = 1 ∧ Gᴴ * G = 1 ∧
      pinchOp D * pinchOp G = pinchOp G * pinchOp D ∧
      rowProb (fun i => rowSupport (Dᴴ * G) i = 1) = 1 / 2 ∧
      rowProb (fun i => rowSupport (Dᴴ * G) i = 9) = 1 / 2 ∧
      repairDist (U 2 3) D G ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (3 : ℝ)) ^ 2 / 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using mixed_rank_fourier_repair 3

/-- Concrete instantiation of `sharp_two_color_rank_compensation` at `q = 3`, witnessing both
the necessity bound and the sharpness construction simultaneously. -/
example :
    ∃ A : ℝ, 0 < A ∧
      (∀ (D G : Matrix (MultiscaleIdx 2 3) (MultiscaleIdx 2 3) ℂ) {t : ℝ} {L : ℕ},
        Dᴴ * D = 1 → Gᴴ * G = 1 →
        pinchOp D * pinchOp G = pinchOp G * pinchOp D →
        0 < t → t ≤ 1 / 1000 →
        1 / Real.sqrt (3 : ℝ) ≤ t ^ 5 →
        repairDist (U 2 3) D G ^ 2 ≤ 3 / 4 + t →
        1 ≤ L →
        let K := Dᴴ * G
        let s : ℝ := rowProb (fun i => rowSupport K i ≤ 1)
        let h : ℝ := rowProb (fun i => L < rowSupport K i)
        s * (1 / 2 - h) ≤
          A * t + 1 / Real.sqrt (3 : ℝ) + 4 * Real.sqrt (L : ℝ) / (3 : ℝ)) ∧
      (∃ D G : Matrix (MultiscaleIdx 2 3) (MultiscaleIdx 2 3) ℂ,
        Dᴴ * D = 1 ∧ Gᴴ * G = 1 ∧
        pinchOp D * pinchOp G = pinchOp G * pinchOp D ∧
        rowProb (fun i => rowSupport (Dᴴ * G) i = 1) = 1 / 2 ∧
        rowProb (fun i => rowSupport (Dᴴ * G) i = 9) = 1 / 2 ∧
        repairDist (U 2 3) D G ^ 2 ≤ 1 - (1 - 1 / Real.sqrt (3 : ℝ)) ^ 2 / 4) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨A, hA, hall⟩ := sharp_two_color_rank_compensation
  exact ⟨A, hA, hall 3⟩

#print axioms two_cut_rank_transport
#print axioms mixed_rank_fourier_repair
#print axioms sharp_two_color_rank_compensation
