import HelperRigidity

open scoped Matrix BigOperators InnerProductSpace ComplexOrder
open HelperRigidity (atom pinchOp norm_atom)

/-- Main theorem (Common-basis midpoint skew-Hermitian rigidity):
For any finite-dimensional unitary `U` with entrywise bound `‖U i j‖ ≤ t ^ 2` (`0 < t ≤ 1/1000`),
if a single unitary basis `B` simultaneously approximates the canonical MASA pinching `pinchOp 1`
and the rotated pinching `pinchOp U` within squared HS operator norm `3 / 4 + t`, then:
1. There exist permutations `α, β : Equiv.Perm ι` and unit phases `a, b : ι → ℂ` such that every
   column of `B` is within squared `ℓ²` distance `40 * t` of the midpoint
   `(a k • e_{α k} + b k • U e_{β k}) / √2`.
2. The induced monomially conjugate matrix `V = Pᴴ * Q` (where `P i k = δ_{i, α k} a k` and
   `Q i k = b k * U i (β k)`) is almost skew-Hermitian in Frobenius norm:
   `∑ i j, ‖(V + Vᴴ) i j‖ ^ 2 ≤ 1000 * n * t`. -/
theorem common_basis_skew_rigidity {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U B : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hB : Bᴴ * B = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hU_entry : ∀ i j : ι, ‖U i j‖ ≤ t ^ 2)
    (hdist : max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖
      ‖pinchOp U - pinchOp B‖ ^ 2 ≤ 3 / 4 + t) :
    ∃ (α β : Equiv.Perm ι) (a b : ι → ℂ),
      (∀ k : ι, ‖a k‖ = 1) ∧
      (∀ k : ι, ‖b k‖ = 1) ∧
      (∀ k : ι,
        ∑ i : ι, ‖B i k - ((if i = α k then a k else 0) + b k * U i (β k)) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤
          40 * t) ∧
      (let P : Matrix ι ι ℂ := fun i k => if i = α k then a k else 0
       let Q : Matrix ι ι ℂ := fun i k => b k * U i (β k)
       let V : Matrix ι ι ℂ := Pᴴ * Q
       ∑ i : ι, ∑ j : ι, ‖(V + Vᴴ) i j‖ ^ 2 ≤ 1000 * (Fintype.card ι : ℝ) * t) :=
  HelperRigidity.common_basis_skew_rigidity U B hU hB ht0 ht1 hU_entry hdist

/-- Corollary (Modulus-asymmetry obstruction beyond `3 / 4`):
If `‖U i j‖ ≤ t ^ 2` (`0 < t ≤ 1/1000`) and for every pair of permutations `(α, β)` the
entrywise modulus-asymmetry defect `∑ i j, (‖U (α i) (β j)‖ - ‖U (α j) (β i)‖) ^ 2` exceeds
`1000 * n * t`, then no single unitary basis `B` can achieve
`max ‖pinchOp 1 - pinchOp B‖ ‖pinchOp U - pinchOp B‖ ^ 2 ≤ 3 / 4 + t`. -/
theorem common_basis_gap_of_modulus_asymmetry {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000)
    (hU_entry : ∀ i j : ι, ‖U i j‖ ≤ t ^ 2)
    (hasym : ∀ α β : Equiv.Perm ι,
      1000 * (Fintype.card ι : ℝ) * t <
        ∑ i : ι, ∑ j : ι, (‖U (α i) (β j)‖ - ‖U (α j) (β i)‖) ^ 2)
    (B : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) :
    3 / 4 + t <
      max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp U - pinchOp B‖ ^ 2 :=
  HelperRigidity.common_basis_gap_of_modulus_asymmetry U hU ht0 ht1 hU_entry hasym B hB

-- Non-degenerate concrete instantiation at `t = 1 / 4000` (where `1000 * n * t = n / 4`),
-- separating any modulus-asymmetric flat unitary strictly above `3 / 4 + 1 / 4000`.
example {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U B : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hB : Bᴴ * B = 1)
    (hU_entry : ∀ i j : ι, ‖U i j‖ ≤ (1 / 4000 : ℝ) ^ 2)
    (hasym : ∀ α β : Equiv.Perm ι,
      (Fintype.card ι : ℝ) / 4 <
        ∑ i : ι, ∑ j : ι, (‖U (α i) (β j)‖ - ‖U (α j) (β i)‖) ^ 2) :
    3 / 4 + 1 / 4000 <
      max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp U - pinchOp B‖ ^ 2 := by
  refine common_basis_gap_of_modulus_asymmetry U hU (t := 1 / 4000)
    (by norm_num) (by norm_num) hU_entry ?_ B hB
  intro α β
  have h := hasym α β
  linarith

-- Non-degenerate instantiation of the quantitative skew-Hermitian rigidity bound at `t = 1 / 2000`.
example {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U B : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hB : Bᴴ * B = 1)
    (hU_entry : ∀ i j : ι, ‖U i j‖ ≤ (1 / 2000 : ℝ) ^ 2)
    (hdist : max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖
      ‖pinchOp U - pinchOp B‖ ^ 2 ≤ 3 / 4 + 1 / 2000) :
    ∃ (α β : Equiv.Perm ι) (a b : ι → ℂ),
      (∀ k : ι, ‖a k‖ = 1) ∧
      (∀ k : ι, ‖b k‖ = 1) ∧
      (∀ k : ι,
        ∑ i : ι, ‖B i k - ((if i = α k then a k else 0) + b k * U i (β k)) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤
          1 / 50) ∧
      (let P : Matrix ι ι ℂ := fun i k => if i = α k then a k else 0
       let Q : Matrix ι ι ℂ := fun i k => b k * U i (β k)
       let V : Matrix ι ι ℂ := Pᴴ * Q
       ∑ i : ι, ∑ j : ι, ‖(V + Vᴴ) i j‖ ^ 2 ≤ (Fintype.card ι : ℝ) / 2) := by
  obtain ⟨α, β, a, b, ha, hb, hcol, hskew⟩ :=
    common_basis_skew_rigidity U B hU hB (t := 1 / 2000) (by norm_num) (by norm_num) hU_entry hdist
  refine ⟨α, β, a, b, ha, hb, ?_, ?_⟩
  · intro k
    have hk := hcol k
    linarith
  · dsimp only at hskew ⊢
    linarith

-- Non-degenerate finite-dimensional sanity check on `Fin 2` confirming `atom` has unit norm.
example : ‖atom (1 : Matrix (Fin 2) (Fin 2) ℂ) 0‖ = 1 :=
  norm_atom (1 : Matrix (Fin 2) (Fin 2) ℂ) (by simp) 0

#print axioms common_basis_skew_rigidity
#print axioms common_basis_gap_of_modulus_asymmetry
