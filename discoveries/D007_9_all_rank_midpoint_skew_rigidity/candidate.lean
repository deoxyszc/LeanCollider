import HelperMidpoint

open Matrix HelperMidpoint

/-!
# D-007.8: All-Rank Quantitative Midpoint & Skew-Hermitian Rigidity for Commuting MASA Repairs

For any finite nonempty index type `ι` of dimension `n = Fintype.card ι`, any unitary matrix
`U : Matrix ι ι ℂ` satisfying the quantitative `t⁵`-mixing and column-`ℓ¹` sparsity hypotheses
(`0 < t ≤ 1 / 1000`), and any commuting unitary rank-one pinching pair `(pinchOp D, pinchOp G)`
of arbitrary block ranks achieving near-optimal two-sided Hilbert-Schmidt repair distance
`repairDist U D G ^ 2 ≤ 3 / 4 + t`, there exist monomial unitaries `P, Q : Matrix ι ι ℂ` such that
with `K := Dᴴ * G` and `V := Pᴴ * U * Q * Kᴴ`,
```
frobNormSq (D - (1 / √2) • (P + U * Q * Kᴴ)) + frobNormSq (V + Vᴴ) ≤ A * n * t
```
for an absolute dimension-independent constant `A > 0`.
-/

theorem all_rank_midpoint_skew_rigidity :
    ∃ A : ℝ, 0 < A ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
        (U D G : Matrix ι ι ℂ),
        Uᴴ * U = 1 → Dᴴ * D = 1 → Gᴴ * G = 1 →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 / 1000 →
        (∀ v : ι → ℝ,
          ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
            (t ^ 5) ^ 2 * ∑ j : ι, v j ^ 2) →
        (∀ j : ι, ∑ i : ι, ‖U i j‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * t ^ 5) →
        pinchOp D * pinchOp G = pinchOp G * pinchOp D →
        repairDist U D G ^ 2 ≤ 3 / 4 + t →
        ∃ P Q : Matrix ι ι ℂ,
          IsMonomialUnitary P ∧ IsMonomialUnitary Q ∧
          let K := Dᴴ * G
          let V := Pᴴ * U * Q * Kᴴ
          frobNormSq (D - (1 / (Real.sqrt 2 : ℂ)) • (P + U * Q * Kᴴ)) +
            frobNormSq (V + Vᴴ) ≤ A * (Fintype.card ι : ℝ) * t :=
  all_rank_midpoint_skew_rigidity_core

/-- Non-degenerate 2×2 Hadamard (`H₂`) control witness: demonstrates that the midpoint and
skew-Hermitian defect vanishes identically (`= 0`) on a genuine rank-two non-common-basis
commuting pinching pair `(D, G)` with `Dᴴ * G = H₂`, `P = 1`, `Q = i • 1`, and `V = i • 1`. -/
example :
    ∃ (U D G P Q : Matrix (Fin 2) (Fin 2) ℂ),
      Uᴴ * U = 1 ∧ Dᴴ * D = 1 ∧ Gᴴ * G = 1 ∧
      IsMonomialUnitary P ∧ IsMonomialUnitary Q ∧
      ¬ IsMonomialUnitary (Dᴴ * G) ∧
      pinchOp D * pinchOp G = pinchOp G * pinchOp D ∧
      let K := Dᴴ * G
      let V := Pᴴ * U * Q * Kᴴ
      frobNormSq (D - (1 / (Real.sqrt 2 : ℂ)) • (P + U * Q * Kᴴ)) +
        frobNormSq (V + Vᴴ) = 0 := by
  let c : ℂ := 1 / (Real.sqrt 2 : ℂ)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hc_star : star c = c := by
    dsimp [c]; simp
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    dsimp [c]
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [hsqrt2_ne]
    rw [sq]; exact h2.symm
  let H2 : Matrix (Fin 2) (Fin 2) ℂ := c • !![1, 1; 1, -1]
  let ω : ℂ := c * (1 + Complex.I)
  have hω_norm : star ω * ω = 1 := by
    rw [show ω = c * (1 + Complex.I) from rfl, star_mul, hc_star]
    have hI : star (1 + Complex.I) * (1 + Complex.I) = 2 := by
      simp [Complex.star_def]; ring_nf; rw [Complex.I_sq]; ring
    calc star (1 + Complex.I) * c * (c * (1 + Complex.I))
        = (c * c) * (star (1 + Complex.I) * (1 + Complex.I)) := by ring
      _ = (1 / 2 : ℂ) * 2 := by rw [hc_sq, hI]
      _ = 1 := by norm_num
  have hH2_adj : H2ᴴ = H2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H2, Matrix.conjTranspose_apply, hc_star]
  have hH2_unit : H2ᴴ * H2 = 1 := by
    rw [hH2_adj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination (2 : ℂ) * hc_sq
  let U : Matrix (Fin 2) (Fin 2) ℂ := H2
  let D : Matrix (Fin 2) (Fin 2) ℂ := ω • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let G : Matrix (Fin 2) (Fin 2) ℂ := D * H2
  let P : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hD_unit : Dᴴ * D = 1 := by
    have hω_comm : ω * starRingEnd ℂ ω = 1 := by
      rw [mul_comm, ← Complex.star_def]; exact hω_norm
    simp [D, smul_smul, hω_comm]
  have hG_unit : Gᴴ * G = 1 := by
    calc Gᴴ * G = H2ᴴ * (Dᴴ * D) * H2 := by simp [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hD_unit, Matrix.mul_one, hH2_unit]
  have hP_mono : IsMonomialUnitary P :=
    ⟨Equiv.refl _, fun _ => 1, fun _ => by simp, fun i j => by
      by_cases h : i = j <;> simp [P, h]⟩
  have hQ_mono : IsMonomialUnitary Q :=
    ⟨Equiv.refl _, fun _ => Complex.I, fun _ => by simp, fun i j => by
      by_cases h : i = j <;> simp [Q, h]⟩
  have hK : Dᴴ * G = H2 := by
    calc Dᴴ * G = (Dᴴ * D) * H2 := by simp [G, Matrix.mul_assoc]
      _ = H2 := by rw [hD_unit, Matrix.one_mul]
  have hK_not_mono : ¬ IsMonomialUnitary (Dᴴ * G) := by
    rw [hK]
    rintro ⟨σ, φ, _, hH2eq⟩
    have h00 : H2 0 0 ≠ 0 := by
      simp [H2, c, hsqrt2_ne]
    have h10 : H2 1 0 ≠ 0 := by
      simp [H2, c, hsqrt2_ne]
    have h0eq : (0 : Fin 2) = σ 0 := by
      by_contra hne
      apply h00
      rw [hH2eq 0 0, if_neg hne]
    have h1eq : (1 : Fin 2) = σ 0 := by
      by_contra hne
      apply h10
      rw [hH2eq 1 0, if_neg hne]
    exact absurd (h0eq.trans h1eq.symm) (by decide)
  have hcomm : pinchOp D * pinchOp G = pinchOp G * pinchOp D := by
    ext x p
    have hatomD : ∀ i : Fin 2, atom D i = atom (1 : Matrix (Fin 2) (Fin 2) ℂ) i := by
      intro i
      ext ⟨q1, q2⟩
      change D q1 i * star (D q2 i) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) q1 i * star ((1 : Matrix (Fin 2) (Fin 2) ℂ) q2 i)
      simp only [D, Matrix.smul_apply, smul_eq_mul, star_mul]
      calc ω * (1 : Matrix (Fin 2) (Fin 2) ℂ) q1 i *
            (star ((1 : Matrix (Fin 2) (Fin 2) ℂ) q2 i) * star ω)
          = (star ω * ω) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) q1 i *
              star ((1 : Matrix (Fin 2) (Fin 2) ℂ) q2 i)) := by ring
        _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) q1 i *
              star ((1 : Matrix (Fin 2) (Fin 2) ℂ) q2 i) := by rw [hω_norm, one_mul]
    have hatomG : ∀ j : Fin 2, atom G j = atom H2 j := by
      intro j
      ext ⟨q1, q2⟩
      have hGeq : G = ω • H2 := by simp [G, D]
      change G q1 j * star (G q2 j) = H2 q1 j * star (H2 q2 j)
      simp only [hGeq, Matrix.smul_apply, smul_eq_mul, star_mul]
      calc ω * H2 q1 j * (star (H2 q2 j) * star ω)
          = (star ω * ω) * (H2 q1 j * star (H2 q2 j)) := by ring
        _ = H2 q1 j * star (H2 q2 j) := by rw [hω_norm, one_mul]
    have hED : pinchOp D = pinchOp (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [pinchOp, hatomD]
    have hEG : pinchOp G = pinchOp H2 := by
      simp [pinchOp, hatomG]
    rw [hED, hEG]
    change pinchOp (1 : Matrix (Fin 2) (Fin 2) ℂ) (pinchOp H2 x) p =
      pinchOp H2 (pinchOp (1 : Matrix (Fin 2) (Fin 2) ℂ) x) p
    simp only [pinchOp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, Fintype.sum_prod_type]
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [H2, hc_star] <;> ring_nf <;>
      simp only [hc_sq] <;> ring
  have hUQK : U * Q * (Dᴴ * G)ᴴ = Q := by
    rw [hK, hH2_adj]
    calc H2 * Q * H2 = Complex.I • (H2 * H2) := by simp [Q]
      _ = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            have hsq : H2 * H2 = 1 := by simpa [hH2_adj] using hH2_unit
            rw [hsq]
      _ = Q := rfl
  have hmid : D = c • (P + U * Q * (Dᴴ * G)ᴴ) := by
    rw [hUQK]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, P, Q, ω]
  have hV : Pᴴ * U * Q * (Dᴴ * G)ᴴ = Q := by
    have hP1 : Pᴴ = 1 := by simp [P]
    rw [hP1, Matrix.one_mul, hUQK]
  have hVskew : Q + Qᴴ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  refine ⟨U, D, G, P, Q, hH2_unit, hD_unit, hG_unit, hP_mono, hQ_mono, hK_not_mono, hcomm, ?_⟩
  dsimp only
  rw [show (1 / (Real.sqrt 2 : ℂ)) • (P + U * Q * (Dᴴ * G)ᴴ) = D from hmid.symm, sub_self,
    hV, hVskew]
  simp [frobNormSq]

/-- Direct instantiation witness confirming `all_rank_midpoint_skew_rigidity` yields a strictly
positive dimension-independent constant `A > 0` for the rigidity inequality. -/
example :
    ∃ A : ℝ, 0 < A ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
        (U D G : Matrix ι ι ℂ),
        Uᴴ * U = 1 → Dᴴ * D = 1 → Gᴴ * G = 1 →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 / 1000 →
        (∀ v : ι → ℝ,
          ∑ i : ι, (∑ j : ι, (‖U i j‖ ^ 2 - 1 / (Fintype.card ι : ℝ)) * v j) ^ 2 ≤
            (t ^ 5) ^ 2 * ∑ j : ι, v j ^ 2) →
        (∀ j : ι, ∑ i : ι, ‖U i j‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * t ^ 5) →
        pinchOp D * pinchOp G = pinchOp G * pinchOp D →
        repairDist U D G ^ 2 ≤ 3 / 4 + t →
        ∃ P Q : Matrix ι ι ℂ,
          IsMonomialUnitary P ∧ IsMonomialUnitary Q ∧
          let K := Dᴴ * G
          let V := Pᴴ * U * Q * Kᴴ
          frobNormSq (D - (1 / (Real.sqrt 2 : ℂ)) • (P + U * Q * Kᴴ)) +
            frobNormSq (V + Vᴴ) ≤ A * (Fintype.card ι : ℝ) * t :=
  all_rank_midpoint_skew_rigidity

#print axioms all_rank_midpoint_skew_rigidity
