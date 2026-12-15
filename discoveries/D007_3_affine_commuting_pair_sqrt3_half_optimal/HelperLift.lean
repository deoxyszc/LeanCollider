import HelperABA

namespace HelperLift

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperGram HelperSpectrum HelperUnitary HelperABA

/-! ### Right absorption of `pinchOp` by `centered` -/

lemma centered_mul_pinchOp_self
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) :
    centered A * pinchOp A = centered A := by
  calc
    centered A * pinchOp A
        = (pinchOp A - depol) * pinchOp A := rfl
    _ = pinchOp A * pinchOp A - depol * pinchOp A := sub_mul _ _ _
    _ = pinchOp A - depol := by rw [pinchOp_mul_self A hA, depol_mul_pinchOp A hA]
    _ = centered A := rfl

lemma centered_one_U_one_mul_pinchOp_one (q : ℕ) [Fact q.Prime] :
    (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ)) *
      pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) =
      centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ) := by
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  rw [mul_assoc, centered_mul_pinchOp_self 1 hI]

/-! ### Quadratic relation on standard atoms and lifted to the full space -/

lemma centered_one_U_one_sq_atom (q : ℕ) [Fact q.Prime] (j : Idx q) :
    ((centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ)) *
      (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ)))
      (atom (1 : Matrix (Idx q) (Idx q) ℂ) j) =
      (((1 : ℝ) / (q : ℝ)) •
        (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
          centered (1 : Matrix (Idx q) (Idx q) ℂ)))
        (atom (1 : Matrix (Idx q) (Idx q) ℂ) j) := by
  change (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
      centered (1 : Matrix (Idx q) (Idx q) ℂ))
    ((centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
      centered (1 : Matrix (Idx q) (Idx q) ℂ))
      (atom (1 : Matrix (Idx q) (Idx q) ℂ) j)) =
    ((1 : ℝ) / (q : ℝ)) •
      (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ))
        (atom (1 : Matrix (Idx q) (Idx q) ℂ) j)
  rw [centered_one_U_one_atom q j, map_sum]
  simp_rw [map_smul, centered_one_U_one_atom q, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← smul_assoc, Complex.real_smul]
  congr 1
  have hmul : (M q * M q) k j = ((1 : ℝ) / (q : ℝ)) * M q k j := by
    simp only [M_mul_M (q := q), Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ i : Idx q, ((M q i j : ℝ) : ℂ) * ((M q k i : ℝ) : ℂ)
        = ∑ i : Idx q, (((M q k i * M q i j : ℝ)) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.ofReal_mul, mul_comm]
    _ = (((∑ i : Idx q, M q k i * M q i j : ℝ)) : ℂ) := by
            rw [Complex.ofReal_sum]
    _ = (((M q * M q) k j : ℝ) : ℂ) := by
            rw [Matrix.mul_apply]
    _ = ((((1 : ℝ) / (q : ℝ)) * M q k j : ℝ) : ℂ) := by
            rw [hmul]
    _ = (((1 : ℝ) / (q : ℝ) : ℝ) : ℂ) * ((M q k j : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul]

theorem centered_one_U_one_sq (q : ℕ) [Fact q.Prime] :
    (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ)) *
      (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ)) =
      ((1 : ℝ) / (q : ℝ)) •
        (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
          centered (1 : Matrix (Idx q) (Idx q) ℂ)) := by
  set T := centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
      centered (1 : Matrix (Idx q) (Idx q) ℂ)
  have hT_pinch : ∀ x, T (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) x) = T x := fun x =>
    congr_arg (fun L => L x) (centered_one_U_one_mul_pinchOp_one q)
  refine ContinuousLinearMap.ext fun z => ?_
  calc
    (T * T) z = T (T z) := rfl
    _ = T (T (pinchOp 1 z)) := by rw [hT_pinch z]
    _ = (T * T) (pinchOp 1 z) := rfl
    _ = (T * T) (∑ j : Idx q, ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) j, z⟫_ℂ •
          atom (1 : Matrix (Idx q) (Idx q) ℂ) j) := by rw [pinchOp_apply]
    _ = ∑ j : Idx q, ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) j, z⟫_ℂ •
          (T * T) (atom (1 : Matrix (Idx q) (Idx q) ℂ) j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
    _ = ∑ j : Idx q, ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) j, z⟫_ℂ •
          (((1 : ℝ) / (q : ℝ)) • T) (atom (1 : Matrix (Idx q) (Idx q) ℂ) j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [centered_one_U_one_sq_atom q j]
    _ = (((1 : ℝ) / (q : ℝ)) • T)
          (∑ j : Idx q, ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) j, z⟫_ℂ •
            atom (1 : Matrix (Idx q) (Idx q) ℂ) j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
    _ = (((1 : ℝ) / (q : ℝ)) • T) (pinchOp 1 z) := by rw [← pinchOp_apply]
    _ = ((1 : ℝ) / (q : ℝ)) • T (pinchOp 1 z) := rfl
    _ = ((1 : ℝ) / (q : ℝ)) • T z := by rw [hT_pinch z]
    _ = (((1 : ℝ) / (q : ℝ)) • T) z := rfl

/-! ### Non-vanishing of `T` via orthonormal standard atoms -/

theorem centered_one_U_one_ne_zero (q : ℕ) [Fact q.Prime] :
    (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ)) ≠ 0 := by
  intro hT
  apply M_ne_zero (q := q)
  ext i j
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  have h0 :
      (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ))
        (atom (1 : Matrix (Idx q) (Idx q) ℂ) j) = 0 := by
    rw [hT]
    rfl
  rw [centered_one_U_one_atom q j] at h0
  have hinner :
      ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) i,
        ∑ k : Idx q, ((M q k j : ℝ) : ℂ) •
          atom (1 : Matrix (Idx q) (Idx q) ℂ) k⟫_ℂ = 0 := by
    rw [h0, inner_zero_right]
  rw [inner_sum] at hinner
  have hterm : ∀ k : Idx q,
      ⟪atom (1 : Matrix (Idx q) (Idx q) ℂ) i,
        ((M q k j : ℝ) : ℂ) • atom (1 : Matrix (Idx q) (Idx q) ℂ) k⟫_ℂ =
        if i = k then ((M q k j : ℝ) : ℂ) else 0 := by
    intro k
    rw [inner_smul_right, inner_atom_self_eq_ite 1 hI i k]
    split_ifs <;> simp
  simp_rw [hterm] at hinner
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hinner
  exact Complex.ofReal_eq_zero.mp hinner

/-! ### Combined target matching `HelperNorm.norm_mul_and_commutator_of_projections` -/

theorem centered_one_U_one_ne_zero_and_sq (q : ℕ) [Fact q.Prime] :
    (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ)) ≠ 0 ∧
      (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
          centered (1 : Matrix (Idx q) (Idx q) ℂ)) *
        (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
          centered (1 : Matrix (Idx q) (Idx q) ℂ)) =
        ((1 : ℝ) / (q : ℝ)) •
          (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
            centered (1 : Matrix (Idx q) (Idx q) ℂ)) :=
  ⟨centered_one_U_one_ne_zero q, centered_one_U_one_sq q⟩

end HelperLift
