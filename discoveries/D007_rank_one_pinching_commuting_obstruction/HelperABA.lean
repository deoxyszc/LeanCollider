import HelperCentered
import HelperSpectrum
import HelperUnitary

namespace HelperABA

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperCommon HelperCentered HelperGram HelperSpectrum HelperUnitary

/-! ### Absorption identity for `centered A * centered B * centered A` -/

theorem centered_mul_centered_mul_centered
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    centered A * centered B * centered A =
      pinchOp A * pinchOp B * pinchOp A - depol := by
  have hAB : centered A * centered B = pinchOp A * pinchOp B - depol := by
    calc
      centered A * centered B
          = centered A * (pinchOp B - depol) := rfl
      _ = centered A * pinchOp B - centered A * depol := mul_sub _ _ _
      _ = centered A * pinchOp B := by rw [centered_mul_depol A hA, sub_zero]
      _ = (pinchOp A - depol) * pinchOp B := rfl
      _ = pinchOp A * pinchOp B - depol * pinchOp B := sub_mul _ _ _
      _ = pinchOp A * pinchOp B - depol := by rw [depol_mul_pinchOp B hB]
  calc
    centered A * centered B * centered A
        = (pinchOp A * pinchOp B - depol) * centered A := by rw [hAB]
    _ = (pinchOp A * pinchOp B) * centered A - depol * centered A := sub_mul _ _ _
    _ = (pinchOp A * pinchOp B) * centered A := by rw [depol_mul_centered A hA, sub_zero]
    _ = (pinchOp A * pinchOp B) * (pinchOp A - depol) := rfl
    _ = pinchOp A * pinchOp B * pinchOp A - (pinchOp A * pinchOp B) * depol := mul_sub _ _ _
    _ = pinchOp A * pinchOp B * pinchOp A - pinchOp A * (pinchOp B * depol) := by
          rw [mul_assoc (pinchOp A) (pinchOp B) depol]
    _ = pinchOp A * pinchOp B * pinchOp A - pinchOp A * depol := by rw [pinchOp_mul_depol B hB]
    _ = pinchOp A * pinchOp B * pinchOp A - depol := by rw [pinchOp_mul_depol A hA]

/-! ### Action of `E_I E_U E_I` and `depol` on standard atoms -/

lemma card_idx (q : ℕ) [Fact q.Prime] :
    Fintype.card (Idx q) = q ^ 3 := by
  have : NeZero q := ⟨(Fact.out (p := q.Prime)).ne_zero⟩
  simp only [Idx, Fintype.card_prod, ZMod.card]
  ring

theorem pinchOp_one_pinchOp_U_pinchOp_one_atom (q : ℕ) [Fact q.Prime] (j : Idx q) :
    (pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) * pinchOp (U q) *
        pinchOp (1 : Matrix (Idx q) (Idx q) ℂ))
      (atom (1 : Matrix (Idx q) (Idx q) ℂ) j) =
      ∑ i : Idx q, (((P q * (P q)ᵀ) i j : ℝ) : ℂ) •
        atom (1 : Matrix (Idx q) (Idx q) ℂ) i := by
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  change pinchOp 1 (pinchOp (U q) (pinchOp 1 (atom 1 j))) = _
  rw [pinchOp_apply_atom_self 1 hI j, pinchOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [inner_pinchOp_right, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_atom_atom 1 (U q) i k, inner_atom_atom_symm 1 (U q) j k]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.transpose_apply,
    norm_sq_U_eq_P]

theorem depol_atom_one (q : ℕ) [Fact q.Prime] (j : Idx q) :
    depol (atom (1 : Matrix (Idx q) (Idx q) ℂ) j) =
      ∑ i : Idx q, (((1 : ℝ) / (q : ℝ) ^ 3 : ℝ) : ℂ) •
        atom (1 : Matrix (Idx q) (Idx q) ℂ) i := by
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  rw [depol_apply, inner_idVec_atom 1 hI j, card_idx q,
    ← sum_atom_eq_idVec (1 : Matrix (Idx q) (Idx q) ℂ) hI, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rfl

/-! ### Main operator-to-matrix identity on standard atoms -/

theorem centered_one_U_one_atom (q : ℕ) [Fact q.Prime] (j : Idx q) :
    (centered (1 : Matrix (Idx q) (Idx q) ℂ) * centered (U q) *
        centered (1 : Matrix (Idx q) (Idx q) ℂ))
      (atom (1 : Matrix (Idx q) (Idx q) ℂ) j) =
      ∑ i : Idx q, ((M q i j : ℝ) : ℂ) •
        atom (1 : Matrix (Idx q) (Idx q) ℂ) i := by
  have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
  have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
  rw [centered_mul_centered_mul_centered 1 (U q) hI hU,
    sub_apply,
    pinchOp_one_pinchOp_U_pinchOp_one_atom q j,
    depol_atom_one q j,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  simp only [M, Matrix.sub_apply, Matrix.of_apply, Complex.ofReal_sub]

end HelperABA
