import HelperAtom
import HelperUnitary
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace HelperCommonBasis

open scoped BigOperators Matrix InnerProductSpace
open HelperAtom HelperGram HelperUnitary

/-! ### Column-wise atom residual and collision lower bound -/

/-- For unitary matrices `A, B` and any column index `k`, the squared norm of
`(E_A - E_B) (atom B k)` equals `1 - ∑ i, ‖(Aᴴ * B) i k‖ ^ 4`. -/
theorem norm_sub_pinchOp_atom_right_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (k : ι) :
    ‖(pinchOp A - pinchOp B) (atom B k)‖ ^ 2 =
      1 - ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
  have hneg : ‖(pinchOp A - pinchOp B) (atom B k)‖ = ‖(pinchOp B - pinchOp A) (atom B k)‖ := by
    rw [show (pinchOp A - pinchOp B) (atom B k) = -((pinchOp B - pinchOp A) (atom B k)) by simp]
    exact norm_neg _
  rw [hneg, norm_sub_pinchOp_atom_sq B A hB hA k]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconj : (Bᴴ * A) k i = star ((Aᴴ * B) i k) := by
    have h := congrFun (congrFun (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] :
      (Aᴴ * B)ᴴ = Bᴴ * A) k) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hconj, norm_star]

/-- Operator-norm upper bound `‖E_A - E_B‖ ≤ d` implies the column-wise `ℓ⁴` collision
lower bound `1 - d² ≤ ∑ i, ‖(Aᴴ * B) i k‖⁴` for every column `k` of `B`. -/
theorem col_collision_sum_ge_of_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {d : ℝ}
    (hd : ‖pinchOp A - pinchOp B‖ ≤ d) (k : ι) :
    1 - d ^ 2 ≤ ∑ i : ι, ‖(Aᴴ * B) i k‖ ^ 4 := by
  have h1 : ‖(pinchOp A - pinchOp B) (atom B k)‖ ≤ d := by
    calc
      ‖(pinchOp A - pinchOp B) (atom B k)‖
          ≤ ‖pinchOp A - pinchOp B‖ * ‖atom B k‖ :=
            ContinuousLinearMap.le_opNorm (pinchOp A - pinchOp B) (atom B k)
      _ = ‖pinchOp A - pinchOp B‖ := by rw [norm_atom B hB k, mul_one]
      _ ≤ d := hd
  have h2 : ‖(pinchOp A - pinchOp B) (atom B k)‖ ^ 2 ≤ d ^ 2 := by
    nlinarith [norm_nonneg ((pinchOp A - pinchOp B) (atom B k))]
  rw [norm_sub_pinchOp_atom_right_sq A B hA hB k] at h2
  linarith

/-! ### Elementary finite-sum and unitary preservation helpers -/

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg ha0 hs0]

private lemma mul_star_eq_norm_sq_complex (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_norm_sq_mulVec_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (x : ι → ℂ) :
    ∑ i : ι, ‖(M *ᵥ x) i‖ ^ 2 = ∑ j : ι, ‖x j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  have h1 : ∀ i : ι, ((‖(M *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) = star ((M *ᵥ x) i) * (M *ᵥ x) i := fun i =>
    (mul_star_eq_norm_sq_complex _).symm
  have h2 : ∀ j : ι, ((‖x j‖ ^ 2 : ℝ) : ℂ) = star (x j) * x j := fun j =>
    (mul_star_eq_norm_sq_complex _).symm
  simp_rw [h1, h2]
  calc
    ∑ i : ι, star ((M *ᵥ x) i) * (M *ᵥ x) i
        = ∑ i : ι, (∑ j : ι, star (M i j) * star (x j)) * (∑ k : ι, M i k * x k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine congrArg₂ (· * ·) ?_ rfl
          rw [Matrix.mulVec, dotProduct, star_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [star_mul, mul_comm]
    _ = ∑ j : ι, ∑ k : ι, star (x j) * x k * (∑ i : ι, star (M i j) * M i k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ j : ι, ∑ k : ι, star (x j) * x k * (Mᴴ * M) j k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = ∑ j : ι, star (x j) * x j := by
          simp_rw [hM, Matrix.one_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp

private lemma sum_norm_sq_col_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : Bᴴ * B = 1) (k : ι) :
    ∑ i : ι, ‖B i k‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  have h1 : ((∑ i : ι, ‖B i k‖ ^ 2 : ℝ) : ℂ) = ∑ i : ι, star (B i k) * B i k := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => (mul_star_eq_norm_sq_complex _).symm
  rw [h1]
  have hkk : (Bᴴ * B) k k = (1 : Matrix ι ι ℂ) k k := congrFun (congrFun hB k) k
  calc
    ∑ i : ι, star (B i k) * B i k = (Bᴴ * B) k k := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = (1 : Matrix ι ι ℂ) k k := hkk
    _ = ((1 : ℝ) : ℂ) := by simp

private lemma euclidean_inner_eq {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫_ℂ = ∑ i : ι, star (f i) * g i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-! ### Single-vector `ℓ⁴` truncation uncertainty inequality -/

/-- For a unitary matrix `U` with entrywise bound `‖U i j‖ ≤ μ`, any unit vector `v`
(`∑ i, ‖v i‖² = 1`), `w = Uᴴ *ᵥ v`, and any cutoff `τ > 0`, the smaller `ℓ⁴` collision
sum satisfies `min (∑ ‖v i‖⁴) (∑ ‖w j‖⁴) ≤ ((1 + μ / τ) / 2)² + τ`. -/
theorem min_l4_le_truncation_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hU_bound : ∀ i j : ι, ‖U i j‖ ≤ μ)
    (v : ι → ℂ) (hv : ∑ i : ι, ‖v i‖ ^ 2 = 1)
    {τ : ℝ} (hτ : 0 < τ) :
    min (∑ i : ι, ‖v i‖ ^ 4) (∑ j : ι, ‖(Uᴴ *ᵥ v) j‖ ^ 4) ≤
      ((1 + μ / τ) / 2) ^ 2 + τ := by
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hU_adj_unit : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hU_right
  have hw : ∑ j : ι, ‖w j‖ ^ 2 = 1 := by
    simpa [w, hv] using sum_norm_sq_mulVec_of_unitary Uᴴ hU_adj_unit v
  let S : Finset ι := Finset.univ.filter (fun i => τ < ‖v i‖ ^ 2)
  let T : Finset ι := Finset.univ.filter (fun j => τ < ‖w j‖ ^ 2)
  let a : ℝ := ∑ i ∈ S, ‖v i‖ ^ 2
  let b : ℝ := ∑ j ∈ T, ‖w j‖ ^ 2
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun j _ => sq_nonneg _
  have ha1 : a ≤ 1 := by
    calc
      a ≤ ∑ i ∈ Finset.univ, ‖v i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      _ = 1 := hv
  have hb1 : b ≤ 1 := by
    calc
      b ≤ ∑ j ∈ Finset.univ, ‖w j‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
      _ = 1 := hw
  have hScard : (S.card : ℝ) ≤ 1 / τ := by
    have h1 : (S.card : ℝ) * τ ≤ a := by
      calc
        (S.card : ℝ) * τ = ∑ _i ∈ S, τ := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, ‖v i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact le_of_lt (Finset.mem_filter.mp hi).2
    rw [le_div_iff₀ hτ]
    linarith
  have hTcard : (T.card : ℝ) ≤ 1 / τ := by
    have h1 : (T.card : ℝ) * τ ≤ b := by
      calc
        (T.card : ℝ) * τ = ∑ _j ∈ T, τ := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ T, ‖w j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact le_of_lt (Finset.mem_filter.mp hj).2
    rw [le_div_iff₀ hτ]
    linarith
  -- Heavy-plus-tail `ℓ⁴` upper bounds
  have hv4 : ∑ i : ι, ‖v i‖ ^ 4 ≤ a ^ 2 + τ := by
    have hsplit : ∑ i : ι, ‖v i‖ ^ 4 = (∑ i ∈ S, ‖v i‖ ^ 4) + (∑ i ∈ Sᶜ, ‖v i‖ ^ 4) :=
      (Finset.sum_add_sum_compl S (fun i => ‖v i‖ ^ 4)).symm
    rw [hsplit]
    have hheavy : ∑ i ∈ S, ‖v i‖ ^ 4 ≤ a ^ 2 := by
      have hrew : ∑ i ∈ S, ‖v i‖ ^ 4 = ∑ i ∈ S, (‖v i‖ ^ 2) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      exact sum_sq_le_sq_sum S (fun i => ‖v i‖ ^ 2) fun i _ => sq_nonneg _
    have htail : ∑ i ∈ Sᶜ, ‖v i‖ ^ 4 ≤ τ := by
      calc
        ∑ i ∈ Sᶜ, ‖v i‖ ^ 4 ≤ ∑ i ∈ Sᶜ, τ * ‖v i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hnot : ¬ (τ < ‖v i‖ ^ 2) := by
            intro hlt
            exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          have hle : ‖v i‖ ^ 2 ≤ τ := le_of_not_gt hnot
          have hpow : ‖v i‖ ^ 4 = ‖v i‖ ^ 2 * ‖v i‖ ^ 2 := by ring
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = τ * ∑ i ∈ Sᶜ, ‖v i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ τ * ∑ i : ι, ‖v i‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _) hτ.le
        _ = τ := by rw [hv, mul_one]
    linarith
  have hw4 : ∑ j : ι, ‖w j‖ ^ 4 ≤ b ^ 2 + τ := by
    have hsplit : ∑ j : ι, ‖w j‖ ^ 4 = (∑ j ∈ T, ‖w j‖ ^ 4) + (∑ j ∈ Tᶜ, ‖w j‖ ^ 4) :=
      (Finset.sum_add_sum_compl T (fun j => ‖w j‖ ^ 4)).symm
    rw [hsplit]
    have hheavy : ∑ j ∈ T, ‖w j‖ ^ 4 ≤ b ^ 2 := by
      have hrew : ∑ j ∈ T, ‖w j‖ ^ 4 = ∑ j ∈ T, (‖w j‖ ^ 2) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      exact sum_sq_le_sq_sum T (fun j => ‖w j‖ ^ 2) fun j _ => sq_nonneg _
    have htail : ∑ j ∈ Tᶜ, ‖w j‖ ^ 4 ≤ τ := by
      calc
        ∑ j ∈ Tᶜ, ‖w j‖ ^ 4 ≤ ∑ j ∈ Tᶜ, τ * ‖w j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hnot : ¬ (τ < ‖w j‖ ^ 2) := by
            intro hlt
            exact Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          have hle : ‖w j‖ ^ 2 ≤ τ := le_of_not_gt hnot
          have hpow : ‖w j‖ ^ 4 = ‖w j‖ ^ 2 * ‖w j‖ ^ 2 := by ring
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = τ * ∑ j ∈ Tᶜ, ‖w j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ τ * ∑ j : ι, ‖w j‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _) hτ.le
        _ = τ := by rw [hw, mul_one]
    linarith
  -- Truncated vectors in `EuclideanSpace ℂ ι`
  let xFun : ι → ℂ := fun i => if i ∈ S then v i else 0
  let zFun : ι → ℂ := fun j => if j ∈ T then w j else 0
  let yFun : ι → ℂ := U *ᵥ zFun
  let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  let xE : EuclideanSpace ℂ ι := WithLp.toLp 2 xFun
  let yE : EuclideanSpace ℂ ι := WithLp.toLp 2 yFun
  have hvE_norm : ‖vE‖ = 1 := by
    have hsq : ‖vE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hv
    nlinarith [norm_nonneg vE]
  have hxE_norm_sq : ‖xE‖ ^ 2 = a := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : ι, ‖xFun i‖ ^ 2 = ∑ i : ι, if i ∈ S then ‖v i‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [xFun, hi]
      _ = ∑ i ∈ S, ‖v i‖ ^ 2 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hyE_norm_sq : ‖yE‖ ^ 2 = b := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : ι, ‖yFun i‖ ^ 2 = ∑ j : ι, ‖zFun j‖ ^ 2 :=
        sum_norm_sq_mulVec_of_unitary U hU zFun
      _ = ∑ j : ι, if j ∈ T then ‖w j‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ T <;> simp [zFun, hj]
      _ = ∑ j ∈ T, ‖w j‖ ^ 2 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hinner_vx : ⟪vE, xE⟫_ℂ = ((a : ℝ) : ℂ) := by
    rw [euclidean_inner_eq]
    calc
      ∑ i : ι, star (v i) * xFun i
          = ∑ i : ι, if i ∈ S then ((‖v i‖ ^ 2 : ℝ) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S
            · simp only [xFun, hi, ↓reduceIte, mul_star_eq_norm_sq_complex]
            · simp [xFun, hi]
      _ = ∑ i ∈ S, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ((a : ℝ) : ℂ) := by dsimp [a]; push_cast; rfl
  have hinner_vy : ⟪vE, yE⟫_ℂ = ((b : ℝ) : ℂ) := by
    rw [euclidean_inner_eq]
    have hswap : ∑ i : ι, star (v i) * yFun i = ∑ j : ι, star (w j) * zFun j := by
      calc
        ∑ i : ι, star (v i) * (U *ᵥ zFun) i
            = ∑ i : ι, ∑ j : ι, star (v i) * (U i j * zFun j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ j : ι, (∑ i : ι, star (v i) * U i j) * zFun j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = ∑ j : ι, star (w j) * zFun j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
                RingHom.id_apply, mul_comm]
    rw [hswap]
    calc
      ∑ j : ι, star (w j) * zFun j
          = ∑ j : ι, if j ∈ T then ((‖w j‖ ^ 2 : ℝ) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∈ T
            · simp only [zFun, hj, ↓reduceIte, mul_star_eq_norm_sq_complex]
            · simp [zFun, hj]
      _ = ∑ j ∈ T, ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ((b : ℝ) : ℂ) := by dsimp [b]; push_cast; rfl
  have hab_sq_le : (a + b) ^ 2 ≤ ‖xE + yE‖ ^ 2 := by
    have hinner : ⟪vE, xE + yE⟫_ℂ = ((a + b : ℝ) : ℂ) := by
      rw [inner_add_right, hinner_vx, hinner_vy]
      push_cast
      rfl
    have hcs : ‖⟪vE, xE + yE⟫_ℂ‖ ≤ ‖vE‖ * ‖xE + yE‖ := norm_inner_le_norm vE (xE + yE)
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (add_nonneg ha0 hb0), hvE_norm,
      one_mul] at hcs
    nlinarith [add_nonneg ha0 hb0, norm_nonneg (xE + yE)]
  -- Cross term bound `2 Re ⟪xE, yE⟫ ≤ (μ / τ) (a + b)`
  let Lv : ℝ := ∑ i ∈ S, ‖v i‖
  let Lw : ℝ := ∑ j ∈ T, ‖w j‖
  have hLv_sq : Lv ^ 2 ≤ (1 / τ) * a := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    calc
      Lv ^ 2 ≤ (S.card : ℝ) * a := hcs
      _ ≤ (1 / τ) * a := mul_le_mul_of_nonneg_right hScard ha0
  have hLw_sq : Lw ^ 2 ≤ (1 / τ) * b := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun j => ‖w j‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    calc
      Lw ^ 2 ≤ (T.card : ℝ) * b := hcs
      _ ≤ (1 / τ) * b := mul_le_mul_of_nonneg_right hTcard hb0
  have hcross : ‖⟪xE, yE⟫_ℂ‖ ≤ μ * Lv * Lw := by
    rw [euclidean_inner_eq]
    have hexpr : ∑ i : ι, star (xFun i) * yFun i =
        ∑ i ∈ S, ∑ j ∈ T, star (v i) * U i j * w j := by
      calc
        ∑ i : ι, star (xFun i) * (U *ᵥ zFun) i
            = ∑ i : ι, if i ∈ S then star (v i) * ∑ j : ι, U i j * zFun j else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ S <;> simp [xFun, hi, Matrix.mulVec, dotProduct]
        _ = ∑ i ∈ S, star (v i) * ∑ j : ι, U i j * zFun j := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i ∈ S, ∑ j ∈ T, star (v i) * U i j * w j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hinner : ∑ j : ι, U i j * zFun j = ∑ j ∈ T, U i j * w j := by
                calc
                  ∑ j : ι, U i j * zFun j = ∑ j : ι, if j ∈ T then U i j * w j else 0 := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hj : j ∈ T <;> simp [zFun, hj]
                  _ = ∑ j ∈ T, U i j * w j := by
                    rw [Finset.sum_ite_mem, Finset.univ_inter]
              rw [hinner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexpr]
    calc
      ‖∑ i ∈ S, ∑ j ∈ T, star (v i) * U i j * w j‖
          ≤ ∑ i ∈ S, ‖∑ j ∈ T, star (v i) * U i j * w j‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, ∑ j ∈ T, ‖star (v i) * U i j * w j‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i ∈ S, ∑ j ∈ T, μ * ‖v i‖ * ‖w j‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, norm_star]
            have h1 : ‖v i‖ * ‖U i j‖ * ‖w j‖ ≤ ‖v i‖ * μ * ‖w j‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hU_bound i j) (norm_nonneg _)) (norm_nonneg _)
            linarith
      _ = μ * Lv * Lw := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rw [← Finset.mul_sum]
  have h2cross : 2 * RCLike.re ⟪xE, yE⟫_ℂ ≤ (μ / τ) * (a + b) := by
    have hre : RCLike.re ⟪xE, yE⟫_ℂ ≤ ‖⟪xE, yE⟫_ℂ‖ := RCLike.re_le_norm _
    have hamgm : 2 * (Lv * Lw) ≤ Lv ^ 2 + Lw ^ 2 := by nlinarith [sq_nonneg (Lv - Lw)]
    have hmul : 2 * (μ * Lv * Lw) ≤ μ * ((1 / τ) * a + (1 / τ) * b) := by
      have h1 : 2 * (Lv * Lw) ≤ (1 / τ) * a + (1 / τ) * b := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hμ0
      linarith
    have hring : μ * ((1 / τ) * a + (1 / τ) * b) = (μ / τ) * (a + b) := by ring
    linarith
  have hsum_sq : (a + b) ^ 2 ≤ (1 + μ / τ) * (a + b) := by
    have hexpand : ‖xE + yE‖ ^ 2 = ‖xE‖ ^ 2 + 2 * RCLike.re ⟪xE, yE⟫_ℂ + ‖yE‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) xE yE
    rw [hxE_norm_sq, hyE_norm_sq] at hexpand
    linarith
  have hab_le : a + b ≤ 1 + μ / τ := by
    rcases eq_or_lt_of_le (add_nonneg ha0 hb0) with h0 | hpos
    · rw [← h0]
      exact add_nonneg zero_le_one (div_nonneg hμ0 hτ.le)
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsum_sq) hpos
  -- Deduce the bound on `min (∑ ‖v i‖⁴) (∑ ‖w j‖⁴)`
  rcases le_total a b with hab | hba
  · have ha_half : a ≤ (1 + μ / τ) / 2 := by linarith
    have ha_sq : a ^ 2 ≤ ((1 + μ / τ) / 2) ^ 2 := pow_le_pow_left₀ ha0 ha_half 2
    exact le_trans (min_le_left _ _) (by linarith)
  · have hb_half : b ≤ (1 + μ / τ) / 2 := by linarith
    have hb_sq : b ^ 2 ≤ ((1 + μ / τ) / 2) ^ 2 := pow_le_pow_left₀ hb0 hb_half 2
    exact le_trans (min_le_right _ _) (by linarith)

/-! ### Entrywise coherence bound for the prime affine-plane unitary `U q` -/

theorem norm_U_le_inv_q (q : ℕ) [Fact q.Prime] (a b : Idx q) :
    ‖U q a b‖ ≤ 1 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out (p := q.Prime)).pos
  have hsq : ‖U q a b‖ ^ 2 ≤ (1 / (q : ℝ)) ^ 2 := by
    rw [norm_sq_U_eq_P]
    simp only [HelperGram.P]
    split_ifs
    · rw [div_pow, one_pow]
    · exact sq_nonneg _
  nlinarith [norm_nonneg (U q a b), div_nonneg zero_le_one hq_pos.le]

/-! ### Asymptotic lower bound for any common basis repair of `(I, U q)` -/

/-- For every `ε > 0`, there exists `Q : ℕ` such that for all primes `q ≥ Q` and every
unitary matrix `B`, the two-sided common-basis pinching error satisfies
`√3 / 2 - ε ≤ max ‖E_I - E_B‖ ‖E_{U q} - E_B‖`. -/
theorem affine_common_basis_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      ∀ B : Matrix (Idx q) (Idx q) ℂ, Bᴴ * B = 1 →
        Real.sqrt 3 / 2 - ε ≤
          max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
              ‖pinchOp (U q) - pinchOp B‖ := by
  by_cases hbig : Real.sqrt 3 / 2 ≤ ε
  · refine ⟨0, fun q _ _ B _ => ?_⟩
    have hnonneg : (0 : ℝ) ≤ max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
        ‖pinchOp (U q) - pinchOp B‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    linarith
  · have hbig' : ε < Real.sqrt 3 / 2 := lt_of_not_ge hbig
    let c : ℝ := Real.sqrt 3 / 2 - ε
    have hc_pos : 0 < c := sub_pos.mpr hbig'
    have hc_lt : c < Real.sqrt 3 / 2 := by dsimp [c]; linarith
    have hc_sq_lt : c ^ 2 < 3 / 4 := by
      have hsqrt3_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      nlinarith [hc_pos, hc_lt, hsqrt3_sq]
    let δ : ℝ := 3 / 4 - c ^ 2
    have hδ_pos : 0 < δ := sub_pos.mpr hc_sq_lt
    let τ : ℝ := δ / 2
    have hτ_pos : 0 < τ := half_pos hδ_pos
    let m : ℝ := min 1 (δ / 2)
    have hm_pos : 0 < m := lt_min zero_lt_one hτ_pos
    let Q : ℕ := Nat.ceil (1 / (τ * m)) + 1
    refine ⟨Q, fun q _ hq B hB => ?_⟩
    have hq_prime : q.Prime := Fact.out
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
    have hI : (1 : Matrix (Idx q) (Idx q) ℂ)ᴴ * 1 = 1 := by simp
    have hU : (U q)ᴴ * U q = 1 := U_conjTranspose_mul q
    let D : ℝ := max ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖
      ‖pinchOp (U q) - pinchOp B‖
    have hD_nonneg : 0 ≤ D := le_trans (norm_nonneg _) (le_max_left _ _)
    have hD1 : ‖pinchOp (1 : Matrix (Idx q) (Idx q) ℂ) - pinchOp B‖ ≤ D := le_max_left _ _
    have hD2 : ‖pinchOp (U q) - pinchOp B‖ ≤ D := le_max_right _ _
    let k0 : Idx q := (0, 0, 0)
    have hcol1 : 1 - D ^ 2 ≤ ∑ i : Idx q, ‖B i k0‖ ^ 4 := by
      simpa using col_collision_sum_ge_of_opNorm_le (1 : Matrix (Idx q) (Idx q) ℂ) B hI hB hD1 k0
    have hcol2 : 1 - D ^ 2 ≤ ∑ j : Idx q, ‖((U q)ᴴ * B) j k0‖ ^ 4 :=
      col_collision_sum_ge_of_opNorm_le (U q) B hU hB hD2 k0
    let v : Idx q → ℂ := fun i => B i k0
    have hv_unit : ∑ i : Idx q, ‖v i‖ ^ 2 = 1 := sum_norm_sq_col_unitary B hB k0
    have hmulVec_eq : ∀ j : Idx q, ((U q)ᴴ *ᵥ v) j = ((U q)ᴴ * B) j k0 := fun j => by
      simp [v, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    have hcol2' : 1 - D ^ 2 ≤ ∑ j : Idx q, ‖((U q)ᴴ *ᵥ v) j‖ ^ 4 := by
      simpa [hmulVec_eq] using hcol2
    have hmin_ge : 1 - D ^ 2 ≤ min (∑ i : Idx q, ‖v i‖ ^ 4) (∑ j : Idx q, ‖((U q)ᴴ *ᵥ v) j‖ ^ 4) :=
      le_min hcol1 hcol2'
    have hmin_le : min (∑ i : Idx q, ‖v i‖ ^ 4) (∑ j : Idx q, ‖((U q)ᴴ *ᵥ v) j‖ ^ 4) ≤
        ((1 + (1 / (q : ℝ)) / τ) / 2) ^ 2 + τ :=
      min_l4_le_truncation_bound (U q) hU (div_nonneg zero_le_one hq_pos.le)
        (norm_U_le_inv_q q) v hv_unit hτ_pos
    -- Show `((1 + (1 / q) / τ) / 2)² + τ ≤ 1 - c²`
    let x : ℝ := (1 / (q : ℝ)) / τ
    have hx_nonneg : 0 ≤ x := div_nonneg (div_nonneg zero_le_one hq_pos.le) hτ_pos.le
    have hq_ge : 1 / (τ * m) ≤ (q : ℝ) := by
      have hceil : 1 / (τ * m) ≤ (Nat.ceil (1 / (τ * m)) : ℝ) := Nat.le_ceil _
      have hq' : (Nat.ceil (1 / (τ * m)) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _) hq)
      linarith
    have hx_le_m : x ≤ m := by
      have hqτ_pos : 0 < (q : ℝ) * τ := mul_pos hq_pos hτ_pos
      have hx_eq : x = 1 / ((q : ℝ) * τ) := by
        dsimp [x]
        rw [div_div]
      rw [hx_eq, div_le_iff₀ hqτ_pos]
      have h1 := (div_le_iff₀ (mul_pos hτ_pos hm_pos)).mp hq_ge
      nlinarith
    have hx_le_one : x ≤ 1 := le_trans hx_le_m (min_le_left _ _)
    have hx_le_half_δ : x ≤ δ / 2 := le_trans hx_le_m (min_le_right _ _)
    have hbound_le : ((1 + x) / 2) ^ 2 + τ ≤ 1 - c ^ 2 := by
      have hx_sq : x ^ 2 ≤ x := by nlinarith [hx_nonneg, hx_le_one]
      have hδ_eq : 1 / 4 + δ = 1 - c ^ 2 := by
        dsimp [δ]
        ring
      have hexp : ((1 + x) / 2) ^ 2 + τ = 1 / 4 + x / 2 + x ^ 2 / 4 + δ / 2 := by
        dsimp [τ]
        ring
      linarith
    have hD_sq : c ^ 2 ≤ D ^ 2 := by linarith
    change c ≤ D
    nlinarith [hc_pos, hD_nonneg, hD_sq]

end HelperCommonBasis
