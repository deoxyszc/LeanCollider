import IncidenceInvolution.BipartiteBottleneck
import IncidenceInvolution.CharTwoExtremal
import IncidenceInvolution.NoncommutativeDichotomy
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Full Classification of Involution Width for Semiprimary & Finite-Dimensional Algebras,
# Jacobson-Radical Invariance, and Exact Width `= 4` over `M₂(D)`

Pure-Mathlib formalization building incrementally on `HelperD005_1` (`D-005.1`),
`HelperD005_2` (`D-005.2`), and `HelperD005_3` (`D-005.3`):
1. **Universal Peirce-Block Sylvester Collapse** (`involution_width_le_of_algHom_pi_matrix`):
   over any infinite field `K` (arbitrary characteristic) and **any** `K`-algebra `A` (possibly
   infinite-dimensional and non-semiprimary), a unital `K`-algebra homomorphism
   `Φ : (∏ i : Fin r, M_{n_i}(K)) →ₐ[K] A` with all `n_i ≥ 2` collapses the involution width of
   every `U ∈ I₁(P, A)` to `≤ 6` (and `≤ 4` if all `n_i` are even).
2. **All-Characteristic Matrix-Unit Lifting Modulo Nil Ideals**
   (`exists_algHom_pi_matrix_of_isNilpotent_ker`): lifting a complete system of matrix units
   across any surjective `K`-algebra homomorphism with nilpotent kernel, bypassing
   Wedderburn–Malcev completely (zero characteristic or separability assumptions).
3. **Jacobson-Radical Invariance for Semiprimary Algebras & Complete Classification of All
   Finite-Dimensional Algebras** (`semiprimary_involution_width_tfae`,
   `finiteDim_algebra_involution_width_tfae`):
   - Over an infinite field `K`, for any semiprimary `K`-algebra `A` (possibly infinite-dimensional),
     uniformly bounded involution width of `A` is equivalent to that of `A ⧸ Ring.jacobson A`,
     to having no division-ring quotient `A →+* D`, and to uniform bound `≤ 6`.
   - Over an arbitrary field `K`, for any nontrivial finite-dimensional `K`-algebra `A`,
     uniformly bounded involution width holds iff `Infinite A ∧ ∀ D, IsEmpty (A →+* D)` iff
     `A ⧸ Ring.jacobson A` has uniformly bounded width iff the uniform bound is `≤ 6`.
4. **First Exact Non-Trivial Matrix-Ring Width `= 4`** (`matrix2_three_involutions_has_scalar`,
   `hasse_colorable_twelve_of_zeta_three_involutions_matrix2`,
   `not_isProdInvolutionsLe_three_zeta_zykov12_matrix2`,
   `exact_uniform_involution_width_eq_four`,
   `exact_uniform_involution_width_eq_four_of_algHom_and_hom`):
   for every division ring `D` with `(2 : D) ≠ 0`, `ζ ∈ I₁(P, M₂(D))` being a product of `3`
   involutions forces `HasseGraph P` to be `12`-colorable; hence on `ZykovPoset 12`, `ζ` is not a
   product of `≤ 3` involutions. Consequently, `M₂(D)` (with infinite center) and every algebra
   sandwiched between an even matrix product and `M₂(D)` (including non-semisimple `M₂(ℚ[ε]/(ε²))`
   and non-semiprimary `M₂(ℚ[X])`) has exact uniform involution width **`4`**.
-/

open Finset

namespace IncidenceAlgebra

universe u

/-- A ring `R` has uniformly bounded involution width if there exists a universal constant `C : ℕ`
such that for every finite poset `P` and every unit-diagonal element `U ∈ I₁(P, R)`, `U` is a
product of at most `C` involutions. -/
def UniformlyBoundedInvolutionWidth (R : Type u) [Ring R] : Prop :=
  ∃ C : ℕ, ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (U : IncidenceAlgebra R P), (∀ x : P, U x x = 1) → IsProdInvolutionsLe U C

/-- Uniform boundedness of involution width descends along any surjective ring homomorphism. -/
theorem uniformlyBoundedInvolutionWidth_of_surjective {R : Type u} {S : Type*}
    [Ring R] [Ring S] (f : R →+* S) (hf : Function.Surjective f)
    (hR : UniformlyBoundedInvolutionWidth R) :
    UniformlyBoundedInvolutionWidth S := by
  classical
  rcases hR with ⟨C, hC⟩
  refine ⟨C, fun P _ _ _ _ V hV ↦ ?_⟩
  let U : IncidenceAlgebra R P :=
    { toFun := fun x y ↦
        if x = y then 1 else if x ≤ y then Classical.choose (hf (V x y)) else 0
      eq_zero_of_not_le' := fun {a b} hab ↦ by
        have hne : a ≠ b := fun h ↦ hab (h ▸ le_rfl)
        simp [hne, hab] }
  have hU_diag : ∀ x : P, U x x = 1 := fun x ↦ by simp [U]
  have hmap : mapRingHom f U = V := by
    ext x y
    change f (U x y) = V x y
    dsimp only [U]
    by_cases hxy : x = y
    · subst hxy; simp [hV x]
    · by_cases hle : x ≤ y
      · simp [hxy, hle, Classical.choose_spec (hf (V x y))]
      · simp [hxy, hle, V.apply_eq_zero_of_not_le hle]
  have hle := isProdInvolutionsLe_map f (hC P U hU_diag)
  rwa [hmap] at hle

/-! ### 1. Universal Peirce-Block Sylvester Collapse -/

section PeirceSylvesterCollapse

private theorem exists_disjoint_five_tuples {K : Type*} [Field K] [Infinite K] [DecidableEq K]
    (p : ℕ) :
    ∃ (a b v : Fin p → K),
      (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ b i ≠ -1 ∧ a i ≠ (a i * b i)⁻¹ ∧ v i ≠ 0) ∧
      (∀ i j : Fin p, i ≠ j →
        Disjoint
          ({a i, b i, (a i * b i)⁻¹, v i, (v i)⁻¹} : Finset K)
          ({a j, b j, (a j * b j)⁻¹, v j, (v j)⁻¹} : Finset K)) := by
  classical
  induction p with
  | zero => exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ p ih =>
    rcases ih with ⟨a, b, v, hok, hdisj⟩
    let prev : Finset K :=
      Finset.univ.biUnion fun x : Fin p ↦ ({a x, b x, (a x * b x)⁻¹, v x, (v x)⁻¹} : Finset K)
    rcases Infinite.exists_notMem_finset (insert (0 : K) prev) with ⟨a₀, ha₀_not⟩
    have ha₀0 : a₀ ≠ 0 := fun h ↦ ha₀_not (h ▸ Finset.mem_insert_self _ _)
    have ha₀_prev : a₀ ∉ prev := fun h ↦ ha₀_not (Finset.mem_insert_of_mem h)
    let forb_b : Finset K :=
      ({0, -1, (a₀ * a₀)⁻¹} : Finset K) ∪ prev ∪ (prev.image fun s ↦ a₀⁻¹ * s⁻¹)
    rcases Infinite.exists_notMem_finset forb_b with ⟨b₀, hb₀_not⟩
    have hb₀0 : b₀ ≠ 0 := fun h ↦ hb₀_not (by simp [forb_b, h])
    have hb₀_neg1 : b₀ ≠ -1 := fun h ↦ hb₀_not (by simp [forb_b, h])
    have hb₀_prev : b₀ ∉ prev := fun h ↦ hb₀_not (by simp [forb_b, h])
    have ha₀_ne_c₀ : a₀ ≠ (a₀ * b₀)⁻¹ := by
      intro h
      apply hb₀_not
      have hb_eq : b₀ = (a₀ * a₀)⁻¹ := by
        have h1 : a₀ * (a₀ * b₀) = 1 := by
          calc a₀ * (a₀ * b₀) = (a₀ * b₀)⁻¹ * (a₀ * b₀) := by rw [← h]
            _ = 1 := inv_mul_cancel₀ (mul_ne_zero ha₀0 hb₀0)
        calc b₀ = (a₀ * a₀)⁻¹ * ((a₀ * a₀) * b₀) := by
              rw [inv_mul_cancel_left₀ (mul_ne_zero ha₀0 ha₀0)]
          _ = (a₀ * a₀)⁻¹ * (a₀ * (a₀ * b₀)) := by rw [mul_assoc]
          _ = (a₀ * a₀)⁻¹ * 1 := by rw [h1]
          _ = (a₀ * a₀)⁻¹ := mul_one _
      simp [forb_b, hb_eq]
    have hc₀_prev : (a₀ * b₀)⁻¹ ∉ prev := by
      intro hmem
      apply hb₀_not
      have hb_eq : b₀ = a₀⁻¹ * ((a₀ * b₀)⁻¹)⁻¹ := by
        rw [inv_inv, inv_mul_cancel_left₀ ha₀0]
      simp only [forb_b, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(a₀ * b₀)⁻¹, hmem, hb_eq.symm⟩
    let forb_v : Finset K := insert (0 : K) (prev ∪ prev.image Inv.inv)
    rcases Infinite.exists_notMem_finset forb_v with ⟨v₀, hv₀_not⟩
    have hv₀0 : v₀ ≠ 0 := fun h ↦ hv₀_not (by simp [forb_v, h])
    have hv₀_prev : v₀ ∉ prev := fun h ↦ hv₀_not (by simp [forb_v, h])
    have hv₀inv_prev : v₀⁻¹ ∉ prev := fun h ↦ hv₀_not (by
      simp only [forb_v, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr ⟨v₀⁻¹, h, inv_inv v₀⟩))
    refine ⟨Fin.cons a₀ a, Fin.cons b₀ b, Fin.cons v₀ v,
      Fin.cases ⟨ha₀0, hb₀0, hb₀_neg1, ha₀_ne_c₀, hv₀0⟩ hok, ?_⟩
    intro i j hij
    have hdisj_new : ∀ x : Fin p,
        Disjoint
          ({a₀, b₀, (a₀ * b₀)⁻¹, v₀, v₀⁻¹} : Finset K)
          ({a x, b x, (a x * b x)⁻¹, v x, (v x)⁻¹} : Finset K) := by
      intro x
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have hd_prev : d ∈ prev := Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hd2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd1
      rcases hd1 with rfl | rfl | rfl | rfl | rfl
      · exact ha₀_prev hd_prev
      · exact hb₀_prev hd_prev
      · exact hc₀_prev hd_prev
      · exact hv₀_prev hd_prev
      · exact hv₀inv_prev hd_prev
    revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ hdisj_new j') j
    · refine Fin.cases (fun _ ↦ (hdisj_new i').symm) (fun j' h ↦ ?_) j
      exact hdisj i' j' (fun heq ↦ h (congrArg Fin.succ heq))

/-- Explicit 2-involution factorization of an even diagonal matrix `diag(v, v⁻¹, ..., v, v⁻¹)`
over any field `K` of arbitrary characteristic. -/
private theorem exists_two_involution_diag_of_even {K : Type*} [Field K]
    {n : ℕ} (heven : Even n) {v : K} (hv : v ≠ 0) :
    ∃ A B : Matrix (Fin n) (Fin n) K,
      A ^ 2 = 1 ∧ B ^ 2 = 1 ∧
      A * B = Matrix.diagonal (fun p : Fin n ↦ if p.1 % 2 = 0 then v else v⁻¹) := by
  rcases heven with ⟨m, hm⟩
  have h2m : n = 2 * m := by omega
  subst h2m
  rcases exists_two_involution_diag_even (fun _ : Fin m ↦ v) (fun _ ↦ hv) with
    ⟨A, B, hA, hB, hAB⟩
  exact ⟨A, B, hA, hB, hAB⟩

/-- Explicit 3-involution factorization of a diagonal matrix in `M_n(K)` for any `n ≥ 2`
using entries from `{a, b, (a * b)⁻¹, v, v⁻¹}` (works in all characteristics). -/
private theorem exists_three_involution_diag_ge_two {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} (hn : 2 ≤ n) {a b v : K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ -1) (hac : a ≠ (a * b)⁻¹) (hv0 : v ≠ 0) :
    ∃ (d : Fin n → K) (A B C : Matrix (Fin n) (Fin n) K),
      (∀ p, d p ∈ ({a, b, (a * b)⁻¹, v, v⁻¹} : Finset K)) ∧
      A ^ 2 = 1 ∧ B ^ 2 = 1 ∧ C ^ 2 = 1 ∧
      A * B * C = Matrix.diagonal d := by
  by_cases heven : Even n
  · rcases exists_two_involution_diag_of_even heven hv0 with ⟨A, B, hA, hB, hAB⟩
    refine ⟨fun p ↦ if p.1 % 2 = 0 then v else v⁻¹, A, B, 1, ?_, hA, hB, by simp, by simpa using hAB⟩
    intro p; by_cases hp : p.1 % 2 = 0 <;> simp [hp]
  · obtain ⟨m, hm⟩ : ∃ m, n = 3 + 2 * m := by
      rcases Nat.even_or_odd n with h | ⟨k, hk⟩
      · exact (heven h).elim
      · exact ⟨k - 1, by omega⟩
    subst hm
    have ha_c : a ∈ Subring.center K := Subring.mem_center_iff.mpr fun x ↦ mul_comm x a
    have hb_c : b ∈ Subring.center K := Subring.mem_center_iff.mpr fun x ↦ mul_comm x b
    rcases exists_three_involution_diag_three ha_c hb_c ha0 hb0 hb1 hac with
      ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, hABC₁⟩
    rcases exists_two_involution_diag_even (fun _ : Fin m ↦ v) (fun _ ↦ hv0) with
      ⟨A₂, B₂, hA₂, hB₂, hAB₂⟩
    let eSum : Fin (3 + 2 * m) ≃ Fin 3 ⊕ Fin (2 * m) := finSumFinEquiv.symm
    let liftBlk : Matrix (Fin 3) (Fin 3) K → Matrix (Fin (2 * m)) (Fin (2 * m)) K →
        Matrix (Fin (3 + 2 * m)) (Fin (3 + 2 * m)) K :=
      fun M₁ M₂ ↦ Matrix.submatrix (Matrix.fromBlocks M₁ 0 0 M₂) eSum eSum
    have hmul_blk : ∀ M₁ N₁ M₂ N₂,
        liftBlk M₁ M₂ * liftBlk N₁ N₂ = liftBlk (M₁ * N₁) (M₂ * N₂) := by
      intro M₁ N₁ M₂ N₂
      dsimp only [liftBlk]
      rw [Matrix.submatrix_mul_equiv _ _ eSum eSum eSum, Matrix.fromBlocks_multiply]
      simp
    have hone_blk : liftBlk 1 1 = 1 := by
      dsimp only [liftBlk]
      rw [Matrix.fromBlocks_one]
      ext i j
      simp [Matrix.one_apply]
    let d : Fin (3 + 2 * m) → K := fun p ↦
      match eSum p with
      | Sum.inl i => (![a, b, (a * b)⁻¹] : Fin 3 → K) i
      | Sum.inr j => if j.1 % 2 = 0 then v else v⁻¹
    refine ⟨d, liftBlk A₁ A₂, liftBlk B₁ B₂, liftBlk C₁ 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      dsimp only [d]
      cases h : eSum p with
      | inl i => fin_cases i <;> simp
      | inr j => by_cases hj : j.1 % 2 = 0 <;> simp [hj]
    · rw [sq, hmul_blk, ← sq, ← sq, hA₁, hA₂, hone_blk]
    · rw [sq, hmul_blk, ← sq, ← sq, hB₁, hB₂, hone_blk]
    · rw [sq, hmul_blk, ← sq, hC₁, one_mul, hone_blk]
    · rw [hmul_blk, hmul_blk, hABC₁, hAB₂, mul_one]
      ext i j
      dsimp only [liftBlk, d]
      rw [Matrix.submatrix_apply, Matrix.diagonal_apply]
      cases hi : eSum i with
      | inl i' =>
        cases hj : eSum j with
        | inl j' =>
          have hij : i = j ↔ i' = j' := by
            constructor
            · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
            · intro h; subst h; exact eSum.injective (hi.trans hj.symm)
          simp [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, hij]
        | inr j' =>
          have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
          simp [Matrix.fromBlocks_apply₁₂, hij]
      | inr i' =>
        cases hj : eSum j with
        | inl j' =>
          have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
          simp [Matrix.fromBlocks_apply₂₁, hij]
        | inr j' =>
          have hij : i = j ↔ i' = j' := by
            constructor
            · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
            · intro h; subst h; exact eSum.injective (hi.trans hj.symm)
          simp [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, hij]

private def intervalCard {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] (x y : P) : ℕ :=
  (Finset.univ.filter fun w : P ↦ x ≤ w ∧ w ≤ y).card

private theorem intervalCard_lt_of_lt {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] {x w y : P} (hxw : x < w) (hwy : w ≤ y) :
    intervalCard w y < intervalCard x y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨le_trans (le_of_lt hxw) hz.1, hz.2⟩
  · intro heq
    have hx_mem : x ∈ Finset.univ.filter fun z : P ↦ x ≤ z ∧ z ≤ y := by
      simp [le_trans (le_of_lt hxw) hwy]
    rw [← heq] at hx_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem
    exact not_lt_of_ge hx_mem.1 hxw

private def peirceSylvesterAux {K A P ι : Type*} [Field K] [Ring A] [Algebra K A]
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    [Fintype ι]
    (lam : P → ι → K) (e : ι → A) (U : IncidenceAlgebra A P) : ℕ → P → P → A
  | 0, _, _ => 0
  | k + 1, x, y =>
    if x = y then 1
    else if x ≤ y then
      let D₀ : IncidenceAlgebra A P := diagonal (fun z ↦ ∑ α : ι, lam z α • e α)
      let R : A := -(∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y),
        (D₀ * U) x w * peirceSylvesterAux lam e U k w y)
      ∑ α : ι, ∑ β : ι, (lam x α - lam y β)⁻¹ • (e α * R * e β)
    else 0

private theorem peirceSylvesterAux_eq_of_le {K A P ι : Type*} [Field K] [Ring A] [Algebra K A]
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    [Fintype ι]
    (lam : P → ι → K) (e : ι → A) (U : IncidenceAlgebra A P) :
    ∀ k₁ k₂ x y, intervalCard x y ≤ k₁ → k₁ ≤ k₂ →
      peirceSylvesterAux lam e U k₁ x y = peirceSylvesterAux lam e U k₂ x y := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ x y hcard _
    have hnotle : ¬ x ≤ y := by
      intro hle
      have hpos : 0 < intervalCard x y :=
        Finset.card_pos.mpr ⟨x, by simp [hle]⟩
      omega
    have hne : x ≠ y := fun h ↦ hnotle (h ▸ le_rfl)
    cases k₂ with
    | zero => rfl
    | succ k₂ => simp [peirceSylvesterAux, hne, hnotle]
  | succ k₁ ih =>
    intro k₂ x y hcard hle
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      dsimp only [peirceSylvesterAux]
      by_cases hxy : x = y
      · simp [hxy]
      · by_cases hle_xy : x ≤ y
        · simp only [hxy, hle_xy, ↓reduceIte]
          congr 1; funext α; congr 1; funext β; congr 1; congr 1; congr 1; congr 1
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hlt : intervalCard w y < intervalCard x y :=
            intervalCard_lt_of_lt (lt_of_le_of_ne hw.1 hw.2.1) hw.2.2
          rw [ih k₂ w y (by omega) (by omega)]
        · simp [hxy, hle_xy]

/-- **3-Line Peirce-Block Sylvester Solver**: given complete orthogonal idempotents `e : ι → A`
and scalars `lam x α, lam y β ∈ K` with `lam x α ≠ lam y β` for all `α, β`, the explicit Peirce
sum `X = ∑ α β, (lam x α - lam y β)⁻¹ • (e α * R * e β)` solves `d_x * X - X * d_y = R`. -/
private theorem peirce_sylvester_solve {K A ι : Type*} [Field K] [Ring A] [Algebra K A]
    [Fintype ι] [DecidableEq ι]
    {e : ι → A} (he : CompleteOrthogonalIdempotents e)
    {lx ly : ι → K} (hdisj : ∀ α β, lx α ≠ ly β) (R : A) :
    let dx : A := ∑ α : ι, lx α • e α
    let dy : A := ∑ β : ι, ly β • e β
    let X : A := ∑ α : ι, ∑ β : ι, (lx α - ly β)⁻¹ • (e α * R * e β)
    dx * X - X * dy = R := by
  intro dx dy X
  have hortho : ∀ γ α : ι, e γ * e α = if γ = α then e α else 0 := by
    intro γ α
    by_cases h : γ = α
    · subst h; rw [if_pos rfl]; exact (he.idem γ).eq
    · rw [if_neg h]; exact he.ortho h
  have hdxX : dx * X = ∑ α : ι, ∑ β : ι, (lx α * (lx α - ly β)⁻¹) • (e α * R * e β) := by
    dsimp only [dx, X]
    rw [Finset.sum_mul]
    calc ∑ γ : ι, (lx γ • e γ) * ∑ α : ι, ∑ β : ι, (lx α - ly β)⁻¹ • (e α * R * e β)
        = ∑ γ : ι, ∑ α : ι, ∑ β : ι,
            (lx γ * (lx α - ly β)⁻¹) • ((e γ * e α) * R * e β) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          congr 1; simp only [mul_assoc]
      _ = ∑ γ : ι, ∑ β : ι, (lx γ * (lx γ - ly β)⁻¹) • (e γ * R * e β) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_eq_single γ]
          · simp [hortho γ γ]
          · intro α _ hαγ
            have h0 : e γ * e α = 0 := he.ortho (Ne.symm hαγ)
            simp [h0]
          · intro h; exact (h (Finset.mem_univ γ)).elim
  have hXdy : X * dy = ∑ α : ι, ∑ β : ι, ((lx α - ly β)⁻¹ * ly β) • (e α * R * e β) := by
    dsimp only [dy, X]
    rw [Finset.mul_sum]
    calc ∑ γ : ι, (∑ α : ι, ∑ β : ι, (lx α - ly β)⁻¹ • (e α * R * e β)) * (ly γ • e γ)
        = ∑ γ : ι, ∑ α : ι, ∑ β : ι,
            ((lx α - ly β)⁻¹ * ly γ) • (e α * R * (e β * e γ)) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
      _ = ∑ γ : ι, ∑ α : ι, ((lx α - ly γ)⁻¹ * ly γ) • (e α * R * e γ) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_eq_single γ]
          · simp [hortho γ γ]
          · intro β _ hβγ
            have h0 : e β * e γ = 0 := he.ortho hβγ
            simp [h0]
          · intro h; exact (h (Finset.mem_univ γ)).elim
      _ = ∑ α : ι, ∑ β : ι, ((lx α - ly β)⁻¹ * ly β) • (e α * R * e β) := Finset.sum_comm
  rw [hdxX, hXdy, ← Finset.sum_sub_distrib]
  have hstep : ∑ α : ι, (∑ β : ι, (lx α * (lx α - ly β)⁻¹) • (e α * R * e β) -
      ∑ β : ι, ((lx α - ly β)⁻¹ * ly β) • (e α * R * e β)) =
      ∑ α : ι, ∑ β : ι, e α * R * e β := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← sub_smul]
    have hcoeff : lx α * (lx α - ly β)⁻¹ - (lx α - ly β)⁻¹ * ly β = 1 := by
      rw [mul_comm (lx α - ly β)⁻¹ (ly β), ← sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hdisj α β))]
    rw [hcoeff, one_smul]
  rw [hstep]
  calc ∑ α : ι, ∑ β : ι, e α * R * e β
      = ∑ α : ι, e α * R * (∑ β : ι, e β) := by
        refine Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum ..).symm
    _ = (∑ α : ι, e α) * R * (∑ β : ι, e β) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = 1 * R * 1 := by rw [he.complete]
    _ = R := by simp

private theorem exists_peirce_sylvester_conjugation {K A P ι : Type*}
    [Field K] [Ring A] [Algebra K A]
    [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    [Fintype ι] [DecidableEq ι]
    {e : ι → A} (he : CompleteOrthogonalIdempotents e)
    (lam : P → ι → K) (hdisj : ∀ {x y : P}, x < y → ∀ α β, lam x α ≠ lam y β)
    (U : IncidenceAlgebra A P) (hU : ∀ x : P, U x x = 1) :
    let D₀ : IncidenceAlgebra A P := diagonal (fun z ↦ ∑ α : ι, lam z α • e α)
    ∃ T : IncidenceAlgebra A P, (∀ x : P, T x x = 1) ∧ D₀ * U * T = T * D₀ := by
  intro D₀
  let N := Fintype.card P + 1
  let T : IncidenceAlgebra A P :=
    { toFun := peirceSylvesterAux lam e U N
      eq_zero_of_not_le' := fun {x y} hle ↦ by
        have hne : x ≠ y := fun h ↦ hle (h ▸ le_rfl)
        simp [N, peirceSylvesterAux, hne, hle] }
  have hT_diag : ∀ x : P, T x x = 1 := fun x ↦ by simp [T, N, peirceSylvesterAux]
  refine ⟨T, hT_diag, ?_⟩
  ext x y
  rw [mul_apply, mul_diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp [D₀, diagonal_mul_apply, hU x, hT_diag x]
    · intro w _ hwx
      by_cases hxw : x ≤ w
      · have hwx' : ¬ w ≤ x := fun h ↦ hwx (le_antisymm h hxw)
        rw [T.apply_eq_zero_of_not_le hwx', mul_zero]
      · rw [(D₀ * U).apply_eq_zero_of_not_le hxw, zero_mul]
    · intro h; exact (h (Finset.mem_univ x)).elim
  · by_cases hle : x ≤ y
    · have hlt_xy : x < y := lt_of_le_of_ne hle hxy
      let S := insert x (Finset.univ.filter fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y)
      have hx_not_mem : x ∉ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y) := by simp
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_insert hx_not_mem]
        have hDUx : (D₀ * U) x x = ∑ α : ι, lam x α • e α := by
          simp [D₀, diagonal_mul_apply, hU x]
        rw [hDUx]
        let R : A := -(∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y),
          (D₀ * U) x w * T w y)
        have hTxy : T x y = ∑ α : ι, ∑ β : ι, (lam x α - lam y β)⁻¹ • (e α * R * e β) := by
          change peirceSylvesterAux lam e U (Fintype.card P + 1) x y = _
          dsimp only [peirceSylvesterAux]
          rw [if_neg hxy, if_pos hle]
          congr 1; funext α; congr 1; funext β; congr 1; congr 1; congr 1; congr 1
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hlt : intervalCard w y < intervalCard x y :=
            intervalCard_lt_of_lt (lt_of_le_of_ne hw.1 hw.2.1) hw.2.2
          have hcard_le : intervalCard x y ≤ Fintype.card P := Finset.card_le_univ _
          rw [peirceSylvesterAux_eq_of_le lam e U (Fintype.card P) (Fintype.card P + 1) w y
            (by omega) (Nat.le_succ _)]
        have hsol := peirce_sylvester_solve he (hdisj hlt_xy) R
        dsimp only at hsol
        rw [← hTxy] at hsol
        calc (∑ α : ι, lam x α • e α) * T x y +
              ∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y), (D₀ * U) x w * T w y
            = ((∑ α : ι, lam x α • e α) * T x y - T x y * ∑ β : ι, lam y β • e β) +
              T x y * (∑ β : ι, lam y β • e β) +
              ∑ w ∈ Finset.univ.filter (fun w : P ↦ x ≤ w ∧ x ≠ w ∧ w ≤ y), (D₀ * U) x w * T w y := by
              abel
          _ = R + T x y * (∑ β : ι, lam y β • e β) + (-R) := by rw [hsol]; simp [R]
          _ = T x y * (∑ β : ι, lam y β • e β) := by abel
      · intro w _ hw
        simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_and] at hw
        by_cases hxw : x ≤ w
        · have hne : x ≠ w := Ne.symm hw.1
          rw [T.apply_eq_zero_of_not_le (hw.2 hxw hne), mul_zero]
        · rw [(D₀ * U).apply_eq_zero_of_not_le hxw, zero_mul]
    · rw [T.apply_eq_zero_of_not_le hle, zero_mul]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hxw : x ≤ w
      · have hwy : ¬ w ≤ y := fun h ↦ hle (le_trans hxw h)
        rw [T.apply_eq_zero_of_not_le hwy, mul_zero]
      · rw [(D₀ * U).apply_eq_zero_of_not_le hxw, zero_mul]

/-- **Theorem 1 (Universal Peirce-Block Sylvester Collapse)**:
Let `K` be an infinite field (of arbitrary characteristic) and `A` be **any** unital `K`-algebra
(possibly infinite-dimensional and non-semiprimary). If there exists a unital `K`-algebra
homomorphism `Φ : (∏ i : Fin r, M_{n_i}(K)) →ₐ[K] A` with `2 ≤ n i` for every `i`, then for
every finite poset `P` and every unit-diagonal `U ∈ I₁(P, A)`:
- `U` is a product of at most `4` involutions if every `n i` is even;
- `U` is a product of at most `6` involutions in general. -/
theorem involution_width_le_of_algHom_pi_matrix
    {K A : Type*} [Field K] [Infinite K] [Ring A] [Algebra K A]
    {r : ℕ} {n : Fin r → ℕ} (hn : ∀ i, 2 ≤ n i)
    (Φ : (∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) K) →ₐ[K] A)
    {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (U : IncidenceAlgebra A P) (hU : ∀ x : P, U x x = 1) :
    IsProdInvolutionsLe U (if ∀ i, Even (n i) then 4 else 6) := by
  classical
  let ι := (i : Fin r) × Fin (n i)
  let e : ι → A := fun α ↦ Φ (Pi.single α.1 (Matrix.single α.2 α.2 1))
  have he : CompleteOrthogonalIdempotents e := by
    rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
    constructor
    · intro α β hne
      rcases α with ⟨i₁, p₁⟩; rcases β with ⟨i₂, p₂⟩
      dsimp only [e]
      rw [← map_mul]
      have h0 : Pi.single i₁ (Matrix.single p₁ p₁ (1 : K)) *
          Pi.single i₂ (Matrix.single p₂ p₂ (1 : K)) =
          (0 : ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) K) := by
        ext i p q
        by_cases h1 : i₁ = i
        · subst h1
          by_cases h2 : i₂ = i₁
          · subst h2
            have hp : p₁ ≠ p₂ := fun h ↦ hne (by subst h; rfl)
            simp only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply, Matrix.zero_apply,
              Matrix.mul_apply, Matrix.single]
            exact Finset.sum_eq_zero fun k _ ↦ by
              by_cases hk : p₁ = k
              · subst hk; simp [Ne.symm hp]
              · simp [hk]
          · simp [Ne.symm h2]
        · simp [Ne.symm h1]
      rw [h0, map_zero]
    · dsimp only [e]
      rw [← map_sum]
      have h1 : (∑ α : ι, Pi.single α.1 (Matrix.single α.2 α.2 (1 : K))) =
          (1 : ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) K) := by
        ext i p q
        rw [Finset.sum_apply, Matrix.sum_apply, Pi.one_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (⟨i, p⟩ : ι)]
        · simp [Pi.single_apply, Matrix.single]
        · intro α _ hne
          rcases α with ⟨i', p'⟩
          by_cases h1 : i' = i
          · subst h1
            have hp : p' ≠ p := fun h ↦ hne (by subst h; rfl)
            simp [Pi.single_apply, Matrix.single, hp]
          · simp [Ne.symm h1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, map_one]
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  rcases exists_disjoint_five_tuples (K := K) (Fintype.card P) with ⟨a, b, v, hok, hdisj5⟩
  have finish : ∀ (k : ℕ) (lam : P → ι → K),
      (∀ {x y : P}, x < y → ∀ α β, lam x α ≠ lam y β) →
      (∃ L : List (IncidenceAlgebra A P), L.length = k ∧ (∀ M ∈ L, M ^ 2 = 1) ∧
        diagonal (fun z ↦ ∑ α : ι, lam z α • e α) = L.prod) →
      IsProdInvolutionsLe U (2 * k) := by
    intro k lam hdisj ⟨L, hL_len, hL_inv, hD₀_eq⟩
    let D₀ : IncidenceAlgebra A P := diagonal (fun z ↦ ∑ α : ι, lam z α • e α)
    rcases exists_peirce_sylvester_conjugation he lam hdisj U hU with ⟨T, hT_diag, hconj⟩
    rcases exists_two_sided_inv_of_diag_one T hT_diag with ⟨Tinv, _, hTTinv, hTinvT⟩
    have hD₀_rev : L.reverse.prod * D₀ = 1 := by
      dsimp only [D₀]
      rw [hD₀_eq]
      clear hD₀_eq D₀ hconj hL_len
      induction L with
      | nil => simp
      | cons M t ih =>
        rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
          mul_assoc, ← mul_assoc M M, ← sq, hL_inv M List.mem_cons_self, one_mul]
        exact ih (fun N hN ↦ hL_inv N (List.mem_cons_of_mem _ hN))
    have hU_eq : U = (L.reverse ++ L.map (fun M ↦ T * M * Tinv)).prod := by
      have hconj_list : (L.map (fun M ↦ T * M * Tinv)).prod = T * L.prod * Tinv := by
        clear hD₀_eq D₀ hconj hD₀_rev hL_len hL_inv
        induction L with
        | nil => simp [hTTinv]
        | cons M t ih =>
          rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
          calc (T * M * Tinv) * (T * t.prod * Tinv)
              = T * M * (Tinv * T) * t.prod * Tinv := by simp only [mul_assoc]
            _ = T * (M * t.prod) * Tinv := by rw [hTinvT]; simp only [mul_one, mul_assoc]
      rw [List.prod_append, hconj_list, ← hD₀_eq]
      calc U = 1 * U * 1 := by simp
        _ = (L.reverse.prod * D₀) * U * (T * Tinv) := by rw [hD₀_rev, hTTinv]
        _ = L.reverse.prod * (D₀ * U * T) * Tinv := by simp only [mul_assoc]
        _ = L.reverse.prod * (T * D₀) * Tinv := by rw [hconj]
        _ = L.reverse.prod * (T * D₀ * Tinv) := by simp only [mul_assoc]
    refine ⟨2 * k, le_rfl, L.reverse ++ L.map (fun M ↦ T * M * Tinv), ?_, ?_, hU_eq⟩
    · simp [hL_len, two_mul]
    · intro M hM
      rw [List.mem_append] at hM
      rcases hM with hM | hM
      · exact hL_inv M (List.mem_reverse.mp hM)
      · rcases List.mem_map.mp hM with ⟨N, hN, rfl⟩
        calc (T * N * Tinv) ^ 2
            = T * N * (Tinv * T) * N * Tinv := by rw [sq]; simp only [mul_assoc]
          _ = T * (N ^ 2) * Tinv := by rw [hTinvT, sq]; simp only [mul_one, mul_assoc]
          _ = T * 1 * Tinv := by rw [hL_inv N hN]
          _ = 1 := by rw [mul_one, hTTinv]
  have hΦ_diag : ∀ (f : (i : Fin r) → Fin (n i) → K),
      Φ (fun i ↦ Matrix.diagonal (f i)) = ∑ α : ι, f α.1 α.2 • e α := by
    intro f
    have hmat : (fun i : Fin r ↦ Matrix.diagonal (f i)) =
        ∑ α : ι, f α.1 α.2 • Pi.single α.1 (Matrix.single α.2 α.2 (1 : K)) := by
      ext i p q
      rw [Finset.sum_apply, Matrix.sum_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (⟨i, p⟩ : ι)]
      · simp [Pi.single_apply, Matrix.single]
      · intro α _ hne
        rcases α with ⟨i', p'⟩
        by_cases h1 : i' = i
        · subst h1
          have hp : p' ≠ p := fun h ↦ hne (by subst h; rfl)
          simp [Pi.single_apply, Matrix.single, hp]
        · simp [Ne.symm h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hmat, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by rw [map_smul]
  split_ifs with heven_all
  · have hfac : ∀ (x : P) (i : Fin r),
        ∃ MA MB : Matrix (Fin (n i)) (Fin (n i)) K,
          MA ^ 2 = 1 ∧ MB ^ 2 = 1 ∧
          MA * MB = Matrix.diagonal (fun p : Fin (n i) ↦
            if p.1 % 2 = 0 then v (eP x) else (v (eP x))⁻¹) := fun x i ↦
      exists_two_involution_diag_of_even (heven_all i) (hok (eP x)).2.2.2.2
    choose MA MB hMA hMB hMAB using hfac
    let lam : P → ι → K := fun x α ↦ if α.2.1 % 2 = 0 then v (eP x) else (v (eP x))⁻¹
    have hdisj : ∀ {x y : P}, x < y → ∀ α β, lam x α ≠ lam y β := by
      intro x y hxy α β heq
      have hne : eP x ≠ eP y := fun h ↦ ne_of_lt hxy (eP.injective h)
      have h1 : lam x α ∈ ({a (eP x), b (eP x), (a (eP x) * b (eP x))⁻¹, v (eP x), (v (eP x))⁻¹} :
          Finset K) := by dsimp only [lam]; split_ifs <;> simp
      have h2 : lam y β ∈ ({a (eP y), b (eP y), (a (eP y) * b (eP y))⁻¹, v (eP y), (v (eP y))⁻¹} :
          Finset K) := by dsimp only [lam]; split_ifs <;> simp
      rw [← heq] at h2
      exact Finset.disjoint_left.mp (hdisj5 (eP x) (eP y) hne) h1 h2
    let D₁ : IncidenceAlgebra A P := diagonal (fun x ↦ Φ (fun i ↦ MA x i))
    let D₂ : IncidenceAlgebra A P := diagonal (fun x ↦ Φ (fun i ↦ MB x i))
    have hD₁_sq : D₁ ^ 2 = 1 := by
      ext x y
      rw [sq, diagonal_mul_apply, diagonal_apply, one_apply]
      split_ifs with hxy
      · subst hxy
        rw [← map_mul, ← sq]
        have h1 : (fun i : Fin r ↦ MA x i) ^ 2 = 1 := by
          ext i p q; simp [Pi.pow_apply, hMA x i]
        rw [h1, map_one]
      · simp
    have hD₂_sq : D₂ ^ 2 = 1 := by
      ext x y
      rw [sq, diagonal_mul_apply, diagonal_apply, one_apply]
      split_ifs with hxy
      · subst hxy
        rw [← map_mul, ← sq]
        have h1 : (fun i : Fin r ↦ MB x i) ^ 2 = 1 := by
          ext i p q; simp [Pi.pow_apply, hMB x i]
        rw [h1, map_one]
      · simp
    have hD₀_prod : diagonal (fun z ↦ ∑ α : ι, lam z α • e α) = [D₁, D₂].prod := by
      ext x y
      simp only [D₁, D₂, List.prod_cons, List.prod_nil, mul_one, diagonal_mul_apply, diagonal_apply]
      split_ifs with hxy
      · subst hxy
        rw [← map_mul, ← hΦ_diag (fun i p ↦ lam x ⟨i, p⟩)]
        congr 1; funext i; exact (hMAB x i).symm
      · simp
    exact finish 2 lam hdisj ⟨[D₁, D₂], rfl, by simp [hD₁_sq, hD₂_sq], hD₀_prod⟩
  · have hfac : ∀ (x : P) (i : Fin r),
        ∃ (d : Fin (n i) → K) (MA MB MC : Matrix (Fin (n i)) (Fin (n i)) K),
          (∀ p, d p ∈ ({a (eP x), b (eP x), (a (eP x) * b (eP x))⁻¹, v (eP x), (v (eP x))⁻¹} :
            Finset K)) ∧
          MA ^ 2 = 1 ∧ MB ^ 2 = 1 ∧ MC ^ 2 = 1 ∧
          MA * MB * MC = Matrix.diagonal d := fun x i ↦
      exists_three_involution_diag_ge_two (hn i)
        (hok (eP x)).1 (hok (eP x)).2.1 (hok (eP x)).2.2.1 (hok (eP x)).2.2.2.1 (hok (eP x)).2.2.2.2
    choose d MA MB MC hd_mem hMA hMB hMC hMABC using hfac
    let lam : P → ι → K := fun x α ↦ d x α.1 α.2
    have hdisj : ∀ {x y : P}, x < y → ∀ α β, lam x α ≠ lam y β := by
      intro x y hxy α β heq
      have hne : eP x ≠ eP y := fun h ↦ ne_of_lt hxy (eP.injective h)
      have h1 := hd_mem x α.1 α.2
      have h2 := hd_mem y β.1 β.2
      change lam x α ∈ _ at h1
      change lam y β ∈ _ at h2
      rw [← heq] at h2
      exact Finset.disjoint_left.mp (hdisj5 (eP x) (eP y) hne) h1 h2
    let D₁ : IncidenceAlgebra A P := diagonal (fun x ↦ Φ (fun i ↦ MA x i))
    let D₂ : IncidenceAlgebra A P := diagonal (fun x ↦ Φ (fun i ↦ MB x i))
    let D₃ : IncidenceAlgebra A P := diagonal (fun x ↦ Φ (fun i ↦ MC x i))
    have hD_sq : ∀ (M : P → ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) K),
        (∀ x i, M x i ^ 2 = 1) → (diagonal (fun x ↦ Φ (M x))) ^ 2 = 1 := by
      intro M hM
      ext x y
      rw [sq, diagonal_mul_apply, diagonal_apply, one_apply]
      split_ifs with hxy
      · subst hxy
        rw [← map_mul, ← sq]
        have h1 : M x ^ 2 = 1 := by ext i p q; simp [Pi.pow_apply, hM x i]
        rw [h1, map_one]
      · simp
    have hD₀_prod : diagonal (fun z ↦ ∑ α : ι, lam z α • e α) = [D₁, D₂, D₃].prod := by
      ext x y
      simp only [D₁, D₂, D₃, List.prod_cons, List.prod_nil, mul_one,
        diagonal_mul_apply, diagonal_apply]
      split_ifs with hxy
      · subst hxy
        rw [← map_mul, ← map_mul, ← mul_assoc, ← hΦ_diag (fun i p ↦ lam x ⟨i, p⟩)]
        congr 1; funext i; exact (hMABC x i).symm
      · simp
    exact finish 3 lam hdisj
      ⟨[D₁, D₂, D₃], rfl,
        by simp [D₁, D₂, D₃, hD_sq MA hMA, hD_sq MB hMB, hD_sq MC hMC], hD₀_prod⟩

end PeirceSylvesterCollapse

/-! ### 2. All-Characteristic Matrix-Unit Lifting Modulo Nil Ideals -/

section MatrixUnitLifting

/-- **Theorem 2 (All-Characteristic Matrix-Unit Lifting Modulo Nil Ideals)**:
Let `f : A →ₐ[K] B` be a surjective `K`-algebra homomorphism whose kernel consists of nilpotent
elements. If `B ≃+* ∏ i : Fin r, M_{n_i}(D_i)` (for arbitrary rings `D_i` and `n_i ≥ 1`), then
there exists a unital `K`-algebra homomorphism `Φ : (∏ i : Fin r, M_{n_i}(K)) →ₐ[K] A`.
This requires no Wedderburn–Malcev splitting, no separability, and no characteristic restriction. -/
theorem exists_algHom_pi_matrix_of_isNilpotent_ker
    {K A B : Type*} [CommRing K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (f : A →ₐ[K] B) (hf_surj : Function.Surjective f)
    (hf_nil : ∀ x ∈ RingHom.ker f.toRingHom, IsNilpotent x)
    {r : ℕ} {D : Fin r → Type*} [∀ i, Ring (D i)] {n : Fin r → ℕ} [∀ i, NeZero (n i)]
    (eB : B ≃+* ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) (D i)) :
    Nonempty ((∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) K) →ₐ[K] A) := by
  classical
  let ι := (i : Fin r) × Fin (n i)
  let barE : ι → B := fun α ↦ eB.symm (Pi.single α.1 (Matrix.single α.2 α.2 1))
  have hbarE : CompleteOrthogonalIdempotents barE := by
    rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
    constructor
    · intro α β hne
      rcases α with ⟨i₁, p₁⟩; rcases β with ⟨i₂, p₂⟩
      dsimp only [barE]
      rw [← map_mul]
      have h0 : Pi.single i₁ (Matrix.single p₁ p₁ (1 : D i₁)) *
          Pi.single i₂ (Matrix.single p₂ p₂ (1 : D i₂)) =
          (0 : ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) (D i)) := by
        ext i p q
        by_cases h1 : i₁ = i
        · subst h1
          by_cases h2 : i₂ = i₁
          · subst h2
            have hp : p₁ ≠ p₂ := fun h ↦ hne (by subst h; rfl)
            simp only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply, Matrix.zero_apply,
              Matrix.mul_apply, Matrix.single]
            exact Finset.sum_eq_zero fun k _ ↦ by
              by_cases hk : p₁ = k
              · subst hk; simp [Ne.symm hp]
              · simp [hk]
          · simp [Ne.symm h2]
        · simp [Ne.symm h1]
      rw [h0, map_zero]
    · dsimp only [barE]
      rw [← map_sum]
      have h1 : (∑ α : ι, Pi.single α.1 (Matrix.single α.2 α.2 (1 : D α.1))) =
          (1 : ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) (D i)) := by
        ext i p q
        rw [Finset.sum_apply, Matrix.sum_apply, Pi.one_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (⟨i, p⟩ : ι)]
        · simp [Pi.single_apply, Matrix.single]
        · intro α _ hne
          rcases α with ⟨i', p'⟩
          by_cases h1 : i' = i
          · subst h1
            have hp : p' ≠ p := fun h ↦ hne (by subst h; rfl)
            simp [Pi.single_apply, Matrix.single, hp]
          · simp [Ne.symm h1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, map_one]
  rcases CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker f.toRingHom hf_nil hbarE
      (fun α ↦ hf_surj (barE α)) with ⟨E, hE, hEf⟩
  have hEf_apply : ∀ α : ι, f (E α) = barE α := fun α ↦ congrFun hEf α
  have hstep : ∀ (i : Fin r) (p : Fin (n i)),
      ∃ (x y w : A),
        x = E ⟨i, 0⟩ * x * E ⟨i, p⟩ ∧
        y = E ⟨i, p⟩ * y * E ⟨i, 0⟩ ∧
        w = E ⟨i, 0⟩ * w * E ⟨i, 0⟩ ∧
        w * (x * y) = E ⟨i, 0⟩ ∧
        (x * y) * w = E ⟨i, 0⟩ ∧
        f (y * w * x) = barE ⟨i, p⟩ := by
    intro i p
    rcases hf_surj (eB.symm (Pi.single i (Matrix.single (0 : Fin (n i)) p 1))) with ⟨u, hu⟩
    rcases hf_surj (eB.symm (Pi.single i (Matrix.single p (0 : Fin (n i)) 1))) with ⟨v, hv⟩
    let E0 := E ⟨i, 0⟩
    let Ep := E ⟨i, p⟩
    have hE0_idem : E0 * E0 = E0 := hE.idem ⟨i, 0⟩
    have hEp_idem : Ep * Ep = Ep := hE.idem ⟨i, p⟩
    let x := E0 * u * Ep
    let y := Ep * v * E0
    let z := E0 - x * y
    have hfx : f x = eB.symm (Pi.single i (Matrix.single (0 : Fin (n i)) p 1)) := by
      dsimp only [x, E0, Ep]
      rw [map_mul, map_mul, hEf_apply, hEf_apply, hu]
      dsimp only [barE]
      rw [← map_mul, ← map_mul]
      congr 1; ext j a b
      by_cases hj : i = j
      · subst hj; simp [Pi.single_apply, Matrix.single_mul_single_same]
      · simp [Pi.single_apply, hj]
    have hfy : f y = eB.symm (Pi.single i (Matrix.single p (0 : Fin (n i)) 1)) := by
      dsimp only [y, E0, Ep]
      rw [map_mul, map_mul, hEf_apply, hEf_apply, hv]
      dsimp only [barE]
      rw [← map_mul, ← map_mul]
      congr 1; ext j a b
      by_cases hj : i = j
      · subst hj; simp [Pi.single_apply, Matrix.single_mul_single_same]
      · simp [Pi.single_apply, hj]
    have hfxy : f (x * y) = barE ⟨i, 0⟩ := by
      rw [map_mul, hfx, hfy]
      dsimp only [barE]
      rw [← map_mul]
      congr 1; ext j a b
      by_cases hj : i = j
      · subst hj; simp [Pi.single_apply, Matrix.single_mul_single_same]
      · simp [Pi.single_apply, hj]
    have hfz : f z = 0 := by
      dsimp only [z]
      rw [map_sub, hEf_apply, hfxy, sub_self]
    have hz_nil : IsNilpotent z := hf_nil z hfz
    rcases hz_nil with ⟨m, hm⟩
    have hzm1 : z ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
    have hE0_z : E0 * z = z := by
      dsimp only [z, x, y]
      rw [mul_sub, hE0_idem]
      simp only [← mul_assoc, hE0_idem]
    have hz_E0 : z * E0 = z := by
      dsimp only [z, x, y]
      rw [sub_mul, hE0_idem]
      simp only [mul_assoc, hE0_idem]
    have hE0_zpow : ∀ k : ℕ, E0 * z ^ (k + 1) = z ^ (k + 1) := fun k ↦ by
      rw [pow_succ', ← mul_assoc, hE0_z]
    have hzpow_E0 : ∀ k : ℕ, z ^ (k + 1) * E0 = z ^ (k + 1) := fun k ↦ by
      rw [pow_succ, mul_assoc, hz_E0]
    let w : A := E0 + ∑ k ∈ Finset.range m, z ^ (k + 1)
    have hE0_w : E0 * w = w := by
      dsimp only [w]
      rw [mul_add, hE0_idem, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hE0_zpow k
    have hw_E0 : w * E0 = w := by
      dsimp only [w]
      rw [add_mul, hE0_idem, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hzpow_E0 k
    have hxy_eq : x * y = E0 - z := by dsimp only [z]; abel
    have htele : w * (E0 - z) = E0 := by
      rw [mul_sub, hw_E0]
      dsimp only [w]
      rw [add_mul, hE0_z, Finset.sum_mul]
      have hshift : (∑ k ∈ Finset.range m, z ^ (k + 1) * z) =
          ∑ k ∈ Finset.range m, z ^ (k + 2) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← pow_succ]
      rw [hshift]
      have hsum_eq : ∀ k : ℕ, (∑ j ∈ Finset.range k, z ^ (j + 1)) -
          (z + ∑ j ∈ Finset.range k, z ^ (j + 2)) = -(z ^ (k + 1)) := by
        intro k
        induction k with
        | zero => simp
        | succ m' ihm =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          calc (∑ j ∈ Finset.range m', z ^ (j + 1)) + z ^ (m' + 1) -
                (z + ((∑ j ∈ Finset.range m', z ^ (j + 2)) + z ^ (m' + 2)))
              = ((∑ j ∈ Finset.range m', z ^ (j + 1)) -
                  (z + ∑ j ∈ Finset.range m', z ^ (j + 2))) + z ^ (m' + 1) - z ^ (m' + 2) := by
                abel
            _ = -z ^ (m' + 1) + z ^ (m' + 1) - z ^ (m' + 2) := by rw [ihm]
            _ = -z ^ (m' + 2) := by abel
      calc E0 + (∑ k ∈ Finset.range m, z ^ (k + 1)) - (z + ∑ k ∈ Finset.range m, z ^ (k + 2))
          = E0 + ((∑ k ∈ Finset.range m, z ^ (k + 1)) -
              (z + ∑ k ∈ Finset.range m, z ^ (k + 2))) := by abel
        _ = E0 + (-z ^ (m + 1)) := by rw [hsum_eq m]
        _ = E0 := by rw [hzm1]; simp
    have htele_r : (E0 - z) * w = E0 := by
      have hcomm_zw : z * w = w * z := by
        dsimp only [w]
        rw [mul_add, add_mul, hz_E0, hE0_z, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by rw [← pow_succ', ← pow_succ]
      rw [sub_mul, hE0_w, hcomm_zw]
      simpa [mul_sub, hw_E0] using htele
    have hfw : f w = barE ⟨i, 0⟩ := by
      dsimp only [w]
      rw [map_add, hEf_apply, map_sum]
      have h0 : (∑ k ∈ Finset.range m, f (z ^ (k + 1))) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [map_pow, hfz, zero_pow (Nat.succ_ne_zero k)]
      rw [h0, add_zero]
    refine ⟨x, y, w, ?_, ?_, ?_, by rw [hxy_eq]; exact htele, by rw [hxy_eq]; exact htele_r, ?_⟩
    · change x = E0 * x * Ep
      dsimp only [x]; simp only [mul_assoc, hEp_idem]; simp only [← mul_assoc, hE0_idem]
    · change y = Ep * y * E0
      dsimp only [y]; simp only [mul_assoc, hE0_idem]; simp only [← mul_assoc, hEp_idem]
    · change w = E0 * w * E0
      rw [hE0_w, hw_E0]
    · rw [map_mul, map_mul, hfy, hfw, hfx]
      dsimp only [barE]
      rw [← map_mul, ← map_mul]
      congr 1; ext j a b
      by_cases hj : i = j
      · subst hj; simp [Pi.single_apply, Matrix.single_mul_single_same]
      · simp [Pi.single_apply, hj]
  choose x y w hx_eq hy_eq hw_eq hwx hxyw hfywx using hstep
  let U : ∀ i : Fin r, Fin (n i) → Fin (n i) → A := fun i p q ↦ y i p * w i q * x i q
  have hU_mul_same : ∀ (i : Fin r) (p q r' s : Fin (n i)),
      U i p q * U i r' s = if q = r' then U i p s else 0 := by
    intro i p q r' s
    by_cases hqr : q = r'
    · subst hqr
      rw [if_pos rfl]
      dsimp only [U]
      calc (y i p * w i q * x i q) * (y i q * w i s * x i s)
          = y i p * (w i q * (x i q * y i q)) * w i s * x i s := by simp only [mul_assoc]
        _ = y i p * E ⟨i, 0⟩ * w i s * x i s := by rw [hwx i q]
        _ = y i p * (E ⟨i, 0⟩ * w i s) * x i s := by simp only [mul_assoc]
        _ = y i p * w i s * x i s := by
            have hE0w : E ⟨i, 0⟩ * w i s = w i s := by
              have hid : E ⟨i, 0⟩ * E ⟨i, 0⟩ = E ⟨i, 0⟩ := (hE.idem ⟨i, 0⟩).eq
              conv_lhs => rw [hw_eq i s]
              simp only [← mul_assoc, hid]
              exact (hw_eq i s).symm
            rw [hE0w]
    · rw [if_neg hqr]
      dsimp only [U]
      have hne : (⟨i, q⟩ : ι) ≠ ⟨i, r'⟩ := fun h ↦ hqr (by simpa using h)
      have hxy0 : x i q * y i r' = 0 := by
        rw [hx_eq i q, hy_eq i r']
        calc (E ⟨i, 0⟩ * x i q * E ⟨i, q⟩) * (E ⟨i, r'⟩ * y i r' * E ⟨i, 0⟩)
            = E ⟨i, 0⟩ * x i q * (E ⟨i, q⟩ * E ⟨i, r'⟩) * y i r' * E ⟨i, 0⟩ := by
              simp only [mul_assoc]
          _ = 0 := by rw [hE.ortho hne]; simp
      calc (y i p * w i q * x i q) * (y i r' * w i s * x i s)
          = y i p * w i q * (x i q * y i r') * w i s * x i s := by simp only [mul_assoc]
        _ = 0 := by rw [hxy0]; simp
  have hU_mul_diff : ∀ {i j : Fin r} (_ : i ≠ j) (p q : Fin (n i)) (r' s : Fin (n j)),
      U i p q * U j r' s = 0 := by
    intro i j hij p q r' s
    dsimp only [U]
    have hne : (⟨i, q⟩ : ι) ≠ ⟨j, r'⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    have hxy0 : x i q * y j r' = 0 := by
      rw [hx_eq i q, hy_eq j r']
      calc (E ⟨i, 0⟩ * x i q * E ⟨i, q⟩) * (E ⟨j, r'⟩ * y j r' * E ⟨j, 0⟩)
          = E ⟨i, 0⟩ * x i q * (E ⟨i, q⟩ * E ⟨j, r'⟩) * y j r' * E ⟨j, 0⟩ := by
            simp only [mul_assoc]
        _ = 0 := by rw [hE.ortho hne]; simp
    calc (y i p * w i q * x i q) * (y j r' * w j s * x j s)
        = y i p * w i q * (x i q * y j r') * w j s * x j s := by simp only [mul_assoc]
      _ = 0 := by rw [hxy0]; simp
  have hU_diag : ∀ (i : Fin r) (p : Fin (n i)), U i p p = E ⟨i, p⟩ := by
    intro i p
    have hidem : IsIdempotentElem (U i p p) := by
      change U i p p * U i p p = U i p p
      simpa using hU_mul_same i p p p p
    have hcomm : Commute (U i p p) (E ⟨i, p⟩) := by
      have hL : E ⟨i, p⟩ * U i p p = U i p p := by
        have hid : E ⟨i, p⟩ * E ⟨i, p⟩ = E ⟨i, p⟩ := (hE.idem ⟨i, p⟩).eq
        dsimp only [U]
        conv_lhs => rw [hy_eq i p]
        simp only [← mul_assoc, hid]
        rw [← hy_eq i p]
      have hR : U i p p * E ⟨i, p⟩ = U i p p := by
        have hid : E ⟨i, p⟩ * E ⟨i, p⟩ = E ⟨i, p⟩ := (hE.idem ⟨i, p⟩).eq
        dsimp only [U]
        conv_lhs => rw [hx_eq i p]
        simp only [mul_assoc, hid]
        rw [← mul_assoc (E ⟨i, 0⟩) (x i p) (E ⟨i, p⟩), ← hx_eq i p]
      change U i p p * E ⟨i, p⟩ = E ⟨i, p⟩ * U i p p
      rw [hR, hL]
    have hnil : IsNilpotent (U i p p - E ⟨i, p⟩) := by
      apply hf_nil
      change f (U i p p - E ⟨i, p⟩) = 0
      rw [map_sub, hfywx i p, hEf_apply, sub_self]
    exact eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute hidem (hE.idem ⟨i, p⟩) hnil hcomm
  refine ⟨{
    toFun := fun M ↦ ∑ i : Fin r, ∑ p : Fin (n i), ∑ q : Fin (n i), M i p q • U i p q
    map_one' := by
      have h1 : ∀ i : Fin r,
          (∑ p : Fin (n i), ∑ q : Fin (n i), (1 : Matrix (Fin (n i)) (Fin (n i)) K) p q • U i p q) =
          ∑ p : Fin (n i), E ⟨i, p⟩ := by
        intro i
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single p]
        · simp [Matrix.one_apply, hU_diag i p]
        · intro q _ hqp; simp [Matrix.one_apply, Ne.symm hqp]
        · intro h; exact (h (Finset.mem_univ p)).elim
      calc ∑ i : Fin r, ∑ p : Fin (n i), ∑ q : Fin (n i),
            (1 : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) K) i p q • U i p q
          = ∑ i : Fin r, ∑ p : Fin (n i), E ⟨i, p⟩ := Finset.sum_congr rfl fun i _ ↦ h1 i
        _ = ∑ α : ι, E α := (Fintype.sum_sigma E).symm
        _ = 1 := hE.complete
    map_mul' := fun M N ↦ by
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul]
        calc ∑ q : Fin (n i), (M i p q • U i p q) *
              (∑ r' : Fin (n i), ∑ s : Fin (n i), N i r' s • U i r' s)
            = ∑ q : Fin (n i), ∑ s : Fin (n i), (M i p q * N i q s) • U i p s := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_eq_single q]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
                  hU_mul_same, if_pos rfl]
              · intro r' _ hrq
                rw [Finset.mul_sum]
                refine Finset.sum_eq_zero fun s _ ↦ ?_
                rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
                  hU_mul_same, if_neg (Ne.symm hrq), smul_zero]
              · intro h; exact (h (Finset.mem_univ q)).elim
          _ = ∑ s : Fin (n i), ∑ q : Fin (n i), (M i p q * N i q s) • U i p s := Finset.sum_comm
          _ = ∑ s : Fin (n i), (M i * N i) p s • U i p s := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Matrix.mul_apply, Finset.sum_smul]
      · intro j _ hji
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          hU_mul_diff (Ne.symm hji), smul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    map_zero' := by simp
    map_add' := fun M N ↦ by
      simp only [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    commutes' := fun c ↦ by
      have h1 : (∑ i : Fin r, ∑ p : Fin (n i), ∑ q : Fin (n i),
          (1 : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) K) i p q • U i p q) = 1 := by
        have h1' : ∀ i : Fin r,
            (∑ p : Fin (n i), ∑ q : Fin (n i),
              (1 : Matrix (Fin (n i)) (Fin (n i)) K) p q • U i p q) =
            ∑ p : Fin (n i), E ⟨i, p⟩ := by
          intro i
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_eq_single p]
          · simp [Matrix.one_apply, hU_diag i p]
          · intro q _ hqp; simp [Matrix.one_apply, Ne.symm hqp]
          · intro h; exact (h (Finset.mem_univ p)).elim
        calc ∑ i : Fin r, ∑ p : Fin (n i), ∑ q : Fin (n i),
              (1 : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) K) i p q • U i p q
            = ∑ i : Fin r, ∑ p : Fin (n i), E ⟨i, p⟩ := Finset.sum_congr rfl fun i _ ↦ h1' i
          _ = ∑ α : ι, E α := (Fintype.sum_sigma E).symm
          _ = 1 := hE.complete
      calc ∑ i : Fin r, ∑ p : Fin (n i), ∑ q : Fin (n i),
            (algebraMap K (∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) K) c) i p q • U i p q
          = ∑ i : Fin r, ∑ p : Fin (n i), ∑ q : Fin (n i),
              c • ((1 : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) K) i p q • U i p q) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦
              Finset.sum_congr rfl fun q _ ↦ ?_
            rw [smul_smul]
            congr 1
            change (algebraMap K (Matrix (Fin (n i)) (Fin (n i)) K) c) p q =
              c * (1 : Matrix (Fin (n i)) (Fin (n i)) K) p q
            simp [Algebra.algebraMap_eq_smul_one]
        _ = c • ∑ i : Fin r, ∑ p : Fin (n i), ∑ q : Fin (n i),
              (1 : ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) K) i p q • U i p q := by
            simp only [Finset.smul_sum]
        _ = c • 1 := by rw [h1]
        _ = algebraMap K A c := (Algebra.algebraMap_eq_smul_one c).symm
  }⟩

end MatrixUnitLifting

/-! ### 3. Semiprimary Jacobson-Radical Invariance & Complete Finite-Dimensional Classification -/

section SemiprimaryClassification

private theorem nilpotent_of_mem_nilpotent_ideal {R : Type*} [Ring R] {I : Ideal R}
    (hI : IsNilpotent I) {x : R} (hx : x ∈ I) : IsNilpotent x := by
  rcases hI with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hxpow : x ^ m ∈ I ^ m := Ideal.pow_mem_pow hx m
  rw [hm] at hxpow
  exact Ideal.mem_bot.mp hxpow

/-- **Theorem 3A (Semiprimary Jacobson-Radical Invariance & 4-Way TFAE)**:
Over any infinite field `K` (of arbitrary characteristic), for any semiprimary `K`-algebra `A`
(possibly infinite-dimensional and non-semisimple), the following four conditions are equivalent:
1. `UniformlyBoundedInvolutionWidth A`
2. `UniformlyBoundedInvolutionWidth (A ⧸ Ring.jacobson A)` (Jacobson-radical invariance)
3. `∀ (D : Type u) [DivisionRing D], IsEmpty (A →+* D)` (no division-ring quotient)
4. Every unit-diagonal `U ∈ I₁(P, A)` over every finite poset `P` is a product of `≤ 6` involutions. -/
theorem semiprimary_involution_width_tfae
    (K : Type*) [Field K] [Infinite K]
    (A : Type u) [Ring A] [Algebra K A] [IsSemiprimaryRing A] :
    List.TFAE [
      UniformlyBoundedInvolutionWidth A,
      UniformlyBoundedInvolutionWidth (A ⧸ Ring.jacobson A),
      ∀ (D : Type u) [DivisionRing D], IsEmpty (A →+* D),
      ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (U : IncidenceAlgebra A P), (∀ x : P, U x x = 1) → IsProdInvolutionsLe U 6
    ] := by
  haveI : IsSemisimpleRing (A ⧸ Ring.jacobson A) := IsSemiprimaryRing.isSemisimpleRing
  have hnilJ : IsNilpotent (Ring.jacobson A) := IsSemiprimaryRing.isNilpotent
  tfae_have 4 → 1 := fun h4 ↦ ⟨6, h4⟩
  tfae_have 1 → 2 := fun h1 ↦
    uniformlyBoundedInvolutionWidth_of_surjective
      (Ideal.Quotient.mk (Ring.jacobson A)) Ideal.Quotient.mk_surjective h1
  tfae_have 2 → 3 := by
    rintro ⟨C, hC⟩ D _
    refine ⟨fun g ↦ ?_⟩
    have hker : Ring.jacobson A ≤ RingHom.ker g := by
      intro x hx
      have hnil : IsNilpotent (g x) := (nilpotent_of_mem_nilpotent_ideal hnilJ hx).map g
      exact hnil.eq_zero
    let gbar : (A ⧸ Ring.jacobson A) →+* D := Ideal.Quotient.lift (Ring.jacobson A) g hker
    have hU := hC (ZykovPoset (2 ^ C)) (zeta (A ⧸ Ring.jacobson A) (ZykovPoset (2 ^ C)))
      (fun x ↦ by simp)
    have hD := isProdInvolutionsLe_map gbar hU
    rw [mapRingHom_zeta] at hD
    exact involution_width_unbounded_divisionRing D C hD
  tfae_have 3 → 4 := by
    intro hnoD P _ _ _ _ U hU
    rcases IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A ⧸ Ring.jacobson A) with
      ⟨r, D, n, hD, hn_nz, ⟨eB⟩⟩
    letI : ∀ i, DivisionRing (D i) := hD
    letI : ∀ i, NeZero (n i) := hn_nz
    have hn2 : ∀ i : Fin r, 2 ≤ n i := by
      intro i
      by_contra hlt
      have hn1 : n i = 1 := by have := NeZero.ne (n i); omega
      let proj : (∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) (D j)) →+* D i :=
        { toFun := fun M ↦ M i ⟨0, by omega⟩ ⟨0, by omega⟩
          map_one' := by simp [Matrix.one_apply]
          map_mul' := fun M N ↦ by
            simp only [Pi.mul_apply, Matrix.mul_apply]
            have hsum : (∑ k : Fin (n i), M i ⟨0, by omega⟩ k * N i k ⟨0, by omega⟩) =
                M i ⟨0, by omega⟩ ⟨0, by omega⟩ * N i ⟨0, by omega⟩ ⟨0, by omega⟩ := by
              refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n i)) ?_ ?_
              · intro k _ hk; exfalso; apply hk; ext; omega
              · intro h; exact (h (Finset.mem_univ _)).elim
            exact hsum
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      let g : A →+* D i := proj.comp (eB.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson A)))
      exact (hnoD (D i)).false g
    let f : A →ₐ[K] (A ⧸ Ring.jacobson A) := Ideal.Quotient.mkₐ K (Ring.jacobson A)
    have hf_nil : ∀ x ∈ RingHom.ker f.toRingHom, IsNilpotent x := by
      intro x hx
      have hxJ : x ∈ Ring.jacobson A := Ideal.Quotient.eq_zero_iff_mem.mp hx
      exact nilpotent_of_mem_nilpotent_ideal hnilJ hxJ
    rcases exists_algHom_pi_matrix_of_isNilpotent_ker f Ideal.Quotient.mk_surjective hf_nil eB with
      ⟨Φ⟩
    have h := involution_width_le_of_algHom_pi_matrix hn2 Φ U hU
    by_cases heven : ∀ i, Even (n i)
    · rw [if_pos heven] at h
      rcases h with ⟨j, hj, hprod⟩
      exact ⟨j, le_trans hj (by decide), hprod⟩
    · rwa [if_neg heven] at h
  tfae_finish

/-- **Theorem 3B (Complete Classification for All Nontrivial Finite-Dimensional `K`-Algebras)**:
Over **any** field `K` (finite or infinite, arbitrary characteristic) and **any** nontrivial
finite-dimensional `K`-algebra `A` (no semisimplicity, separability, or Wedderburn–Malcev
splitting assumptions), the following four conditions are equivalent:
1. `UniformlyBoundedInvolutionWidth A`
2. `Infinite A ∧ ∀ (D : Type u) [DivisionRing D], IsEmpty (A →+* D)`
3. `UniformlyBoundedInvolutionWidth (A ⧸ Ring.jacobson A)`
4. Every unit-diagonal `U ∈ I₁(P, A)` over every finite poset `P` is a product of `≤ 6` involutions. -/
theorem finiteDim_algebra_involution_width_tfae
    (K : Type*) [Field K]
    (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A] [Nontrivial A] :
    List.TFAE [
      UniformlyBoundedInvolutionWidth A,
      Infinite A ∧ ∀ (D : Type u) [DivisionRing D], IsEmpty (A →+* D),
      UniformlyBoundedInvolutionWidth (A ⧸ Ring.jacobson A),
      ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (U : IncidenceAlgebra A P), (∀ x : P, U x x = 1) → IsProdInvolutionsLe U 6
    ] := by
  haveI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  haveI : IsSemiprimaryRing A := inferInstance
  rcases finite_or_infinite K with hFinK | hInfK
  · haveI : Finite A := Module.finite_of_finite K
    haveI : Finite (A ⧸ Ring.jacobson A) :=
      Finite.of_surjective (Ideal.Quotient.mk (Ring.jacobson A)) Ideal.Quotient.mk_surjective
    have h1_not_J : (1 : A) ∉ Ring.jacobson A := by
      intro h1
      have hnil : IsNilpotent (1 : A) :=
        nilpotent_of_mem_nilpotent_ideal IsSemiprimaryRing.isNilpotent h1
      rcases hnil with ⟨m, hm⟩
      rw [one_pow] at hm
      exact one_ne_zero hm
    haveI : Nontrivial (A ⧸ Ring.jacobson A) := by
      refine ⟨⟨Ideal.Quotient.mk (Ring.jacobson A) 1, Ideal.Quotient.mk (Ring.jacobson A) 0, ?_⟩⟩
      intro h
      exact h1_not_J (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hnot1 : ¬ UniformlyBoundedInvolutionWidth A := by
      rintro ⟨C, hC⟩
      rcases involution_width_unbounded_finite_ring A C with ⟨P, _, _, _, _, U, hU, hnot⟩
      exact hnot (hC P U hU)
    have hnot2 : ¬ (Infinite A ∧ ∀ (D : Type u) [DivisionRing D], IsEmpty (A →+* D)) :=
      fun h ↦ @not_finite A h.1 inferInstance
    have hnot3 : ¬ UniformlyBoundedInvolutionWidth (A ⧸ Ring.jacobson A) := by
      rintro ⟨C, hC⟩
      rcases involution_width_unbounded_finite_ring (A ⧸ Ring.jacobson A) C with
        ⟨P, _, _, _, _, U, hU, hnot⟩
      exact hnot (hC P U hU)
    have hnot4 : ¬ (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
        [DecidableRel (· ≤ · : P → P → Prop)]
        (U : IncidenceAlgebra A P), (∀ x : P, U x x = 1) → IsProdInvolutionsLe U 6) :=
      fun h ↦ hnot1 ⟨6, h⟩
    tfae_have 1 → 2 := fun h ↦ (hnot1 h).elim
    tfae_have 2 → 3 := fun h ↦ (hnot2 h).elim
    tfae_have 3 → 4 := fun h ↦ (hnot3 h).elim
    tfae_have 4 → 1 := fun h ↦ (hnot4 h).elim
    tfae_finish
  · have hInfA : Infinite A :=
      Infinite.of_injective (algebraMap K A) (RingHom.injective (algebraMap K A))
    have ht := semiprimary_involution_width_tfae K A
    have h13 : UniformlyBoundedInvolutionWidth A ↔
        ∀ (D : Type u) [DivisionRing D], IsEmpty (A →+* D) := ht.out 1 3
    tfae_have 1 ↔ 3 := ht.out 1 2
    tfae_have 1 ↔ 4 := ht.out 1 4
    tfae_have 1 ↔ 2 := by
      rw [h13]
      exact ⟨fun h ↦ ⟨hInfA, h⟩, fun h ↦ h.2⟩
    tfae_finish

end SemiprimaryClassification

/-! ### 4. First Exact Non-Trivial Matrix-Ring Width `= 4` (`char D ≠ 2`) -/

section MatrixTwoExactFour

private theorem sq_eq_one_iff_divisionRing {D : Type*} [DivisionRing D] {x : D} :
    x * x = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    have h0 : (x - 1) * (x + 1) = 0 := by
      calc (x - 1) * (x + 1) = x * x + x - x - 1 := by noncomm_ring
        _ = 1 - 1 := by rw [hx]; abel
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> simp

private theorem two_mul_eq_zero_iff_divisionRing {D : Type*} [DivisionRing D]
    (h2 : (2 : D) ≠ 0) {x : D} : 2 * x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left h2
  · intro h; rw [h, mul_zero]

private theorem exists_inv_of_two_by_two_col_indep {D : Type*} [DivisionRing D]
    (a b c d : D) (ha : a ≠ 0) (hδ : d - c * a⁻¹ * b ≠ 0) :
    let P : Matrix (Fin 2) (Fin 2) D := !![a, b; c, d]
    ∃ Q : Matrix (Fin 2) (Fin 2) D, Q * P = 1 ∧ P * Q = 1 := by
  intro P
  let δ := d - c * a⁻¹ * b
  let Q : Matrix (Fin 2) (Fin 2) D :=
    !![a⁻¹ + a⁻¹ * b * δ⁻¹ * c * a⁻¹, -(a⁻¹ * b * δ⁻¹); -(δ⁻¹ * c * a⁻¹), δ⁻¹]
  refine ⟨Q, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        ↓reduceIte, Fin.reduceEq]
    · calc (a⁻¹ + a⁻¹ * b * δ⁻¹ * c * a⁻¹) * a + -(a⁻¹ * b * δ⁻¹) * c
          = a⁻¹ * a + a⁻¹ * b * δ⁻¹ * c * (a⁻¹ * a) - a⁻¹ * b * δ⁻¹ * c := by noncomm_ring
        _ = 1 + a⁻¹ * b * δ⁻¹ * c - a⁻¹ * b * δ⁻¹ * c := by rw [inv_mul_cancel₀ ha, mul_one]
        _ = 1 := by abel
    · calc (a⁻¹ + a⁻¹ * b * δ⁻¹ * c * a⁻¹) * b + -(a⁻¹ * b * δ⁻¹) * d
          = a⁻¹ * b - a⁻¹ * b * δ⁻¹ * (d - c * a⁻¹ * b) := by noncomm_ring
        _ = a⁻¹ * b - a⁻¹ * b * (δ⁻¹ * δ) := by simp only [δ, mul_assoc]
        _ = a⁻¹ * b - a⁻¹ * b := by rw [inv_mul_cancel₀ hδ, mul_one]
        _ = 0 := sub_self _
    · calc -(δ⁻¹ * c * a⁻¹) * a + δ⁻¹ * c
          = -(δ⁻¹ * c * (a⁻¹ * a)) + δ⁻¹ * c := by noncomm_ring
        _ = -(δ⁻¹ * c) + δ⁻¹ * c := by rw [inv_mul_cancel₀ ha, mul_one]
        _ = 0 := neg_add_cancel _
    · calc -(δ⁻¹ * c * a⁻¹) * b + δ⁻¹ * d
          = δ⁻¹ * (d - c * a⁻¹ * b) := by noncomm_ring
        _ = δ⁻¹ * δ := rfl
        _ = 1 := inv_mul_cancel₀ hδ
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        ↓reduceIte, Fin.reduceEq]
    · calc a * (a⁻¹ + a⁻¹ * b * δ⁻¹ * c * a⁻¹) + b * -(δ⁻¹ * c * a⁻¹)
          = a * a⁻¹ + (a * a⁻¹) * b * δ⁻¹ * c * a⁻¹ - b * δ⁻¹ * c * a⁻¹ := by noncomm_ring
        _ = 1 + b * δ⁻¹ * c * a⁻¹ - b * δ⁻¹ * c * a⁻¹ := by rw [mul_inv_cancel₀ ha, one_mul]
        _ = 1 := by abel
    · calc a * -(a⁻¹ * b * δ⁻¹) + b * δ⁻¹
          = -(a * a⁻¹ * b * δ⁻¹) + b * δ⁻¹ := by noncomm_ring
        _ = -(b * δ⁻¹) + b * δ⁻¹ := by rw [mul_inv_cancel₀ ha, one_mul]
        _ = 0 := neg_add_cancel _
    · calc c * (a⁻¹ + a⁻¹ * b * δ⁻¹ * c * a⁻¹) + d * -(δ⁻¹ * c * a⁻¹)
          = c * a⁻¹ - (d - c * a⁻¹ * b) * δ⁻¹ * c * a⁻¹ := by noncomm_ring
        _ = c * a⁻¹ - (δ * δ⁻¹) * c * a⁻¹ := rfl
        _ = c * a⁻¹ - c * a⁻¹ := by rw [mul_inv_cancel₀ hδ, one_mul]
        _ = 0 := sub_self _
    · calc c * -(a⁻¹ * b * δ⁻¹) + d * δ⁻¹
          = (d - c * a⁻¹ * b) * δ⁻¹ := by noncomm_ring
        _ = δ * δ⁻¹ := rfl
        _ = 1 := mul_inv_cancel₀ hδ

/-- **Lemma 4.1 (Determinant-Free 3-Involution Scalar Dichotomy in `M₂(D)`)**:
For **any** division ring `D` (possibly noncommutative, e.g., `ℍ`) with `(2 : D) ≠ 0`, if
`R₁, R₂, R₃ ∈ M₂(D)` are involutions with `R₁ * R₂ * R₃ = 1`, then at least one `R_i` is `±1`. -/
theorem matrix2_three_involutions_has_scalar
    {D : Type*} [DivisionRing D] (h2 : (2 : D) ≠ 0)
    {R₁ R₂ R₃ : Matrix (Fin 2) (Fin 2) D}
    (h1 : R₁ ^ 2 = 1) (h2' : R₂ ^ 2 = 1) (h3 : R₃ ^ 2 = 1)
    (hprod : R₁ * R₂ * R₃ = 1) :
    (R₁ = 1 ∨ R₁ = -1) ∨ (R₂ = 1 ∨ R₂ = -1) ∨ (R₃ = 1 ∨ R₃ = -1) := by
  by_cases hR1 : R₁ = 1 ∨ R₁ = -1
  · exact Or.inl hR1
  push_neg at hR1
  have hRp_ne : R₁ + 1 ≠ 0 := fun h ↦ hR1.2 (eq_neg_of_add_eq_zero_left h)
  have hRm_ne : R₁ - 1 ≠ 0 := fun h ↦ hR1.1 (sub_eq_zero.mp h)
  have hex_p : ∃ j : Fin 2, (fun i ↦ (R₁ + 1) i j) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hRp_ne; ext i j; exact congrFun (hall j) i
  have hex_m : ∃ j : Fin 2, (fun i ↦ (R₁ - 1) i j) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hRm_ne; ext i j; exact congrFun (hall j) i
  rcases hex_p with ⟨jp, hvp_ne⟩
  rcases hex_m with ⟨jm, hvm_ne⟩
  let vp : Fin 2 → D := fun i ↦ (R₁ + 1) i jp
  let vm : Fin 2 → D := fun i ↦ (R₁ - 1) i jm
  have hR1_vp : R₁.mulVec vp = vp := by
    ext i
    have hmul : R₁ * (R₁ + 1) = R₁ + 1 := by
      rw [mul_add, ← sq, h1, mul_one, add_comm]
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) D ↦ M i jp) hmul
    simpa [Matrix.mulVec, Matrix.mul_apply, vp, dotProduct] using hij
  have hR1_vm : R₁.mulVec vm = -vm := by
    ext i
    have hmul : R₁ * (R₁ - 1) = -(R₁ - 1) := by
      rw [mul_sub, ← sq, h1, mul_one, neg_sub]
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) D ↦ M i jm) hmul
    simpa [Matrix.mulVec, Matrix.mul_apply, vm, dotProduct] using hij
  have hnot_prop : ∀ c : D, ¬ (∀ i : Fin 2, vm i = vp i * c) := by
    intro c hprop
    have h1' : R₁.mulVec vm = fun i ↦ vp i * c := by
      ext i
      calc (R₁.mulVec vm) i
          = ∑ k : Fin 2, R₁ i k * (vp k * c) := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [hprop k]
        _ = (∑ k : Fin 2, R₁ i k * vp k) * c := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
        _ = (R₁.mulVec vp) i * c := rfl
        _ = vp i * c := by rw [hR1_vp]
    have hneg : ∀ i : Fin 2, vm i = -vm i := fun i ↦ by
      have hi1 := congrFun h1' i
      have hi2 := congrFun hR1_vm i
      rw [← hprop i] at hi1
      exact hi1.symm.trans hi2
    apply hvm_ne
    ext i
    have h2v : (2 : D) * vm i = 0 := by
      calc (2 : D) * vm i = vm i + vm i := two_mul _
        _ = vm i + (-vm i) := congrArg (vm i + ·) (hneg i)
        _ = 0 := add_neg_cancel _
    exact (two_mul_eq_zero_iff_divisionRing h2).mp h2v
  let P : Matrix (Fin 2) (Fin 2) D := !![vp 0, vm 0; vp 1, vm 1]
  have hP_inv : ∃ Q : Matrix (Fin 2) (Fin 2) D, Q * P = 1 ∧ P * Q = 1 := by
    by_cases ha : vp 0 ≠ 0
    · have hδ : vm 1 - vp 1 * (vp 0)⁻¹ * vm 0 ≠ 0 := by
        intro h0
        apply hnot_prop ((vp 0)⁻¹ * vm 0)
        intro i; fin_cases i
        · simp [mul_inv_cancel_left₀ ha]
        · exact sub_eq_zero.mp (by simpa [mul_assoc] using h0)
      exact exists_inv_of_two_by_two_col_indep (vp 0) (vm 0) (vp 1) (vm 1) ha hδ
    · push_neg at ha
      have hc : vp 1 ≠ 0 := fun h1' ↦ hvp_ne (by ext i; fin_cases i <;> assumption)
      have hδ : vm 0 - vp 0 * (vp 1)⁻¹ * vm 1 ≠ 0 := by
        intro h0
        apply hnot_prop ((vp 1)⁻¹ * vm 1)
        intro i; fin_cases i
        · exact sub_eq_zero.mp (by simpa [mul_assoc] using h0)
        · simp [mul_inv_cancel_left₀ hc]
      let S : Matrix (Fin 2) (Fin 2) D := !![0, 1; 1, 0]
      have hSS : S * S = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
      have hSP : S * P = !![vp 1, vm 1; vp 0, vm 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, P, Matrix.mul_apply]
      rcases exists_inv_of_two_by_two_col_indep (vp 1) (vm 1) (vp 0) (vm 0) hc hδ with
        ⟨Q', hQ'L, hQ'R⟩
      refine ⟨Q' * S, ?_, ?_⟩
      · rw [mul_assoc, hSP, hQ'L]
      · calc P * (Q' * S) = (S * S) * P * Q' * S := by rw [hSS, one_mul, mul_assoc]
          _ = S * (S * P * Q') * S := by simp only [mul_assoc]
          _ = S * 1 * S := by rw [hSP, hQ'R]
          _ = 1 := by rw [mul_one, hSS]
  rcases hP_inv with ⟨Q, hQP, hPQ⟩
  let J : Matrix (Fin 2) (Fin 2) D := !![1, 0; 0, -1]
  have hR1P : R₁ * P = P * J := by
    ext i j
    fin_cases j
    · have hi := congrFun hR1_vp i
      fin_cases i <;> simpa [P, J, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
    · have hi := congrFun hR1_vm i
      fin_cases i <;> simpa [P, J, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  have hQR1P : Q * R₁ * P = J := by
    rw [mul_assoc, hR1P, ← mul_assoc, hQP, one_mul]
  let M : Matrix (Fin 2) (Fin 2) D := Q * R₂ * P
  have hM2 : M * M = 1 := by
    calc M * M = Q * R₂ * (P * Q) * R₂ * P := by simp only [M, mul_assoc]
      _ = Q * (R₂ ^ 2) * P := by rw [hPQ, sq]; simp only [mul_one, mul_assoc]
      _ = 1 := by rw [h2', mul_one, hQP]
  have hR3_eq : R₃ = R₂ * R₁ := by
    calc R₃ = 1 * R₃ := (one_mul _).symm
      _ = (R₂ * R₂) * R₃ := by rw [← sq, h2']
      _ = R₂ * (1 * R₂) * R₃ := by rw [one_mul]
      _ = R₂ * ((R₁ * R₁) * R₂) * R₃ := by rw [← sq, h1]
      _ = (R₂ * R₁) * (R₁ * R₂ * R₃) := by simp only [mul_assoc]
      _ = R₂ * R₁ := by rw [hprod, mul_one]
  have hMJ2 : (M * J) * (M * J) = 1 := by
    have hMJ_eq : M * J = Q * R₃ * P := by
      rw [hR3_eq, ← hQR1P]
      calc (Q * R₂ * P) * (Q * R₁ * P)
          = Q * R₂ * (P * Q) * R₁ * P := by simp only [mul_assoc]
        _ = Q * (R₂ * R₁) * P := by rw [hPQ]; simp only [mul_one, mul_assoc]
    rw [hMJ_eq]
    calc (Q * R₃ * P) * (Q * R₃ * P)
        = Q * R₃ * (P * Q) * R₃ * P := by simp only [mul_assoc]
      _ = Q * (R₃ ^ 2) * P := by rw [hPQ, sq]; simp only [mul_one, mul_assoc]
      _ = 1 := by rw [h3, mul_one, hQP]
  set p := M 0 0; set q := M 0 1; set r := M 1 0; set s := M 1 1
  have hM00 : p * p + q * r = 1 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) D ↦ X 0 0) hM2
    simpa [Matrix.mul_apply, Fin.sum_univ_two, p, q, r, s] using h
  have hM01 : p * q + q * s = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) D ↦ X 0 1) hM2
    simpa [Matrix.mul_apply, Fin.sum_univ_two, p, q, r, s] using h
  have hM10 : r * p + s * r = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) D ↦ X 1 0) hM2
    simpa [Matrix.mul_apply, Fin.sum_univ_two, p, q, r, s] using h
  have hM11 : r * q + s * s = 1 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) D ↦ X 1 1) hM2
    simpa [Matrix.mul_apply, Fin.sum_univ_two, p, q, r, s] using h
  have hMJ_val : M * J = !![p, -q; r, -s] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two, p, q, r, s]
  rw [hMJ_val] at hMJ2
  have hMJ00 : p * p - q * r = 1 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) D ↦ X 0 0) hMJ2
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using h
  have hMJ01 : -(p * q) + q * s = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) D ↦ X 0 1) hMJ2
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hMJ10 : r * p - s * r = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) D ↦ X 1 0) hMJ2
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using h
  have hMJ11 : -(r * q) + s * s = 1 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) D ↦ X 1 1) hMJ2
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hp2 : p * p = 1 := by
    have hsum : (2 : D) * (p * p - 1) = 0 := by
      calc (2 : D) * (p * p - 1)
          = (p * p - 1) + (p * p - 1) := two_mul _
        _ = (p * p + q * r - 1) + (p * p - q * r - 1) := by abel
        _ = (1 - 1) + (1 - 1) := by rw [hM00, hMJ00]
        _ = 0 := by simp
    exact sub_eq_zero.mp ((two_mul_eq_zero_iff_divisionRing h2).mp hsum)
  have hs2 : s * s = 1 := by
    have hsum : (2 : D) * (s * s - 1) = 0 := by
      calc (2 : D) * (s * s - 1)
          = (s * s - 1) + (s * s - 1) := two_mul _
        _ = (r * q + s * s - 1) + (-(r * q) + s * s - 1) := by abel
        _ = (1 - 1) + (1 - 1) := by rw [hM11, hMJ11]
        _ = 0 := by simp
    exact sub_eq_zero.mp ((two_mul_eq_zero_iff_divisionRing h2).mp hsum)
  have hps : p = 1 ∨ p = -1 := sq_eq_one_iff_divisionRing.mp hp2
  have hss : s = 1 ∨ s = -1 := sq_eq_one_iff_divisionRing.mp hs2
  have hR2_from_M : ∀ (ε : D), M = !![ε, 0; 0, ε] → (ε = 1 ∨ ε = -1) → R₂ = 1 ∨ R₂ = -1 := by
    intro ε hMε hε
    have hR2 : R₂ = P * M * Q := by
      calc R₂ = (P * Q) * R₂ * (P * Q) := by rw [hPQ, one_mul, mul_one]
        _ = P * M * Q := by simp only [M, mul_assoc]
    rcases hε with rfl | rfl
    · left; rw [hR2, hMε]; have h1' : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) D) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1', mul_one, hPQ]
    · right; rw [hR2, hMε]; have h1' : (!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) D) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1', mul_neg, mul_one, neg_mul, hPQ]
  have hR3_from_MJ : ∀ (ε : D), M * J = !![ε, 0; 0, ε] → (ε = 1 ∨ ε = -1) → R₃ = 1 ∨ R₃ = -1 := by
    intro ε hMJε hε
    have hR3 : R₃ = P * (M * J) * Q := by
      rw [hR3_eq, ← hQR1P]
      calc R₂ * R₁ = (P * Q) * R₂ * (P * Q) * R₁ * (P * Q) := by rw [hPQ, one_mul, mul_one, mul_one]
        _ = P * ((Q * R₂ * P) * (Q * R₁ * P)) * Q := by simp only [mul_assoc]
    rcases hε with rfl | rfl
    · left; rw [hR3, hMJε]; have h1' : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) D) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1', mul_one, hPQ]
    · right; rw [hR3, hMJε]; have h1' : (!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) D) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1', mul_neg, mul_one, neg_mul, hPQ]
  rcases hps with hp | hp <;> rcases hss with hs | hs
  · have hq0 : q = 0 := (two_mul_eq_zero_iff_divisionRing h2).mp (by
      rw [two_mul]; simpa [hp, hs] using hM01)
    have hr0 : r = 0 := (two_mul_eq_zero_iff_divisionRing h2).mp (by
      rw [two_mul]; simpa [hp, hs] using hM10)
    exact Or.inr (Or.inl (hR2_from_M 1 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hp, hs, hq0, hr0]) (Or.inl rfl)))
  · have hq0 : q = 0 := (two_mul_eq_zero_iff_divisionRing h2).mp (by
      have h : -(q + q) = 0 := by simpa [hp, hs, neg_add] using hMJ01
      rw [two_mul]; exact neg_eq_zero.mp h)
    have hr0 : r = 0 := (two_mul_eq_zero_iff_divisionRing h2).mp (by
      rw [two_mul]; simpa [hp, hs, sub_neg_eq_add] using hMJ10)
    exact Or.inr (Or.inr (hR3_from_MJ 1 (by
      rw [hMJ_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [hp, hs, hq0, hr0]) (Or.inl rfl)))
  · have hq0 : q = 0 := (two_mul_eq_zero_iff_divisionRing h2).mp (by
      rw [two_mul]; simpa [hp, hs] using hMJ01)
    have hr0 : r = 0 := (two_mul_eq_zero_iff_divisionRing h2).mp (by
      have h : -(r + r) = 0 := by simpa [hp, hs, sub_eq_add_neg, neg_add] using hMJ10
      rw [two_mul]; exact neg_eq_zero.mp h)
    exact Or.inr (Or.inr (hR3_from_MJ (-1) (by
      rw [hMJ_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [hp, hs, hq0, hr0]) (Or.inr rfl)))
  · have hq0 : q = 0 := (two_mul_eq_zero_iff_divisionRing h2).mp (by
      have h : -(q + q) = 0 := by simpa [hp, hs, neg_add] using hM01
      rw [two_mul]; exact neg_eq_zero.mp h)
    have hr0 : r = 0 := (two_mul_eq_zero_iff_divisionRing h2).mp (by
      have h : -(r + r) = 0 := by simpa [hp, hs, neg_add] using hM10
      rw [two_mul]; exact neg_eq_zero.mp h)
    exact Or.inr (Or.inl (hR2_from_M (-1) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hp, hs, hq0, hr0]) (Or.inr rfl)))

private theorem matrix2_two_mul_eq_zero {D : Type*} [DivisionRing D] (h2 : (2 : D) ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) D} (h : X + X = 0) : X = 0 := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) D ↦ M i j) h
  rw [Matrix.add_apply, Matrix.zero_apply, ← two_mul] at hij
  exact (two_mul_eq_zero_iff_divisionRing h2).mp hij

private lemma neg_of_three_involution_cov_step {R : Type*} [Ring R]
    {ε Bx By Cx Cy U V : R}
    (hε_comm : ∀ X : R, ε * X = X * ε) (hε_sq : ε * ε = 1)
    (hBx2 : Bx * Bx = 1)
    (hCx : Cx = ε * Bx) (hCy : Cy = ε * By)
    (hcovU : Bx * U + U * By = 0) (hcovV : Cx * V + V * Cy = 0)
    (h1 : Bx * (ε * V) + U * By = 1 ∨ Bx * U + (ε * V) * By = 1) :
    By = -Bx := by
  have hcovV' : Bx * (ε * V) + (ε * V) * By = 0 := by
    rw [hCx, hCy] at hcovV
    calc Bx * (ε * V) + (ε * V) * By
        = (Bx * ε) * V + ε * (V * By) := by simp only [mul_assoc]
      _ = (ε * Bx) * V + V * (ε * By) := by
          congr 1
          · rw [← hε_comm Bx]
          · rw [← mul_assoc, hε_comm V, mul_assoc]
      _ = 0 := hcovV
  have hmain : ∀ W : R, Bx * W = 1 → Bx * W + W * By = 0 → By = -Bx := by
    intro W hBW hanti
    have hW : W = Bx := by
      calc W = Bx * (Bx * W) := by rw [← mul_assoc, hBx2, one_mul]
        _ = Bx := by rw [hBW, mul_one]
    rw [hW, hBx2] at hanti
    have hBxBy : Bx * By = -1 := eq_neg_of_add_eq_zero_right hanti
    calc By = Bx * (Bx * By) := by rw [← mul_assoc, hBx2, one_mul]
      _ = Bx * (-1) := by rw [hBxBy]
      _ = -Bx := by simp
  rcases h1 with hL | hR
  · refine hmain (ε * V - U) ?_ ?_
    · have hU : U * By = -(Bx * U) := eq_neg_of_add_eq_zero_right hcovU
      calc Bx * (ε * V - U) = Bx * (ε * V) - Bx * U := mul_sub ..
        _ = Bx * (ε * V) + U * By := by rw [sub_eq_add_neg, ← hU]
        _ = 1 := hL
    · calc Bx * (ε * V - U) + (ε * V - U) * By
          = (Bx * (ε * V) + (ε * V) * By) - (Bx * U + U * By) := by noncomm_ring
        _ = 0 - 0 := by rw [hcovV', hcovU]
        _ = 0 := sub_self 0
  · refine hmain (U - ε * V) ?_ ?_
    · have hV : (ε * V) * By = -(Bx * (ε * V)) := eq_neg_of_add_eq_zero_right hcovV'
      calc Bx * (U - ε * V) = Bx * U - Bx * (ε * V) := mul_sub ..
        _ = Bx * U + (ε * V) * By := by rw [sub_eq_add_neg, ← hV]
        _ = 1 := hR
    · calc Bx * (U - ε * V) + (U - ε * V) * By
          = (Bx * U + U * By) - (Bx * (ε * V) + (ε * V) * By) := by noncomm_ring
        _ = 0 - 0 := by rw [hcovU, hcovV']
        _ = 0 := sub_self 0

/-- **Theorem 4A (Explicit 12-Coloring Obstruction for 3 Involutions over `M₂(D)`)**:
For any division ring `D` with `(2 : D) ≠ 0` and any finite poset `P`, if `ζ ∈ I₁(P, M₂(D))` is
a product of `3` involutions, then the Hasse graph of `P` is `12`-colorable. -/
theorem hasse_colorable_twelve_of_zeta_three_involutions_matrix2
    {D : Type*} [DivisionRing D] (h2 : (2 : D) ≠ 0)
    {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (h3 : IsProdInvolutions (zeta (Matrix (Fin 2) (Fin 2) D) P) 3) :
    (SimpleGraph.hasse P).Colorable 12 := by
  classical
  rcases h3 with ⟨L, hlen, hL_inv, hprod⟩
  rcases L with _ | ⟨A₀, _ | ⟨A₁, _ | ⟨A₂, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hA₀ : A₀ ^ 2 = 1 := hL_inv A₀ (by simp)
    have hA₁ : A₁ ^ 2 = 1 := hL_inv A₁ (by simp)
    have hA₂ : A₂ ^ 2 = 1 := hL_inv A₂ (by simp)
    have hZ : A₀ * A₁ * A₂ = zeta (Matrix (Fin 2) (Fin 2) D) P := by
      simpa [List.prod_cons, List.prod_nil, mul_assoc] using hprod.symm
    let A : Fin 3 → IncidenceAlgebra (Matrix (Fin 2) (Fin 2) D) P := ![A₀, A₁, A₂]
    have hA_sq : ∀ t : Fin 3, A t ^ 2 = 1 := fun t ↦ by fin_cases t <;> assumption
    have hA_diag_sq : ∀ (t : Fin 3) (x : P), A t x x * A t x x = 1 := fun t x ↦ by
      have h := congrArg (fun f : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) D) P ↦ f x x) (hA_sq t)
      rw [sq, mul_apply_diag, one_apply, if_pos rfl] at h
      exact h
    have hA_cov : ∀ (t : Fin 3) {x y : P}, x ⋖ y →
        A t x x * A t x y + A t x y * A t y y = 0 := fun t {x y} hxy ↦ by
      have h := congrArg (fun f : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) D) P ↦ f x y) (hA_sq t)
      rw [sq, mul_apply_covBy _ _ hxy, one_apply, if_neg hxy.ne] at h
      exact h
    have hdiag_prod : ∀ x : P, A₀ x x * A₁ x x * A₂ x x = 1 := fun x ↦ by
      have h := congrArg (fun f : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) D) P ↦ f x x) hZ
      rw [mul_apply_diag, mul_apply_diag, zeta_apply, if_pos le_rfl] at h
      exact h
    have hcov_prod : ∀ {x y : P}, x ⋖ y →
        A₀ x x * A₁ x x * A₂ x y + A₀ x x * A₁ x y * A₂ y y + A₀ x y * A₁ y y * A₂ y y = 1 := by
      intro x y hxy
      have h := congrArg (fun f : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) D) P ↦ f x y) hZ
      rw [mul_apply_covBy _ _ hxy, mul_apply_diag, mul_apply_covBy _ _ hxy,
        zeta_apply, if_pos hxy.le] at h
      simpa [add_mul, mul_assoc, add_assoc] using h
    have hpick : ∀ x : P, ∃ (i : Fin 3) (s : Bool),
        A i x x = if s then (1 : Matrix (Fin 2) (Fin 2) D) else -1 := by
      intro x
      have h := matrix2_three_involutions_has_scalar h2
        (by rw [sq]; exact hA_diag_sq 0 x)
        (by rw [sq]; exact hA_diag_sq 1 x)
        (by rw [sq]; exact hA_diag_sq 2 x)
        (hdiag_prod x)
      rcases h with (h0 | h0) | (h1 | h1) | (h2'' | h2'')
      · exact ⟨0, true, h0⟩
      · exact ⟨0, false, h0⟩
      · exact ⟨1, true, h1⟩
      · exact ⟨1, false, h1⟩
      · exact ⟨2, true, h2''⟩
      · exact ⟨2, false, h2''⟩
    choose idx sgn hidx using hpick
    let nextIdx : Fin 3 → Fin 3 := fun i ↦
      if i = 0 then 1 else if i = 1 then 2 else 0
    let pickSet : Set (Matrix (Fin 2) (Fin 2) D) → Matrix (Fin 2) (Fin 2) D := fun S ↦
      if h : S.Nonempty then h.some else 0
    let rep : Matrix (Fin 2) (Fin 2) D → Matrix (Fin 2) (Fin 2) D := fun X ↦ pickSet {X, -X}
    have hrep_neg : ∀ X : Matrix (Fin 2) (Fin 2) D, rep (-X) = rep X := by
      intro X
      have hset : ({-X, -(-X)} : Set (Matrix (Fin 2) (Fin 2) D)) = {X, -X} := by
        rw [neg_neg, Set.pair_comm]
      dsimp only [rep]
      rw [hset]
    let col : P → Fin 3 × Bool × Bool := fun x ↦
      (idx x, sgn x, decide (A (nextIdx (idx x)) x x = rep (A (nextIdx (idx x)) x x)))
    have hvalid : ∀ {x y : P}, x ⋖ y → col x ≠ col y := by
      intro x y hxy hcol
      have h1 : idx x = idx y := congrArg Prod.fst hcol
      have h2s : sgn x = sgn y := congrArg (fun c ↦ c.2.1) hcol
      have h3b : decide (A (nextIdx (idx x)) x x = rep (A (nextIdx (idx x)) x x)) =
          decide (A (nextIdx (idx y)) y y = rep (A (nextIdx (idx y)) y y)) :=
        congrArg (fun c ↦ c.2.2) hcol
      set i := idx x
      set s := sgn x
      have hi_x : A i x x = if s then (1 : Matrix (Fin 2) (Fin 2) D) else -1 := hidx x
      have hi_y : A i y y = if s then (1 : Matrix (Fin 2) (Fin 2) D) else -1 := by
        rw [h1, h2s]; exact hidx y
      let ε : Matrix (Fin 2) (Fin 2) D := if s then 1 else -1
      have hε_comm : ∀ X : Matrix (Fin 2) (Fin 2) D, ε * X = X * ε := fun X ↦ by
        dsimp only [ε]; split_ifs <;> simp
      have hε_sq : ε * ε = 1 := by dsimp only [ε]; split_ifs <;> simp
      have hAi_xy : A i x y = 0 := by
        have h := hA_cov i hxy
        rw [hi_x, hi_y] at h
        have h' : ε * (A i x y + A i x y) = 0 := by
          rw [mul_add]
          calc ε * A i x y + ε * A i x y = ε * A i x y + A i x y * ε := by rw [hε_comm]
            _ = 0 := h
        have h'' : A i x y + A i x y = 0 := by
          calc A i x y + A i x y = ε * (ε * (A i x y + A i x y)) := by
                rw [← mul_assoc, hε_sq, one_mul]
            _ = 0 := by rw [h', mul_zero]
        exact matrix2_two_mul_eq_zero h2 h''
      set Bx := A (nextIdx i) x x
      set By := A (nextIdx i) y y
      have hBx2 : Bx * Bx = 1 := hA_diag_sq (nextIdx i) x
      have hBy_neg : By = -Bx := by
        have hBy2 : By * By = 1 := hA_diag_sq (nextIdx i) y
        have hεB_sq : ∀ B : Matrix (Fin 2) (Fin 2) D, B * B = 1 → (ε * B) * (ε * B) = 1 := by
          intro B hB
          calc (ε * B) * (ε * B) = (ε * ε) * (B * B) := by
                rw [mul_assoc ε, ← mul_assoc B, ← hε_comm B, mul_assoc ε, ← mul_assoc ε]
            _ = 1 := by rw [hε_sq, hB, mul_one]
        have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
          have : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
          exact this i
        rcases hi_cases with hi0 | hi1 | hi2
        · have hA0x : A₀ x x = ε := by simpa [A, hi0] using hi_x
          have hA0y : A₀ y y = ε := by simpa [A, hi0] using hi_y
          have hA0xy : A₀ x y = 0 := by simpa [A, hi0] using hAi_xy
          have hBx_eq : A₁ x x = Bx := by simp [Bx, nextIdx, hi0, A]
          have hBy_eq : A₁ y y = By := by simp [By, nextIdx, hi0, A]
          have hCx : A₂ x x = ε * Bx := by
            have h := hdiag_prod x; rw [hA0x, hBx_eq] at h
            calc A₂ x x = ((ε * Bx) * (ε * Bx)) * A₂ x x := by rw [hεB_sq Bx hBx2, one_mul]
              _ = (ε * Bx) * (ε * Bx * A₂ x x) := by rw [mul_assoc]
              _ = ε * Bx := by rw [h, mul_one]
          have hCy : A₂ y y = ε * By := by
            have h := hdiag_prod y; rw [hA0y, hBy_eq] at h
            calc A₂ y y = ((ε * By) * (ε * By)) * A₂ y y := by rw [hεB_sq By hBy2, one_mul]
              _ = (ε * By) * (ε * By * A₂ y y) := by rw [mul_assoc]
              _ = ε * By := by rw [h, mul_one]
          refine neg_of_three_involution_cov_step hε_comm hε_sq hBx2 hCx hCy
            (by simpa [A, hBx_eq, hBy_eq] using hA_cov 1 hxy)
            (by simpa [A] using hA_cov 2 hxy) (Or.inl ?_)
          have h := hcov_prod hxy
          rw [hA0x, hA0xy, hBx_eq, hCy, zero_mul, zero_mul, add_zero] at h
          calc Bx * (ε * A₂ x y) + A₁ x y * By
              = ε * Bx * A₂ x y + ε * A₁ x y * (ε * By) := by
                congr 1
                · rw [← mul_assoc, ← hε_comm Bx]
                · rw [hε_comm (A₁ x y), mul_assoc, ← mul_assoc ε, hε_sq, one_mul]
            _ = 1 := h
        · have hA1x : A₁ x x = ε := by simpa [A, hi1] using hi_x
          have hA1y : A₁ y y = ε := by simpa [A, hi1] using hi_y
          have hA1xy : A₁ x y = 0 := by simpa [A, hi1] using hAi_xy
          have hBx_eq : A₂ x x = Bx := by simp [Bx, nextIdx, hi1, A]
          have hBy_eq : A₂ y y = By := by simp [By, nextIdx, hi1, A]
          have hCx : A₀ x x = ε * Bx := by
            have h := hdiag_prod x; rw [hA1x, hBx_eq] at h
            calc A₀ x x = A₀ x x * ((ε * Bx) * (ε * Bx)) := by rw [hεB_sq Bx hBx2, mul_one]
              _ = (A₀ x x * ε * Bx) * (ε * Bx) := by simp only [mul_assoc]
              _ = ε * Bx := by rw [h, one_mul]
          have hCy : A₀ y y = ε * By := by
            have h := hdiag_prod y; rw [hA1y, hBy_eq] at h
            calc A₀ y y = A₀ y y * ((ε * By) * (ε * By)) := by rw [hεB_sq By hBy2, mul_one]
              _ = (A₀ y y * ε * By) * (ε * By) := by simp only [mul_assoc]
              _ = ε * By := by rw [h, one_mul]
          refine neg_of_three_involution_cov_step hε_comm hε_sq hBx2 hCx hCy
            (by simpa [A, hBx_eq, hBy_eq] using hA_cov 2 hxy)
            (by simpa [A] using hA_cov 0 hxy) (Or.inr ?_)
          have h := hcov_prod hxy
          rw [hA1x, hA1y, hA1xy, hCx, hBy_eq, mul_zero, zero_mul, add_zero] at h
          calc Bx * A₂ x y + (ε * A₀ x y) * By
              = (ε * Bx) * ε * A₂ x y + A₀ x y * ε * By := by
                congr 1
                · rw [mul_assoc ε, ← hε_comm Bx, ← mul_assoc ε, hε_sq, one_mul]
                · rw [hε_comm (A₀ x y)]
            _ = 1 := h
        · have hA2x : A₂ x x = ε := by simpa [A, hi2] using hi_x
          have hA2y : A₂ y y = ε := by simpa [A, hi2] using hi_y
          have hA2xy : A₂ x y = 0 := by simpa [A, hi2] using hAi_xy
          have hBx_eq : A₀ x x = Bx := by simp [Bx, nextIdx, hi2, A]
          have hBy_eq : A₀ y y = By := by simp [By, nextIdx, hi2, A]
          have hCx : A₁ x x = ε * Bx := by
            have h := hdiag_prod x; rw [hA2x, hBx_eq] at h
            have h' : Bx * (A₁ x x * ε) = 1 := by simpa [mul_assoc] using h
            have h'' : A₁ x x * ε = Bx := by
              calc A₁ x x * ε = Bx * (Bx * (A₁ x x * ε)) := by rw [← mul_assoc, hBx2, one_mul]
                _ = Bx := by rw [h', mul_one]
            calc A₁ x x = (A₁ x x * ε) * ε := by rw [mul_assoc, hε_sq, mul_one]
              _ = Bx * ε := by rw [h'']
              _ = ε * Bx := (hε_comm Bx).symm
          have hCy : A₁ y y = ε * By := by
            have h := hdiag_prod y; rw [hA2y, hBy_eq] at h
            have h' : By * (A₁ y y * ε) = 1 := by simpa [mul_assoc] using h
            have h'' : A₁ y y * ε = By := by
              calc A₁ y y * ε = By * (By * (A₁ y y * ε)) := by rw [← mul_assoc, hBy2, one_mul]
                _ = By := by rw [h', mul_one]
            calc A₁ y y = (A₁ y y * ε) * ε := by rw [mul_assoc, hε_sq, mul_one]
              _ = By * ε := by rw [h'']
              _ = ε * By := (hε_comm By).symm
          refine neg_of_three_involution_cov_step hε_comm hε_sq hBx2 hCx hCy
            (by simpa [A, hBx_eq, hBy_eq] using hA_cov 0 hxy)
            (by simpa [A] using hA_cov 1 hxy) (Or.inl ?_)
          have h := hcov_prod hxy
          rw [hA2y, hA2xy, hBx_eq, hCy, mul_zero, zero_add] at h
          calc Bx * (ε * A₁ x y) + A₀ x y * By
              = Bx * A₁ x y * ε + A₀ x y * (ε * By) * ε := by
                congr 1
                · rw [hε_comm (A₁ x y), ← mul_assoc]
                · rw [mul_assoc (A₀ x y), mul_assoc ε, ← hε_comm By, ← mul_assoc ε, hε_sq, one_mul]
            _ = 1 := h
      have hBx_ne_neg : Bx ≠ -Bx := by
        intro heq
        have h0 : Bx + Bx = 0 := by
          calc Bx + Bx = Bx + (-Bx) := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel _
        have hBx0 : Bx = 0 := matrix2_two_mul_eq_zero h2 h0
        rw [hBx0, mul_zero] at hBx2
        exact zero_ne_one hBx2
      have hrep_eq : rep By = rep Bx := by rw [hBy_neg, hrep_neg]
      have hrep_mem : rep Bx ∈ ({Bx, -Bx} : Set (Matrix (Fin 2) (Fin 2) D)) := by
        have hne : ({Bx, -Bx} : Set (Matrix (Fin 2) (Fin 2) D)).Nonempty := ⟨Bx, by simp⟩
        dsimp only [rep, pickSet]
        rw [dif_pos hne]
        exact hne.some_mem
      rw [← h1] at h3b
      change decide (Bx = rep Bx) = decide (By = rep By) at h3b
      rw [hrep_eq, hBy_neg] at h3b
      rcases hrep_mem with hrep1 | hrep2
      · rw [hrep1] at h3b
        simp [hBx_ne_neg.symm] at h3b
      · rw [hrep2] at h3b
        simp [hBx_ne_neg] at h3b
    have hcard : Fintype.card (Fin 3 × Bool × Bool) = 12 := by decide
    rw [← hcard]
    refine ⟨SimpleGraph.Coloring.mk (fun x ↦ Fintype.equivFin _ (col x)) fun {x y} hadj heq ↦ ?_⟩
    have hcol_eq : col x = col y := (Fintype.equivFin _).injective heq
    rcases hadj with hxy | hyx
    · exact hvalid hxy hcol_eq
    · exact hvalid hyx hcol_eq.symm
  · simp at hlen

/-- **Corollary 4B (Strict Lower Bound `> 3` on `ZykovPoset 12`)**:
For every division ring `D` with `(2 : D) ≠ 0`, `ζ ∈ I₁(ZykovPoset 12, M₂(D))` is NOT a product
of at most `3` involutions. -/
theorem not_isProdInvolutionsLe_three_zeta_zykov12_matrix2
    (D : Type*) [DivisionRing D] (h2 : (2 : D) ≠ 0) :
    ¬ IsProdInvolutionsLe (zeta (Matrix (Fin 2) (Fin 2) D) (ZykovPoset 12)) 3 := by
  rintro ⟨m, hm3, ⟨L, rfl, hL, hprod⟩⟩
  have h3 : IsProdInvolutions (zeta (Matrix (Fin 2) (Fin 2) D) (ZykovPoset 12)) 3 := by
    refine ⟨L ++ List.replicate (3 - L.length) 1, by simp; omega, ?_, ?_⟩
    · intro A hA
      rw [List.mem_append] at hA
      rcases hA with hA | hA
      · exact hL A hA
      · rw [List.eq_of_mem_replicate hA]; simp
    · rw [List.prod_append, List.prod_replicate, one_pow, mul_one]; exact hprod
  exact ZykovPoset.hasse_not_colorable 12
    (hasse_colorable_twelve_of_zeta_three_involutions_matrix2 h2 h3)

/-- **Theorem 4C (Exact Uniform Involution Width `= 4` for `M₂(D)`)**:
For every division ring `D` with `(2 : D) ≠ 0` and infinite center (including `ℚ`, `ℝ`, `ℂ`, and
noncommutative division rings such as Hamilton's quaternions `ℍ`), the uniform involution width
of `I₁(P, M₂(D))` over all finite posets `P` is **precisely `4`**:
- every unit-diagonal `U ∈ I₁(P, M₂(D))` is a product of `≤ 4` involutions;
- `ζ ∈ I₁(ZykovPoset 12, M₂(D))` is not a product of `≤ 3` involutions. -/
theorem exact_uniform_involution_width_eq_four
    (D : Type*) [DivisionRing D] (h2 : (2 : D) ≠ 0) (hinf : Infinite (Subring.center D)) :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (U : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) D) P),
      (∀ x : P, U x x = 1) → IsProdInvolutionsLe U 4) ∧
    ¬ IsProdInvolutionsLe (zeta (Matrix (Fin 2) (Fin 2) D) (ZykovPoset 12)) 3 := by
  refine ⟨fun P _ _ _ _ U hU ↦ ?_, not_isProdInvolutionsLe_three_zeta_zykov12_matrix2 D h2⟩
  simpa using matrix_involution_width_le_six hinf (by decide : 2 ≤ 2) U hU

/-- **Theorem 4D (Exact Uniform Width `= 4` for Sandwiched Algebras — Non-Semisimple & Non-Semiprimary)**:
Let `K` be an infinite field and `A` be any `K`-algebra admitting:
- a unital `K`-algebra homomorphism `Φ : (∏ i : Fin r, M_{n_i}(K)) →ₐ[K] A` with all `n_i ≥ 2` even;
- any unital ring homomorphism `π : A →+* M₂(D)` to a `2 × 2` matrix ring over a division ring `D`
  with `(2 : D) ≠ 0` (`π` need not be surjective).
Then the uniform involution width of `I₁(P, A)` is **precisely `4`**. -/
theorem exact_uniform_involution_width_eq_four_of_algHom_and_hom
    {K A D : Type*} [Field K] [Infinite K] [Ring A] [Algebra K A]
    [DivisionRing D] (h2 : (2 : D) ≠ 0)
    {r : ℕ} {n : Fin r → ℕ} (hn : ∀ i, 2 ≤ n i) (heven : ∀ i, Even (n i))
    (Φ : (∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) K) →ₐ[K] A)
    (π : A →+* Matrix (Fin 2) (Fin 2) D) :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (U : IncidenceAlgebra A P), (∀ x : P, U x x = 1) → IsProdInvolutionsLe U 4) ∧
    ¬ IsProdInvolutionsLe (zeta A (ZykovPoset 12)) 3 := by
  constructor
  · intro P _ _ _ _ U hU
    simpa [heven] using involution_width_le_of_algHom_pi_matrix hn Φ U hU
  · intro h3
    have hD := isProdInvolutionsLe_map π h3
    rw [mapRingHom_zeta] at hD
    exact not_isProdInvolutionsLe_three_zeta_zykov12_matrix2 D h2 hD

end MatrixTwoExactFour

end IncidenceAlgebra

/-! ### Top-Level Non-Degenerate Examples -/

/-- **Example 1 (Non-Semisimple Finite-Dimensional Algebra with Exact Width `= 4`)**:
Over `M₂(ℚ[ε]/(ε²))` (`Matrix (Fin 2) (Fin 2) (DualNumber ℚ)`), which has nonzero nilpotent
Jacobson radical, every unit-diagonal `U ∈ I₁(P, M₂(ℚ[ε]/(ε²)))` is a product of `≤ 4`
involutions, while `ζ` on `ZykovPoset 12` is not a product of `≤ 3` involutions. -/
example :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (U : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) P),
      (∀ x : P, U x x = 1) → IncidenceAlgebra.IsProdInvolutionsLe U 4) ∧
    ¬ IncidenceAlgebra.IsProdInvolutionsLe
      (IncidenceAlgebra.zeta (Matrix (Fin 2) (Fin 2) (DualNumber ℚ))
        (IncidenceAlgebra.ZykovPoset 12)) 3 := by
  let f : Matrix (Fin 2) (Fin 2) ℚ →+* Matrix (Fin 2) (Fin 2) (DualNumber ℚ) :=
    RingHom.mapMatrix (algebraMap ℚ (DualNumber ℚ))
  let Φ : (∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℚ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) (DualNumber ℚ) :=
    { toFun := fun M ↦ f (M 0)
      map_one' := f.map_one
      map_mul' := fun M N ↦ f.map_mul (M 0) (N 0)
      map_zero' := f.map_zero
      map_add' := fun M N ↦ f.map_add (M 0) (N 0)
      commutes' := fun q ↦ by
        refine Matrix.ext fun i j ↦ ?_
        change (algebraMap ℚ (DualNumber ℚ)) ((algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) i j) =
          (algebraMap ℚ (Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) q) i j
        by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hij] }
  let π : Matrix (Fin 2) (Fin 2) (DualNumber ℚ) →+* Matrix (Fin 2) (Fin 2) ℚ :=
    RingHom.mapMatrix (TrivSqZeroExt.fstHom ℚ ℚ ℚ)
  exact IncidenceAlgebra.exact_uniform_involution_width_eq_four_of_algHom_and_hom
    (by norm_num : (2 : ℚ) ≠ 0) (fun _ ↦ le_rfl) (fun _ ↦ ⟨1, rfl⟩) Φ π

/-- **Example 2 (Non-Semisimple Finite-Dimensional Algebra with Unbounded Width)**:
The `2 × 2` upper-triangular matrix algebra `T₂(ℚ)` (represented as a `Subalgebra ℚ` of `M₂(ℚ)`)
has a nonzero nilpotent Jacobson radical and admits a ring homomorphism `T₂(ℚ) →+* ℚ` (top-left
entry), so its involution width is NOT uniformly bounded across finite posets. -/
example :
    let T2 : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
      { carrier := {M | M 1 0 = 0}
        mul_mem' := fun {A B} hA hB ↦ by
          change (A * B) 1 0 = 0
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          simp [show A 1 0 = 0 from hA, show B 1 0 = 0 from hB]
        add_mem' := fun {A B} hA hB ↦ by
          change A 1 0 + B 1 0 = 0
          rw [show A 1 0 = 0 from hA, show B 1 0 = 0 from hB, add_zero]
        algebraMap_mem' := fun q ↦ by
          change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 1 0 = 0
          simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply] }
    ¬ IncidenceAlgebra.UniformlyBoundedInvolutionWidth T2 := by
  intro T2 ⟨C, hC⟩
  let π : T2 →+* ℚ :=
    { toFun := fun M ↦ M.1 0 0
      map_one' := by simp [Matrix.one_apply]
      map_mul' := fun A B ↦ by
        change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        have hB : B.1 1 0 = 0 := B.2
        simp [hB]
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hQ := IncidenceAlgebra.isProdInvolutionsLe_map π
    (hC (IncidenceAlgebra.ZykovPoset (2 ^ C))
      (IncidenceAlgebra.zeta T2 (IncidenceAlgebra.ZykovPoset (2 ^ C))) (fun x ↦ by simp))
  rw [IncidenceAlgebra.mapRingHom_zeta] at hQ
  exact IncidenceAlgebra.involution_width_unbounded_divisionRing ℚ C hQ

/-- **Example 3 (Non-Semiprimary Infinite-Dimensional Ring with Exact Width `= 4`)**:
Over `M₂(ℚ[X])` (`Matrix (Fin 2) (Fin 2) (Polynomial ℚ)`), which is infinite-dimensional and not
semiprimary, the uniform involution width is still **precisely `4`**. -/
example :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (U : IncidenceAlgebra (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) P),
      (∀ x : P, U x x = 1) → IncidenceAlgebra.IsProdInvolutionsLe U 4) ∧
    ¬ IncidenceAlgebra.IsProdInvolutionsLe
      (IncidenceAlgebra.zeta (Matrix (Fin 2) (Fin 2) (Polynomial ℚ))
        (IncidenceAlgebra.ZykovPoset 12)) 3 := by
  let f : Matrix (Fin 2) (Fin 2) ℚ →+* Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
    RingHom.mapMatrix Polynomial.C
  let Φ : (∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℚ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
    { toFun := fun M ↦ f (M 0)
      map_one' := f.map_one
      map_mul' := fun M N ↦ f.map_mul (M 0) (N 0)
      map_zero' := f.map_zero
      map_add' := fun M N ↦ f.map_add (M 0) (N 0)
      commutes' := fun q ↦ by
        refine Matrix.ext fun i j ↦ ?_
        change Polynomial.C ((algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) i j) =
          (algebraMap ℚ (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) q) i j
        by_cases hij : i = j
        · subst hij
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one, Polynomial.C_eq_algebraMap]
        · simp [Algebra.algebraMap_eq_smul_one, hij] }
  let π : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) →+* Matrix (Fin 2) (Fin 2) ℚ :=
    RingHom.mapMatrix (Polynomial.evalRingHom 0)
  exact IncidenceAlgebra.exact_uniform_involution_width_eq_four_of_algHom_and_hom
    (by norm_num : (2 : ℚ) ≠ 0) (fun _ ↦ le_rfl) (fun _ ↦ ⟨1, rfl⟩) Φ π

/-- **Example 4 (Characteristic-2 Non-Semisimple Algebra — Zero `char ≠ 2` Restriction)**:
Over `M₂(𝔽₂(t)[ε]/(ε²))` (characteristic `2`, non-semisimple, infinite), every unit-diagonal
`U ∈ I₁(P, M₂(𝔽₂(t)[ε]/(ε²)))` is a product of at most `4` involutions. -/
example :
    ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
      [DecidableRel (· ≤ · : P → P → Prop)]
      (U : IncidenceAlgebra
        (Matrix (Fin 2) (Fin 2) (DualNumber (FractionRing (Polynomial (ZMod 2))))) P),
      (∀ x : P, U x x = 1) → IncidenceAlgebra.IsProdInvolutionsLe U 4 := by
  let K := FractionRing (Polynomial (ZMod 2))
  haveI : Infinite K :=
    Infinite.of_injective (algebraMap (Polynomial (ZMod 2)) K) (IsFractionRing.injective _ _)
  let f : Matrix (Fin 2) (Fin 2) K →+* Matrix (Fin 2) (Fin 2) (DualNumber K) :=
    RingHom.mapMatrix (algebraMap K (DualNumber K))
  let Φ : (∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) K) →ₐ[K] Matrix (Fin 2) (Fin 2) (DualNumber K) :=
    { toFun := fun M ↦ f (M 0)
      map_one' := f.map_one
      map_mul' := fun M N ↦ f.map_mul (M 0) (N 0)
      map_zero' := f.map_zero
      map_add' := fun M N ↦ f.map_add (M 0) (N 0)
      commutes' := fun c ↦ by
        refine Matrix.ext fun i j ↦ ?_
        change (algebraMap K (DualNumber K)) ((algebraMap K (Matrix (Fin 2) (Fin 2) K) c) i j) =
          (algebraMap K (Matrix (Fin 2) (Fin 2) (DualNumber K)) c) i j
        by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hij] }
  intro P _ _ _ _ U hU
  simpa using IncidenceAlgebra.involution_width_le_of_algHom_pi_matrix
    (r := 1) (n := fun _ ↦ 2) (fun _ ↦ le_rfl) Φ U hU
