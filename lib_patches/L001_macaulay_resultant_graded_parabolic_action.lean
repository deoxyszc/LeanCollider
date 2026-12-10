import PaperLib.RepresentationTheory.PSHAlgebra.GLParabolic
import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.LinearInvariance

/-!
# Graded Parabolic Block Action and Polynomial Row-Elimination for Macaulay Resultants

Extends `PaperLib.MvPolynomial.multivariateResultant_rowAdd` and
`PaperLib.MvPolynomial.multivariateResultant_blockMul_left` to **polynomial row-elimination**
between forms of **different** degrees (`d j ≤ d i`) and **graded parabolic block actions**
`(A, U, D)` bridging `GLParabolic` (`upperBlock_isUnit_diag`, `Fin.castAdd`, `Fin.natAdd`) with
`MacaulayResultant`.
-/

namespace Discovery

open MvPolynomial PaperLib.MvPolynomial

/-! ### 1. Polynomial Row-Elimination Invariance (`d j ≤ d i`) -/

section PolyRowAdd

private lemma isHomogeneous_mul_homogeneousComponent {σ R : Type*} [CommRing R] [DecidableEq σ]
    {a b : ℕ} (ha : b ≤ a) {P : MvPolynomial σ R} (hP : P.IsHomogeneous (a - b))
    (g : MvPolynomial σ R) :
    homogeneousComponent a (P * g) = P * homogeneousComponent b g := by
  ext α
  rw [coeff_homogeneousComponent]
  split_ifs with hα
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun γβ hmem ↦ ?_
    rw [Finset.mem_antidiagonal] at hmem
    rw [coeff_homogeneousComponent]
    split_ifs with hβ
    · rfl
    · have hγ : Finsupp.degree γβ.1 ≠ a - b := by
        have hdeg : Finsupp.degree γβ.1 + Finsupp.degree γβ.2 = a := by
          rw [← map_add, hmem, hα]
        omega
      have hP0 : P.coeff γβ.1 = 0 := by
        by_contra hne
        have hP_deg : Finsupp.degree γβ.1 = a - b := by
          rw [Finsupp.degree_eq_weight_one]; exact hP hne
        exact hγ hP_deg
      simp [hP0]
  · rw [MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun γβ hmem ↦ ?_
    rw [Finset.mem_antidiagonal] at hmem
    rw [coeff_homogeneousComponent]
    split_ifs with hβ
    · have hγ : Finsupp.degree γβ.1 ≠ a - b := by
        have hdeg : Finsupp.degree γβ.1 + Finsupp.degree γβ.2 = Finsupp.degree α := by
          rw [← map_add, hmem]
        omega
      have hP0 : P.coeff γβ.1 = 0 := by
        by_contra hne
        have hP_deg : Finsupp.degree γβ.1 = a - b := by
          rw [Finsupp.degree_eq_weight_one]; exact hP hne
        exact hγ hP_deg
      simp [hP0]
    · simp

private lemma coeff_mul_homogeneous_eq {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hdij : d j ≤ d i) (P : MvPolynomial (Fin n) R) (hP : P.IsHomogeneous (d i - d j))
    (G : Fin n → MvPolynomial (Fin n) R) (α : Fin n →₀ ℕ) (hα : Finsupp.degree α = d i) :
    (P * G j).coeff α =
      ∑ γβ ∈ Finset.antidiagonal α,
        if Finsupp.degree γβ.2 = d j then P.coeff γβ.1 * (G j).coeff γβ.2 else 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun γβ hmem ↦ ?_
  rw [Finset.mem_antidiagonal] at hmem
  by_cases _hβ : Finsupp.degree γβ.2 = d j
  · simp [_hβ]
  · simp only [_hβ]
    have hγ : Finsupp.degree γβ.1 ≠ d i - d j := by
      have hdeg : Finsupp.degree γβ.1 + Finsupp.degree γβ.2 = d i := by
        rw [← map_add, hmem, hα]
      omega
    have hP0 : P.coeff γβ.1 = 0 := by
      by_contra hne
      have hP_deg : Finsupp.degree γβ.1 = d i - d j := by
        rw [Finsupp.degree_eq_weight_one]; exact hP hne
      exact hγ hP_deg
    simp [hP0]

private lemma evalResultantCoeffs_rowAdd_poly {n : ℕ} {d : Fin n → ℕ} {K : Type*} [Field K]
    {i j : Fin n} (hij : i ≠ j) (hdij : d j ≤ d i)
    (P : MvPolynomial (Fin n) K) (hP : P.IsHomogeneous (d i - d j))
    (G : Fin n → MvPolynomial (Fin n) K) (p : MvPolynomial (ResultantVar n d) K) :
    evalResultantCoeffs (d := d) (Function.update G i (G i + P * G j)) p =
      evalResultantCoeffs (d := d) G
        (aeval (fun v : ResultantVar n d ↦
          if v.1 = i then
            X v + ∑ γβ ∈ Finset.antidiagonal v.2.1,
              if hβ : Finsupp.degree γβ.2 = d j then
                P.coeff γβ.1 • X ⟨j, ⟨γβ.2, hβ⟩⟩
              else 0
          else X v) p) := by
  let L_G := Function.update G i (G i + P * G j)
  let f : ResultantVar n d → MvPolynomial (ResultantVar n d) K := fun v ↦
    if v.1 = i then
      X v + ∑ γβ ∈ Finset.antidiagonal v.2.1,
        if hβ : Finsupp.degree γβ.2 = d j then
          P.coeff γβ.1 • X ⟨j, ⟨γβ.2, hβ⟩⟩
        else 0
    else X v
  change (evalResultantCoeffs (d := d) L_G).toRingHom p =
    ((evalResultantCoeffs (d := d) G).toRingHom.comp (aeval f).toRingHom) p
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c; simp [evalResultantCoeffs]
  · intro v
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X, evalResultantCoeffs]
    dsimp only [f]
    split_ifs with hvi
    · subst hvi
      simp only [L_G, Function.update_self, map_add, aeval_X, map_sum]
      change (G v.1).coeff v.2.1 + (P * G j).coeff v.2.1 = _
      congr 1
      rw [coeff_mul_homogeneous_eq hdij P hP G v.2.1 v.2.2]
      refine Finset.sum_congr rfl fun γβ _ ↦ ?_
      split_ifs with hβ
      · simp [smul_eq_mul]
      · simp
    · simp [L_G, Function.update_of_ne hvi]

private lemma multivariateResultant_rowAdd_poly_field {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ k, 1 ≤ d k) (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    {i j : Fin n} (hij : i ≠ j) (hdij : d j ≤ d i)
    (P : MvPolynomial (Fin n) K) (hP : P.IsHomogeneous (d i - d j))
    (F : Fin n → MvPolynomial (Fin n) K) (_hF : ∀ k, (F k).IsHomogeneous (d k)) :
    multivariateResultant hn hd (Function.update F i (F i + P * F j)) =
      multivariateResultant hn hd F := by
  let L : K → (Fin n → MvPolynomial (Fin n) K) → (Fin n → MvPolynomial (Fin n) K) :=
    fun t G ↦ Function.update G i (G i + C t * P * G j)
  have hL_hom : ∀ t G, (∀ k, (G k).IsHomogeneous (d k)) → ∀ k, (L t G k).IsHomogeneous (d k) :=
    fun t G hG k ↦ by
      dsimp only [L]
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]
        have hmul : (C t * P * G j).IsHomogeneous (d k) := by
          rw [show d k = (d k - d j) + d j from (Nat.sub_add_cancel hdij).symm]
          exact ((hP.C_mul t).mul (hG j))
        exact (hG k).add hmul
      · rw [Function.update_of_ne hk]; exact hG k
  let δ : ResultantVar n d → MvPolynomial (ResultantVar n d) K := fun v ↦
    ∑ γβ ∈ Finset.antidiagonal v.2.1,
      if hβ : Finsupp.degree γβ.2 = d j then P.coeff γβ.1 • X ⟨j, ⟨γβ.2, hβ⟩⟩ else 0
  let ψ : K → MvPolynomial (ResultantVar n d) K →ₐ[K] MvPolynomial (ResultantVar n d) K :=
    fun t ↦ aeval fun v : ResultantVar n d ↦ if v.1 = i then X v + t • δ v else X v
  have hψ_δ : ∀ t (v : ResultantVar n d), ψ t (δ v) = δ v := fun t v ↦ by
    dsimp only [δ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun γβ _ ↦ ?_
    split_ifs with hβ
    · simp [ψ, hij.symm]
    · simp
  have hψ_comp : ∀ s t, (ψ s).comp (ψ t) = ψ (s + t) := fun s t ↦ by
    apply MvPolynomial.algHom_ext; intro v
    by_cases hvi : v.1 = i
    · simp only [AlgHom.comp_apply, ψ, hvi, ↓reduceIte, map_add, map_smul, aeval_X, hψ_δ]
      rw [add_assoc, ← add_smul]
    · simp [ψ, hvi]
  have hψ_zero : ψ 0 = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro v
    by_cases hvi : v.1 = i <;> simp [ψ]
  let Ψ : MvPolynomial (ResultantVar n d) K ≃ₐ[K] MvPolynomial (ResultantVar n d) K :=
    { toFun := ψ 1
      invFun := ψ (-1)
      map_mul' := (ψ 1).map_mul'
      map_add' := (ψ 1).map_add'
      commutes' := (ψ 1).commutes'
      left_inv := fun p ↦ by
        change ((ψ (-1)).comp (ψ 1)) p = p; rw [hψ_comp, neg_add_cancel, hψ_zero]; rfl
      right_inv := fun p ↦ by
        change ((ψ 1).comp (ψ (-1))) p = p; rw [hψ_comp, add_neg_cancel, hψ_zero]; rfl }
  have hzl : ∀ G : Fin n → MvPolynomial (Fin n) K, (∀ k, (G k).IsHomogeneous (d k)) →
      ((∃ x : Fin n → K, x ≠ 0 ∧ ∀ k, eval x (L 1 G k) = 0) ↔
        (∃ x : Fin n → K, x ≠ 0 ∧ ∀ k, eval x (G k) = 0)) := fun G _ ↦ by
    refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx_ne, hx⟩ <;> refine ⟨x, hx_ne, fun k ↦ ?_⟩
    · by_cases hk : k = i
      · subst hk
        have hi0 := hx k; have hj0 := hx j
        simp only [L, Function.update_of_ne hij.symm] at hj0
        simp only [L, Function.update_self, map_add, map_mul, eval_C, hj0, mul_zero,
          add_zero] at hi0
        exact hi0
      · simpa [L, Function.update_of_ne hk] using hx k
    · by_cases hk : k = i
      · subst hk; simp [L, hx k, hx j]
      · simp [L, Function.update_of_ne hk, hx k]
  let U := MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)
  have hU_irred : Irreducible U := irreducible_map_univResultant hn hd K
  have hU_Ψ_irred : Irreducible (Ψ U) := by
    refine ⟨fun hu ↦ hU_irred.1 (by simpa using hu.map Ψ.symm.toRingHom), fun x y hxy ↦ ?_⟩
    rcases hU_irred.isUnit_or_isUnit (by simpa [map_mul] using congrArg Ψ.symm hxy) with hx | hy
    · exact Or.inl (by simpa using hx.map Ψ.toRingHom)
    · exact Or.inr (by simpa using hy.map Ψ.toRingHom)
  have hΨ_eval : ∀ G : Fin n → MvPolynomial (Fin n) K,
      evalResultantCoeffs (d := d) (L 1 G) U = evalResultantCoeffs (d := d) G (Ψ U) := fun G ↦ by
    have hL1 : L 1 G = Function.update G i (G i + P * G j) := by
      funext k; by_cases hk : k = i <;> simp [L, hk]
    rw [hL1, evalResultantCoeffs_rowAdd_poly hij hdij P hP G U]
    congr 1; dsimp only [Ψ, ψ, δ]; simp
  have hzl_var : ∀ u : ResultantVar n d → K, eval u U = 0 ↔ eval u (Ψ U) = 0 := fun u ↦ by
    let G_u : Fin n → MvPolynomial (Fin n) K :=
      fun k ↦ MvPolynomial.map (eval u) (univHomogPoly n d K k)
    have hG_hom : ∀ k, (G_u k).IsHomogeneous (d k) := fun k ↦
      (isHomogeneous_univHomogPoly n d K k).map (eval u)
    have hG_coeff : ∀ v : ResultantVar n d, (G_u v.1).coeff v.2.1 = u v := fun v ↦ by
      dsimp only [G_u]
      rw [coeff_map, coeff_univHomogPoly]
      simp [v.2.2]
    have hev_U : eval u U = multivariateResultant hn hd G_u := by
      rw [multivariateResultant_def]
      let φ₁ : MvPolynomial (ResultantVar n d) K →ₐ[K] K := aeval u
      let φ₂ : MvPolynomial (ResultantVar n d) K →ₐ[K] K := evalResultantCoeffs (d := d) G_u
      have h12 : φ₁ = φ₂ := by
        apply MvPolynomial.algHom_ext; intro v
        simp [φ₁, φ₂, evalResultantCoeffs, hG_coeff]
      change φ₁ U = φ₂ U
      exact AlgHom.congr_fun h12 U
    have hev_ΨU : eval u (Ψ U) = multivariateResultant hn hd (L 1 G_u) := by
      rw [multivariateResultant_def, hΨ_eval]
      let φ₁ : MvPolynomial (ResultantVar n d) K →ₐ[K] K := aeval u
      let φ₂ : MvPolynomial (ResultantVar n d) K →ₐ[K] K := evalResultantCoeffs (d := d) G_u
      have h12 : φ₁ = φ₂ := by
        apply MvPolynomial.algHom_ext; intro v
        simp [φ₁, φ₂, evalResultantCoeffs, hG_coeff]
      change φ₁ (Ψ U) = φ₂ (Ψ U)
      exact AlgHom.congr_fun h12 (Ψ U)
    rw [hev_U, hev_ΨU, multivariateResultant_eq_zero_iff hn hd hG_hom,
      multivariateResultant_eq_zero_iff hn hd (hL_hom 1 G_u hG_hom), hzl G_u hG_hom]
  have hrad : ∀ {a b : MvPolynomial (ResultantVar n d) K},
      (∀ u : ResultantVar n d → K, eval u a = 0 → eval u b = 0) →
      ∃ N : ℕ, a ∣ b ^ N := fun {a b} himp ↦ by
    have hb : b ∈ (Ideal.span {a}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]; intro u hu
      exact himp u ((mem_zeroLocus_iff.mp hu) a (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨N, hN⟩ := hb; exact ⟨N, Ideal.mem_span_singleton.mp hN⟩
  obtain ⟨_, h1⟩ := hrad (fun u h ↦ (hzl_var u).mp h)
  obtain ⟨_, h2⟩ := hrad (fun u h ↦ (hzl_var u).mpr h)
  have hassoc : Associated U (Ψ U) := associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hU_irred).dvd_of_dvd_pow h1)
    ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hU_Ψ_irred).dvd_of_dvd_pow h2)
  obtain ⟨u_unit, hu_eq⟩ := hassoc
  have hu_C : ∃ c₀ : K, c₀ ≠ 0 ∧ (u_unit : MvPolynomial (ResultantVar n d) K) = C c₀ := by
    obtain ⟨c₀, hc₀, heq⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp u_unit.isUnit
    exact ⟨c₀, isUnit_iff_ne_zero.mp hc₀, heq⟩
  obtain ⟨c₀, _, hc₀_eq⟩ := hu_C
  have hc₀_rel : ∀ G : Fin n → MvPolynomial (Fin n) K,
      multivariateResultant hn hd (L 1 G) = c₀ * multivariateResultant hn hd G := fun G ↦ by
    rw [multivariateResultant_def, multivariateResultant_def, hΨ_eval, ← hu_eq, hc₀_eq,
      mul_comm, map_mul]
    congr 1
    exact AlgHom.commutes (evalResultantCoeffs G) c₀
  let P_T : MvPolynomial (Fin n) (Polynomial K) := MvPolynomial.map Polynomial.C P
  let G_T : Fin n → MvPolynomial (Fin n) (Polynomial K) :=
    Function.update (fun k ↦ X k ^ d k) i (X i ^ d i + C Polynomial.X * P_T * X j ^ d j)
  let g_poly : Polynomial K := multivariateResultant hn hd G_T
  have hg_eval : ∀ t : K, g_poly.eval t =
      multivariateResultant hn hd (L t (fun k ↦ X k ^ d k)) := fun t ↦ by
    change Polynomial.evalRingHom t (multivariateResultant hn hd G_T) = _
    rw [map_multivariateResultant]
    congr 1; funext k
    by_cases hk : k = i
    · subst hk
      have hPT : MvPolynomial.map (Polynomial.evalRingHom t) P_T = P := by
        dsimp only [P_T]
        rw [MvPolynomial.map_map]
        have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
          ext x; simp
        rw [hcomp, MvPolynomial.map_id]
      simp [G_T, L, hPT]
    · simp [G_T, L, hk]
  have hg_ne : ∀ t : K, g_poly.eval t ≠ 0 := fun t h0 ↦ by
    rw [hg_eval t, multivariateResultant_eq_zero_iff hn hd
      (hL_hom t _ (fun k ↦ isHomogeneous_X_pow k (d k)))] at h0
    obtain ⟨x, hx_ne, hx_root⟩ := h0
    have hxj : x j = 0 := by
      have hj0 := hx_root j
      simp only [L, Function.update_of_ne hij.symm, eval_pow, eval_X] at hj0
      exact eq_zero_of_pow_eq_zero hj0
    exact hx_ne (_root_.funext fun k ↦ by
      by_cases hk : k = i
      · subst hk
        have hi0 := hx_root k
        simp only [L, Function.update_self, map_add, map_mul, eval_pow, eval_X, eval_C, hxj,
          zero_pow (Nat.ne_of_gt (hd j)), mul_zero, add_zero] at hi0
        exact eq_zero_of_pow_eq_zero hi0
      · have hk0 := hx_root k
        simp only [L, Function.update_of_ne hk, eval_pow, eval_X] at hk0
        exact eq_zero_of_pow_eq_zero hk0)
  have hg_const : ∃ a : K, g_poly = Polynomial.C a := by
    by_cases hdeg : g_poly.degree ≤ 0
    · exact ⟨g_poly.coeff 0, Polynomial.eq_C_of_degree_le_zero hdeg⟩
    · exfalso
      have hpos : 0 < g_poly.degree := lt_of_not_ge hdeg
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g_poly (ne_of_gt hpos)
      exact hg_ne r hr
  obtain ⟨a, ha⟩ := hg_const
  have h10 : g_poly.eval 1 = g_poly.eval 0 := by simp [ha]
  rw [hg_eval 1, hg_eval 0] at h10
  have hL0 : L 0 (fun k ↦ X k ^ d k) = fun k ↦ X k ^ d k := by
    funext k; by_cases hk : k = i <;> simp [L, hk]
  rw [hL0, multivariateResultant_X_pow] at h10
  have hc₀_one : c₀ = 1 := by
    have hc1 := hc₀_rel (fun k ↦ X k ^ d k)
    rw [multivariateResultant_X_pow, mul_one] at hc1
    rw [← hc1, h10]
  have hL1F : Function.update F i (F i + P * F j) = L 1 F := by
    funext k; by_cases hk : k = i <;> simp [L, hk]
  rw [hL1F, hc₀_rel F, hc₀_one, one_mul]

/-- **Polynomial row-elimination invariance**: replacing `F i` by `F i + P * F j` when `i ≠ j`,
`d j ≤ d i`, and `P` is homogeneous of degree `d i - d j` leaves `multivariateResultant`
invariant over any commutative ring `R`. -/
theorem multivariateResultant_rowAdd_poly {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ k, 1 ≤ d k) {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j)
    (hdij : d j ≤ d i) {P : MvPolynomial (Fin n) R} (hP : P.IsHomogeneous (d i - d j))
    (F : Fin n → MvPolynomial (Fin n) R) :
    multivariateResultant hn hd (Function.update F i (F i + P * F j)) =
      multivariateResultant hn hd F := by
  let PVar := { α : Fin n →₀ ℕ // Finsupp.degree α = d i - d j }
  let V := ResultantVar n d ⊕ PVar
  let F_u : Fin n → MvPolynomial (Fin n) (MvPolynomial V ℤ) :=
    fun k ↦ MvPolynomial.map (rename (Sum.inl : ResultantVar n d → V)).toRingHom
      (univHomogPoly n d ℤ k)
  let P_u : MvPolynomial (Fin n) (MvPolynomial V ℤ) :=
    ∑ α : PVar, monomial α.1 (X (Sum.inr α))
  have hP_u : P_u.IsHomogeneous (d i - d j) := by
    refine IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
    exact isHomogeneous_monomial (X (Sum.inr α)) (by simpa [Finsupp.degree_eq_weight_one] using α.2)
  let Δ_Z : MvPolynomial V ℤ :=
    multivariateResultant hn hd (Function.update F_u i (F_u i + P_u * F_u j)) -
      multivariateResultant hn hd F_u
  have hΔ : Δ_Z = 0 := by
    let K := AlgebraicClosure ℚ
    apply MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
    rw [map_zero]
    apply MvPolynomial.funext; intro u
    rw [map_zero]
    let φK : MvPolynomial V ℤ →+* K :=
      (eval u).comp (MvPolynomial.map (Int.castRingHom K))
    let F_K : Fin n → MvPolynomial (Fin n) K :=
      fun k ↦ MvPolynomial.map (eval (u ∘ Sum.inl)) (univHomogPoly n d K k)
    let P_K : MvPolynomial (Fin n) K := MvPolynomial.map φK P_u
    have hF_K_hom : ∀ k, (F_K k).IsHomogeneous (d k) := fun k ↦
      (isHomogeneous_univHomogPoly n d K k).map (eval (u ∘ Sum.inl))
    have hP_K_hom : P_K.IsHomogeneous (d i - d j) := hP_u.map φK
    have hev_Fu : ∀ k, MvPolynomial.map φK (F_u k) = F_K k := fun k ↦ by
      ext α
      simp only [F_u, F_K, coeff_map, MvPolynomial.map_map, φK, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      by_cases hα : Finsupp.degree α = d k
      · simp [coeff_univHomogPoly, hα]
      · simp [coeff_univHomogPoly, hα]
    change φK Δ_Z = 0
    dsimp only [Δ_Z]
    rw [map_sub, map_multivariateResultant, map_multivariateResultant]
    have hupd : (fun k ↦ MvPolynomial.map φK (Function.update F_u i (F_u i + P_u * F_u j) k)) =
        Function.update F_K i (F_K i + P_K * F_K j) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [Function.update_self, map_add, map_mul, hev_Fu, P_K]
      · simp [Function.update_of_ne hk, hev_Fu]
    rw [hupd, show (fun k ↦ MvPolynomial.map φK (F_u k)) = F_K from _root_.funext hev_Fu,
      multivariateResultant_rowAdd_poly_field hn hd K hij hdij P_K hP_K_hom F_K hF_K_hom,
      sub_self]
  let F_hom : Fin n → MvPolynomial (Fin n) R := fun k ↦ homogeneousComponent (d k) (F k)
  let evZ : MvPolynomial V ℤ →+* R :=
    eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun v ↦ (F_hom v.1).coeff v.2.1) (fun α ↦ P.coeff α.1))
  have hevF : ∀ k, MvPolynomial.map evZ (F_u k) = F_hom k := fun k ↦ by
    ext α
    simp only [F_u, coeff_map, MvPolynomial.map_map]
    by_cases hα : Finsupp.degree α = d k
    · simp [coeff_univHomogPoly, hα, evZ]
    · rw [coeff_univHomogPoly]
      simp only [hα, ↓reduceDIte, map_zero]
      symm
      dsimp only [F_hom]
      exact (homogeneousComponent_isHomogeneous (d k) (F k)).coeff_eq_zero
        (by simpa [Finsupp.degree_eq_weight_one] using hα)
  have hevP : MvPolynomial.map evZ P_u = P := by
    ext α
    simp only [P_u, map_sum, MvPolynomial.map_monomial, coeff_sum, coeff_monomial, evZ,
      eval₂Hom_X']
    by_cases hα : Finsupp.degree α = d i - d j
    · rw [Finset.sum_eq_single ⟨α, hα⟩]
      · simp
      · intro β _ hβα
        have hne : β.1 ≠ α := fun h ↦ hβα (Subtype.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · exact (hP.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hα)).symm
      · intro β _; simp [show β.1 ≠ α from fun h ↦ hα (h ▸ β.2)]
  have hspec := congrArg evZ hΔ
  rw [map_zero] at hspec
  dsimp only [Δ_Z] at hspec
  rw [map_sub, map_multivariateResultant, map_multivariateResultant] at hspec
  have hupd_R : (fun k ↦ MvPolynomial.map evZ (Function.update F_u i (F_u i + P_u * F_u j) k)) =
      Function.update F_hom i (F_hom i + P * F_hom j) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [Function.update_self, map_add, map_mul, hevF, hevP]
    · simp [Function.update_of_ne hk, hevF]
  rw [hupd_R, show (fun k ↦ MvPolynomial.map evZ (F_u k)) = F_hom from _root_.funext hevF,
    sub_eq_zero] at hspec
  have hhom_upd : Function.update F_hom i (F_hom i + P * F_hom j) =
      fun k ↦ homogeneousComponent (d k) (Function.update F i (F i + P * F j) k) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self, map_add, F_hom]
      rw [isHomogeneous_mul_homogeneousComponent hdij hP (F j)]
    · simp [Function.update_of_ne hk, F_hom]
  have hres_hom : ∀ G : Fin n → MvPolynomial (Fin n) R,
      multivariateResultant hn hd (fun k ↦ homogeneousComponent (d k) (G k)) =
        multivariateResultant hn hd G := fun G ↦ by
    simp only [multivariateResultant_def]
    congr 1; apply MvPolynomial.algHom_ext; intro v
    simp only [evalResultantCoeffs, aeval_X, coeff_homogeneousComponent, v.2.2, ↓reduceIte]
  rw [← hres_hom (Function.update F i (F i + P * F j)), ← hhom_upd, hspec, hres_hom F]

end PolyRowAdd

/-! ### 2. Graded Parabolic Block Action & Right-Block Linear Action -/

section ParabolicBlockAction

private lemma multivariateResultant_congr {m n : ℕ} (h : m = n) (hm : 1 ≤ m)
    {d : Fin m → ℕ} (hd : ∀ k, 1 ≤ d k) {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin m) R) :
    multivariateResultant hm hd F =
      multivariateResultant (h ▸ hm) (fun i ↦ hd (Fin.cast h.symm i))
        (fun i ↦ rename (Fin.cast h) (F (Fin.cast h.symm i))) := by
  subst h; simp

/-- Graded parabolic block action `(A, U, D)` on `Fin (a + b)` forms:
* On the first `a` forms (`Fin.castAdd b i`): left-multiplies by `A : Matrix (Fin a) (Fin a) R`.
* On the last `b` forms (`Fin.natAdd a i`): left-multiplies by `D : Matrix (Fin b) (Fin b) R` and
  adds the polynomial linear combination `∑ j, U i j * F (Fin.castAdd b j)`. -/
noncomputable def parabolicBlockForms {a b : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin a) (Fin a) R)
    (U : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) R))
    (D : Matrix (Fin b) (Fin b) R)
    (F : Fin (a + b) → MvPolynomial (Fin (a + b)) R) :
    Fin (a + b) → MvPolynomial (Fin (a + b)) R :=
  fun k ↦
    if hk : k.1 < a then
      ∑ j : Fin a, C (A ⟨k.1, hk⟩ j) * F (Fin.castAdd b j)
    else
      let i : Fin b := ⟨k.1 - a, by omega⟩
      ∑ j : Fin b, C (D i j) * F (Fin.natAdd a j) +
        ∑ j : Fin a, U i j * F (Fin.castAdd b j)

@[simp]
lemma parabolicBlockForms_castAdd {a b : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin a) (Fin a) R)
    (U : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) R))
    (D : Matrix (Fin b) (Fin b) R)
    (F : Fin (a + b) → MvPolynomial (Fin (a + b)) R) (i : Fin a) :
    parabolicBlockForms A U D F (Fin.castAdd b i) =
      ∑ j : Fin a, C (A i j) * F (Fin.castAdd b j) := by
  dsimp only [parabolicBlockForms]
  simp [Fin.val_castAdd, i.isLt]

@[simp]
lemma parabolicBlockForms_natAdd {a b : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin a) (Fin a) R)
    (U : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) R))
    (D : Matrix (Fin b) (Fin b) R)
    (F : Fin (a + b) → MvPolynomial (Fin (a + b)) R) (i : Fin b) :
    parabolicBlockForms A U D F (Fin.natAdd a i) =
      ∑ j : Fin b, C (D i j) * F (Fin.natAdd a j) +
        ∑ j : Fin a, U i j * F (Fin.castAdd b j) := by
  dsimp only [parabolicBlockForms]
  have hnot : ¬ (a + i.1 < a) := by omega
  simp [Fin.val_natAdd, hnot]

/-- `parabolicBlockForms` preserves homogeneity of all `a + b` forms when the first `a` forms have
degree `d₁`, the last `b` forms have degree `d₂`, `d₁ ≤ d₂`, and each `U i j` is homogeneous of
degree `d₂ - d₁`. -/
theorem isHomogeneous_parabolicBlockForms {a b d₁ d₂ : ℕ} {R : Type*} [CommRing R]
    {d : Fin (a + b) → ℕ} (hd₁ : ∀ i : Fin a, d (Fin.castAdd b i) = d₁)
    (hd₂ : ∀ i : Fin b, d (Fin.natAdd a i) = d₂) (hd₁₂ : d₁ ≤ d₂)
    (A : Matrix (Fin a) (Fin a) R)
    (U : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) R))
    (hU : ∀ i j, (U i j).IsHomogeneous (d₂ - d₁))
    (D : Matrix (Fin b) (Fin b) R)
    {F : Fin (a + b) → MvPolynomial (Fin (a + b)) R}
    (hF : ∀ k, (F k).IsHomogeneous (d k)) (k : Fin (a + b)) :
    (parabolicBlockForms A U D F k).IsHomogeneous (d k) := by
  obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
  rcases k' with i | i
  · simp only [finSumFinEquiv_apply_left, parabolicBlockForms_castAdd]
    refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    have hdk : d (Fin.castAdd b i) = d (Fin.castAdd b j) := by rw [hd₁ i, hd₁ j]
    exact hdk ▸ (hF (Fin.castAdd b j)).C_mul _
  · simp only [finSumFinEquiv_apply_right, parabolicBlockForms_natAdd]
    refine (IsHomogeneous.sum _ _ _ fun j _ ↦ ?_).add
      (IsHomogeneous.sum _ _ _ fun j _ ↦ ?_)
    · have hdk : d (Fin.natAdd a i) = d (Fin.natAdd a j) := by rw [hd₂ i, hd₂ j]
      exact hdk ▸ (hF (Fin.natAdd a j)).C_mul _
    · rw [hd₂ i, show d₂ = (d₂ - d₁) + d₁ from (Nat.sub_add_cancel hd₁₂).symm]
      exact (hU i j).mul (hd₁ j ▸ hF (Fin.castAdd b j))

/-- Right-block left linear action on the last `b` forms of equal degree `d₂`, proved via
`multivariateResultant_perm` and `multivariateResultant_blockMul_left`. -/
theorem multivariateResultant_blockMul_right {a b d₂ : ℕ} (hn : 1 ≤ a + b) {d : Fin (a + b) → ℕ}
    (hd₂ : ∀ i : Fin b, d (Fin.natAdd a i) = d₂) (hd_pos : ∀ k, 1 ≤ d k)
    {R : Type*} [CommRing R] (D : Matrix (Fin b) (Fin b) R)
    (F : Fin (a + b) → MvPolynomial (Fin (a + b)) R) :
    multivariateResultant hn hd_pos (parabolicBlockForms (1 : Matrix (Fin a) (Fin a) R) 0 D F) =
      D.det ^ (d₂ ^ (b - 1) * ∏ i : Fin a, d (Fin.castAdd b i)) *
        multivariateResultant hn hd_pos F := by
  let e : Fin (b + a) ≃ Fin (a + b) := (Fin.castOrderIso (Nat.add_comm b a)).toEquiv
  let τ : Fin (b + a) ≃ Fin (a + b) :=
    (finSumFinEquiv (m := b) (n := a)).symm.trans
      ((Equiv.sumComm (Fin b) (Fin a)).trans (finSumFinEquiv (m := a) (n := b)))
  let σ : Equiv.Perm (Fin (a + b)) := e.symm.trans τ
  have hτ_castAdd : ∀ i : Fin b, τ (Fin.castAdd a i) = Fin.natAdd a i := fun i ↦ by
    simp [τ]
  have hτ_natAdd : ∀ i : Fin a, τ (Fin.natAdd b i) = Fin.castAdd b i := fun i ↦ by
    simp [τ]
  have hperm1 := multivariateResultant_perm hn hd_pos σ
    (parabolicBlockForms (1 : Matrix (Fin a) (Fin a) R) 0 D F)
  have hperm2 := multivariateResultant_perm hn hd_pos σ F
  have hba : 1 ≤ b + a := by omega
  let d_sw : Fin (b + a) → ℕ := fun i ↦ d (τ i)
  have hd_sw_pos : ∀ i, 1 ≤ d_sw i := fun i ↦ hd_pos _
  have hd_sw_top : ∀ i : Fin b, d_sw (Fin.castAdd a i) = d₂ := fun i ↦ by
    dsimp only [d_sw]; rw [hτ_castAdd, hd₂]
  let F_sw : Fin (b + a) → MvPolynomial (Fin (b + a)) R :=
    fun i ↦ rename τ.symm (F (τ i))
  have hcongr : ∀ G : Fin (a + b) → MvPolynomial (Fin (a + b)) R,
      multivariateResultant hn (fun k ↦ hd_pos (σ k)) (fun k ↦ rename σ.symm (G (σ k))) =
        multivariateResultant hba hd_sw_pos (fun i ↦ rename τ.symm (G (τ i))) := fun G ↦ by
    rw [multivariateResultant_congr (Nat.add_comm a b) hn (fun k ↦ hd_pos (σ k))]
    have hcast : ∀ i, σ (Fin.cast (Nat.add_comm a b).symm i) = τ i := fun i ↦ by
      simp [σ, e]
    congr 1
    funext i
    rw [hcast, rename_rename]
    congr 1
  have hblk_sw : (fun i : Fin (b + a) ↦
      rename τ.symm (parabolicBlockForms (1 : Matrix (Fin a) (Fin a) R) 0 D F (τ i))) =
      blockMulForms D F_sw := by
    funext k
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    rcases k' with i | i
    · simp only [finSumFinEquiv_apply_left, hτ_castAdd, parabolicBlockForms_natAdd,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, map_sum, map_mul, rename_C,
        blockMulForms_castAdd, F_sw]
    · simp only [finSumFinEquiv_apply_right, hτ_natAdd, parabolicBlockForms_castAdd,
        blockMulForms_natAdd, F_sw]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [← hperm1, hcongr, hblk_sw,
    multivariateResultant_blockMul_left hba hd_sw_top hd_sw_pos D F_sw,
    ← hcongr F, hperm2]
  congr 2
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [d_sw]; rw [hτ_natAdd]

private lemma update_fin_sum_add {n : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : ∀ k, 1 ≤ d k)
    (i : Fin n) : ∀ (m : ℕ) (f : Fin m → Fin n) (_ : ∀ r, f r ≠ i)
    (W : Fin m → MvPolynomial (Fin n) R) (_ : ∀ r, (W r).IsHomogeneous (d i - d (f r)))
    (_ : ∀ r, d (f r) ≤ d i) (G : Fin n → MvPolynomial (Fin n) R),
    multivariateResultant hn hd
        (Function.update G i (G i + ∑ r : Fin m, W r * G (f r))) =
      multivariateResultant hn hd G := by
  intro m
  induction m with
  | zero =>
    intro f hf W hW hd_le G
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Function.update_eq_self]
  | succ m ih =>
    intro f hf W hW hd_le G
    let G' := Function.update G i (G i + ∑ r : Fin m, W r.castSucc * G (f r.castSucc))
    have hstep := multivariateResultant_rowAdd_poly hn hd (hf (Fin.last m)).symm
      (hd_le (Fin.last m)) (hW (Fin.last m)) G'
    have hG'_last : G' (f (Fin.last m)) = G (f (Fin.last m)) :=
      Function.update_of_ne (hf (Fin.last m)) _ _
    have hG'_i : G' i = G i + ∑ r : Fin m, W r.castSucc * G (f r.castSucc) :=
      Function.update_self _ _ _
    have hupd_eq : Function.update G' i (G' i + W (Fin.last m) * G' (f (Fin.last m))) =
        Function.update G i (G i + ∑ r : Fin (m + 1), W r * G (f r)) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, hG'_i, hG'_last, Fin.sum_univ_castSucc, add_assoc]
      · simp [Function.update_of_ne hk, G']
    rw [← hupd_eq, hstep]
    exact ih (fun r ↦ f r.castSucc) (fun r ↦ hf r.castSucc) (fun r ↦ W r.castSucc)
      (fun r ↦ hW r.castSucc) (fun r ↦ hd_le r.castSucc) G

private lemma multivariateResultant_parabolicBlockAction_field {a b d₁ d₂ : ℕ} (hn : 1 ≤ a + b)
    {d : Fin (a + b) → ℕ} (hd₁ : ∀ i : Fin a, d (Fin.castAdd b i) = d₁)
    (hd₂ : ∀ i : Fin b, d (Fin.natAdd a i) = d₂) (hd₁₂ : d₁ ≤ d₂) (hd_pos : ∀ k, 1 ≤ d k)
    (K : Type*) [Field K]
    (A : Matrix (Fin a) (Fin a) K) (hA : A.det ≠ 0)
    (U : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) K))
    (hU : ∀ i j, (U i j).IsHomogeneous (d₂ - d₁))
    (D : Matrix (Fin b) (Fin b) K)
    (F : Fin (a + b) → MvPolynomial (Fin (a + b)) K) :
    multivariateResultant hn hd_pos (parabolicBlockForms A U D F) =
      A.det ^ (d₁ ^ (a - 1) * d₂ ^ b) * D.det ^ (d₁ ^ a * d₂ ^ (b - 1)) *
        multivariateResultant hn hd_pos F := by
  let G₀ : Fin (a + b) → MvPolynomial (Fin (a + b)) K := parabolicBlockForms A 0 D F
  have hG₀_eq : G₀ = parabolicBlockForms (1 : Matrix (Fin a) (Fin a) K) 0 D (blockMulForms A F) := by
    funext k
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    rcases k' with i | i
    · dsimp only [G₀]
      rw [finSumFinEquiv_apply_left, parabolicBlockForms_castAdd, parabolicBlockForms_castAdd]
      have h1 : (∑ j : Fin a, C ((1 : Matrix (Fin a) (Fin a) K) i j) *
          blockMulForms A F (Fin.castAdd b j)) = blockMulForms A F (Fin.castAdd b i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h1, blockMulForms_castAdd]
    · simp [G₀, parabolicBlockForms_natAdd, blockMulForms_natAdd]
  have hG₀_res : multivariateResultant hn hd_pos G₀ =
      A.det ^ (d₁ ^ (a - 1) * d₂ ^ b) * D.det ^ (d₁ ^ a * d₂ ^ (b - 1)) *
        multivariateResultant hn hd_pos F := by
    rw [hG₀_eq, multivariateResultant_blockMul_right hn hd₂ hd_pos D (blockMulForms A F),
      multivariateResultant_blockMul_left hn hd₁ hd_pos A F]
    have hprod_a : ∏ i : Fin a, d (Fin.castAdd b i) = d₁ ^ a := by
      simp [hd₁, Finset.prod_const]
    have hprod_b : ∏ j : Fin b, d (Fin.natAdd a j) = d₂ ^ b := by
      simp [hd₂, Finset.prod_const]
    rw [hprod_a, hprod_b]
    ring
  rw [← hG₀_res]
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  let W : Fin b → Fin a → MvPolynomial (Fin (a + b)) K :=
    fun i k ↦ ∑ j : Fin a, U i j * C (A⁻¹ j k)
  have hW_hom : ∀ i k, (W i k).IsHomogeneous (d₂ - d₁) := fun i k ↦
    IsHomogeneous.sum _ _ _ fun j _ ↦ by
      rw [mul_comm]; exact (hU i j).C_mul _
  have hW_eq : ∀ i : Fin b,
      ∑ j : Fin a, U i j * F (Fin.castAdd b j) =
        ∑ k : Fin a, W i k * G₀ (Fin.castAdd b k) := fun i ↦ by
    dsimp only [W]
    simp_rw [G₀, parabolicBlockForms_castAdd, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_j : ∑ k : Fin a, ∑ l : Fin a, U i j * C (A⁻¹ j k) * (C (A k l) * F (Fin.castAdd b l)) =
        ∑ l : Fin a, U i j * C ((A⁻¹ * A) j l) * F (Fin.castAdd b l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [hsum_j, hA_inv, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let partialForm : ℕ → Fin (a + b) → MvPolynomial (Fin (a + b)) K := fun m k ↦
    if hk : k.1 < a then G₀ k
    else if k.1 < a + m then parabolicBlockForms A U D F k
    else G₀ k
  have hp0 : partialForm 0 = G₀ := by
    funext k; dsimp only [partialForm]; split_ifs with h1 h2
    · rfl
    · omega
    · rfl
  have hpb : partialForm b = parabolicBlockForms A U D F := by
    funext k; dsimp only [partialForm]; split_ifs with h1 h2
    · simp only [G₀, parabolicBlockForms, h1, ↓reduceDIte]
    · rfl
    · omega
  have hp_step : ∀ m < b,
      multivariateResultant hn hd_pos (partialForm (m + 1)) =
        multivariateResultant hn hd_pos (partialForm m) := fun m hm ↦ by
    let im : Fin b := ⟨m, hm⟩
    have him_eq : partialForm (m + 1) =
        Function.update (partialForm m) (Fin.natAdd a im)
          (partialForm m (Fin.natAdd a im) +
            ∑ k : Fin a, W im k * partialForm m (Fin.castAdd b k)) := by
      funext k
      by_cases hk : k = Fin.natAdd a im
      · subst hk
        have hnot1 : ¬ (Fin.natAdd a im).1 < a := by simp
        have hnot2 : ¬ (Fin.natAdd a im).1 < a + m := by simp [im]
        have hlt3 : (Fin.natAdd a im).1 < a + (m + 1) := by simp [im]
        simp only [Function.update_self, partialForm, hnot1, hnot2, hlt3, ↓reduceDIte,
          parabolicBlockForms_natAdd]
        have hcast : ∀ r : Fin a, partialForm m (Fin.castAdd b r) = G₀ (Fin.castAdd b r) :=
          fun r ↦ by
            dsimp only [partialForm]
            split_ifs with hr
            · rfl
            · exact absurd r.isLt hr
            · rfl
        have hsum_cast : (∑ k : Fin a, W im k * partialForm m (Fin.castAdd b k)) =
            ∑ k : Fin a, W im k * G₀ (Fin.castAdd b k) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hcast r]
        rw [hsum_cast, ← hW_eq im]
        dsimp only [G₀]
        rw [parabolicBlockForms_natAdd]
        have h0 : (∑ j : Fin a, (0 : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) K))
            im j * F (Fin.castAdd b j)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ zero_mul _
        rw [h0, add_zero]
        simp only [↓reduceIte]
      · rw [Function.update_of_ne hk]
        dsimp only [partialForm]
        split_ifs <;> first | rfl | omega | (exfalso; apply hk; ext; simp [im]; omega)
    rw [him_eq]
    refine update_fin_sum_add hn hd_pos (Fin.natAdd a im) a (Fin.castAdd b)
      (fun r h ↦ by have := congrArg Fin.val h; simp at this; omega)
      (W im) (fun r ↦ by rw [hd₂ im, hd₁ r]; exact hW_hom im r)
      (fun r ↦ by rw [hd₂ im, hd₁ r]; exact hd₁₂) (partialForm m)
  rw [← hpb]
  have hrec : ∀ m ≤ b,
      multivariateResultant hn hd_pos (partialForm m) =
        multivariateResultant hn hd_pos G₀ := fun m hm ↦ by
    induction m with
    | zero => rw [hp0]
    | succ m ih => rw [hp_step m (Nat.lt_of_succ_le hm), ih (Nat.le_of_succ_le hm)]
  exact hrec b le_rfl

/-- **Graded parabolic block action theorem**: for `a + b ≥ 1` forms over any commutative ring `R`
where the first `a` forms have degree `d₁` and the last `b` forms have degree `d₂` with `d₁ ≤ d₂`,
acting by `(A, U, D)` (`A : Matrix (Fin a) (Fin a) R`, `D : Matrix (Fin b) (Fin b) R`, and
`U i j` homogeneous of degree `d₂ - d₁`) scales `multivariateResultant` by
`A.det ^ (d₁ ^ (a - 1) * d₂ ^ b) * D.det ^ (d₁ ^ a * d₂ ^ (b - 1))`. -/
theorem multivariateResultant_parabolicBlockAction {a b d₁ d₂ : ℕ} (hn : 1 ≤ a + b)
    {d : Fin (a + b) → ℕ} (hd₁ : ∀ i : Fin a, d (Fin.castAdd b i) = d₁)
    (hd₂ : ∀ i : Fin b, d (Fin.natAdd a i) = d₂) (hd₁₂ : d₁ ≤ d₂) (hd_pos : ∀ k, 1 ≤ d k)
    {R : Type*} [CommRing R] (A : Matrix (Fin a) (Fin a) R)
    (U : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) R))
    (hU : ∀ i j, (U i j).IsHomogeneous (d₂ - d₁))
    (D : Matrix (Fin b) (Fin b) R)
    (F : Fin (a + b) → MvPolynomial (Fin (a + b)) R) :
    multivariateResultant hn hd_pos (parabolicBlockForms A U D F) =
      A.det ^ (d₁ ^ (a - 1) * d₂ ^ b) * D.det ^ (d₁ ^ a * d₂ ^ (b - 1)) *
        multivariateResultant hn hd_pos F := by
  let UVar := { α : Fin (a + b) →₀ ℕ // Finsupp.degree α = d₂ - d₁ }
  let V := ResultantVar (a + b) d ⊕ (Fin a × Fin a) ⊕ (Fin b × Fin b) ⊕ (Fin b × Fin a × UVar)
  let F_u : Fin (a + b) → MvPolynomial (Fin (a + b)) (MvPolynomial V ℤ) :=
    fun k ↦ MvPolynomial.map (rename (Sum.inl : ResultantVar (a + b) d → V)).toRingHom
      (univHomogPoly (a + b) d ℤ k)
  let A_u : Matrix (Fin a) (Fin a) (MvPolynomial V ℤ) :=
    Matrix.of fun i j ↦ X (Sum.inr (Sum.inl (i, j)))
  let D_u : Matrix (Fin b) (Fin b) (MvPolynomial V ℤ) :=
    Matrix.of fun i j ↦ X (Sum.inr (Sum.inr (Sum.inl (i, j))))
  let U_u : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) (MvPolynomial V ℤ)) :=
    Matrix.of fun i j ↦ ∑ α : UVar, monomial α.1 (X (Sum.inr (Sum.inr (Sum.inr (i, j, α)))))
  have hU_u : ∀ i j, (U_u i j).IsHomogeneous (d₂ - d₁) := fun i j ↦
    IsHomogeneous.sum _ _ _ fun α _ ↦
      isHomogeneous_monomial (X (Sum.inr (Sum.inr (Sum.inr (i, j, α)))))
        (by simpa [Finsupp.degree_eq_weight_one] using α.2)
  let Δ_Z : MvPolynomial V ℤ :=
    multivariateResultant hn hd_pos (parabolicBlockForms A_u U_u D_u F_u) -
      A_u.det ^ (d₁ ^ (a - 1) * d₂ ^ b) * D_u.det ^ (d₁ ^ a * d₂ ^ (b - 1)) *
        multivariateResultant hn hd_pos F_u
  have hΔ : Δ_Z = 0 := by
    let K := AlgebraicClosure ℚ
    apply MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
    rw [map_zero]
    let D_poly : MvPolynomial V K :=
      (Matrix.of fun i j : Fin a ↦ (X (Sum.inr (Sum.inl (i, j))) : MvPolynomial V K)).det
    have hD_ne : D_poly ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by
      let u₁ : V → K := Sum.elim (fun _ ↦ 0) (Sum.elim (fun q ↦ if q.1 = q.2 then 1 else 0)
        (fun _ ↦ 0))
      have h1 := congrArg (eval u₁) h0
      rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply] at h1
      have hmat' : (Matrix.of fun i j : Fin a ↦
          (X (Sum.inr (Sum.inl (i, j))) : MvPolynomial V K)).map (eval u₁) = 1 := by
        ext i j; simp [u₁, Matrix.one_apply]
      rw [hmat'] at h1; simp at h1)
    apply mul_left_cancel₀ hD_ne; rw [mul_zero]
    apply MvPolynomial.funext; intro u
    rw [map_mul, map_zero]
    by_cases hDu : eval u D_poly = 0
    · rw [hDu, zero_mul]
    · rw [mul_eq_zero]; right
      let φK : MvPolynomial V ℤ →+* K :=
        (eval u).comp (MvPolynomial.map (Int.castRingHom K))
      let F_K : Fin (a + b) → MvPolynomial (Fin (a + b)) K :=
        fun k ↦ MvPolynomial.map (eval (u ∘ Sum.inl)) (univHomogPoly (a + b) d K k)
      let A_K : Matrix (Fin a) (Fin a) K :=
        Matrix.of fun i j ↦ u (Sum.inr (Sum.inl (i, j)))
      let D_K : Matrix (Fin b) (Fin b) K :=
        Matrix.of fun i j ↦ u (Sum.inr (Sum.inr (Sum.inl (i, j))))
      let U_K : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) K) :=
        Matrix.of fun i j ↦ MvPolynomial.map φK (U_u i j)
      have hev_Fu : ∀ k, MvPolynomial.map φK (F_u k) = F_K k := fun k ↦ by
        ext α
        simp only [F_u, F_K, coeff_map, MvPolynomial.map_map, φK, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        by_cases hα : Finsupp.degree α = d k
        · simp [coeff_univHomogPoly, hα]
        · simp [coeff_univHomogPoly, hα]
      have hev_Au : A_u.map φK = A_K := by ext i j; simp [A_u, A_K, φK]
      have hev_Du : D_u.map φK = D_K := by ext i j; simp [D_u, D_K, φK]
      have hev_blk : ∀ k, MvPolynomial.map φK (parabolicBlockForms A_u U_u D_u F_u k) =
          parabolicBlockForms A_K U_K D_K F_K k := fun k ↦ by
        obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
        rcases k' with i | i
        · simp [parabolicBlockForms_castAdd, map_sum, map_mul, hev_Fu, A_u, A_K, φK]
        · simp [parabolicBlockForms_natAdd, map_sum, map_mul, hev_Fu, D_u, D_K, U_K, φK]
      have hAK_det : A_K.det ≠ 0 := by
        dsimp only [D_poly] at hDu
        rwa [RingHom.map_det, RingHom.mapMatrix_apply, show
          (Matrix.of fun i j : Fin a ↦ (X (Sum.inr (Sum.inl (i, j))) : MvPolynomial V K)).map
            (eval u) = A_K from by ext i j; simp [A_K]] at hDu
      change φK Δ_Z = 0
      dsimp only [Δ_Z]
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, RingHom.map_det, RingHom.mapMatrix_apply,
        RingHom.map_det, RingHom.mapMatrix_apply, hev_Au, hev_Du,
        map_multivariateResultant, map_multivariateResultant,
        show (fun k ↦ MvPolynomial.map φK (parabolicBlockForms A_u U_u D_u F_u k)) =
          parabolicBlockForms A_K U_K D_K F_K from _root_.funext hev_blk,
        show (fun k ↦ MvPolynomial.map φK (F_u k)) = F_K from _root_.funext hev_Fu,
        multivariateResultant_parabolicBlockAction_field hn hd₁ hd₂ hd₁₂ hd_pos K A_K hAK_det
          U_K (fun i j ↦ (hU_u i j).map φK) D_K F_K,
        sub_self]
  let F_hom : Fin (a + b) → MvPolynomial (Fin (a + b)) R :=
    fun k ↦ homogeneousComponent (d k) (F k)
  let evZ : MvPolynomial V ℤ →+* R :=
    eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun v ↦ (F_hom v.1).coeff v.2.1)
        (Sum.elim (fun q ↦ A q.1 q.2)
          (Sum.elim (fun q ↦ D q.1 q.2) (fun q ↦ (U q.1 q.2.1).coeff q.2.2.1))))
  have hevF : ∀ k, MvPolynomial.map evZ (F_u k) = F_hom k := fun k ↦ by
    ext α
    simp only [F_u, coeff_map, MvPolynomial.map_map]
    by_cases hα : Finsupp.degree α = d k
    · simp [coeff_univHomogPoly, hα, evZ]
    · rw [coeff_univHomogPoly]
      simp only [hα, ↓reduceDIte, map_zero]
      symm; dsimp only [F_hom]
      exact (homogeneousComponent_isHomogeneous (d k) (F k)).coeff_eq_zero
        (by simpa [Finsupp.degree_eq_weight_one] using hα)
  have hevA : A_u.map evZ = A := by ext i j; simp [A_u, evZ]
  have hevD : D_u.map evZ = D := by ext i j; simp [D_u, evZ]
  have hevU : ∀ i j, MvPolynomial.map evZ (U_u i j) = U i j := fun i j ↦ by
    ext α
    simp only [U_u, Matrix.of_apply, map_sum, MvPolynomial.map_monomial, coeff_sum,
      coeff_monomial, evZ, eval₂Hom_X']
    by_cases hα : Finsupp.degree α = d₂ - d₁
    · rw [Finset.sum_eq_single ⟨α, hα⟩]
      · simp
      · intro β _ hβα
        have hne : β.1 ≠ α := fun h ↦ hβα (Subtype.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · exact ((hU i j).coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hα)).symm
      · intro β _; simp [show β.1 ≠ α from fun h ↦ hα (h ▸ β.2)]
  have hev_blk : ∀ k, MvPolynomial.map evZ (parabolicBlockForms A_u U_u D_u F_u k) =
      parabolicBlockForms A U D F_hom k := fun k ↦ by
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    rcases k' with i | i
    · simp [parabolicBlockForms_castAdd, map_sum, map_mul, hevF, A_u, evZ]
    · simp [parabolicBlockForms_natAdd, map_sum, map_mul, hevF, hevU, D_u, evZ]
  have hspec := congrArg evZ hΔ
  rw [map_zero] at hspec
  dsimp only [Δ_Z] at hspec
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.map_det, RingHom.mapMatrix_apply, hevA, hevD,
    map_multivariateResultant, map_multivariateResultant,
    show (fun k ↦ MvPolynomial.map evZ (parabolicBlockForms A_u U_u D_u F_u k)) =
      parabolicBlockForms A U D F_hom from _root_.funext hev_blk,
    show (fun k ↦ MvPolynomial.map evZ (F_u k)) = F_hom from _root_.funext hevF,
    sub_eq_zero] at hspec
  have hhom_blk : parabolicBlockForms A U D F_hom =
      fun k ↦ homogeneousComponent (d k) (parabolicBlockForms A U D F k) := by
    funext k
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    rcases k' with i | i
    · simp only [finSumFinEquiv_apply_left, parabolicBlockForms_castAdd, map_sum, F_hom]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hd₁ i, hd₁ j, homogeneousComponent_C_mul]
    · simp only [finSumFinEquiv_apply_right, parabolicBlockForms_natAdd, map_add, map_sum, F_hom]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hd₂ i, hd₂ j, homogeneousComponent_C_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hd₂ i, hd₁ j, isHomogeneous_mul_homogeneousComponent hd₁₂ (hU i j) (F (Fin.castAdd b j))]
  have hres_hom : ∀ G : Fin (a + b) → MvPolynomial (Fin (a + b)) R,
      multivariateResultant hn hd_pos (fun k ↦ homogeneousComponent (d k) (G k)) =
        multivariateResultant hn hd_pos G := fun G ↦ by
    simp only [multivariateResultant_def]
    congr 1; apply MvPolynomial.algHom_ext; intro v
    simp only [evalResultantCoeffs, aeval_X, coeff_homogeneousComponent, v.2.2, ↓reduceIte]
  rw [← hres_hom (parabolicBlockForms A U D F), ← hhom_blk, hspec, hres_hom F]

end ParabolicBlockAction

/-! ### 3. Bridge to `GLParabolic` (`upperBlock_isUnit_diag`) -/

section GLParabolicBridge

/-- For any block upper-triangular `g : Matrix.GeneralLinearGroup (Fin (a + b)) R`
(`hg : ∀ i j, g.1 (Fin.natAdd a i) (Fin.castAdd b j) = 0`), the graded parabolic block action
by `(g_AA, U, g_DD)` scales `multivariateResultant` by a **unit** in `R`, and therefore preserves
vanishing of the resultant. -/
theorem multivariateResultant_glParabolic_isUnit_scaling {a b d₁ d₂ : ℕ} (hn : 1 ≤ a + b)
    {d : Fin (a + b) → ℕ} (hd₁ : ∀ i : Fin a, d (Fin.castAdd b i) = d₁)
    (hd₂ : ∀ i : Fin b, d (Fin.natAdd a i) = d₂) (hd₁₂ : d₁ ≤ d₂) (hd_pos : ∀ k, 1 ≤ d k)
    {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin (a + b)) R)
    (hg : ∀ (i : Fin b) (j : Fin a), g.1 (Fin.natAdd a i) (Fin.castAdd b j) = 0)
    (U : Matrix (Fin b) (Fin a) (MvPolynomial (Fin (a + b)) R))
    (hU : ∀ i j, (U i j).IsHomogeneous (d₂ - d₁))
    (F : Fin (a + b) → MvPolynomial (Fin (a + b)) R) :
    ∃ u : Rˣ,
      multivariateResultant hn hd_pos
          (parabolicBlockForms (g.1.submatrix (Fin.castAdd b) (Fin.castAdd b)) U
            (g.1.submatrix (Fin.natAdd a) (Fin.natAdd a)) F) =
        (u : R) * multivariateResultant hn hd_pos F := by
  rcases RepresentationTheory.PSHAlgebra.upperBlock_isUnit_diag g hg with ⟨hA, hD⟩
  obtain ⟨uA, huA⟩ := hA
  obtain ⟨uD, huD⟩ := hD
  refine ⟨uA ^ (d₁ ^ (a - 1) * d₂ ^ b) * uD ^ (d₁ ^ a * d₂ ^ (b - 1)), ?_⟩
  rw [multivariateResultant_parabolicBlockAction hn hd₁ hd₂ hd₁₂ hd_pos _ U hU _ F]
  simp [huA, huD]

/-- Specialization to `a = 1` bridging `Fin.natAdd 1` with `Fin.succ`: a `1 × 1` top block
and `b × b` bottom block with `Fin.succ` indexing. -/
theorem multivariateResultant_glParabolic_succ_eq_zero_iff {b d₁ d₂ : ℕ}
    {d : Fin (1 + b) → ℕ} (hd₁ : d 0 = d₁)
    (hd₂ : ∀ i : Fin b, d (Fin.cast (Nat.add_comm b 1) i.succ) = d₂)
    (hd₁₂ : d₁ ≤ d₂) (hd_pos : ∀ k, 1 ≤ d k) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin (1 + b)) R)
    (hg : ∀ i : Fin b, g.1 (Fin.natAdd 1 i) (Fin.castAdd b 0) = 0)
    (U : Matrix (Fin b) (Fin 1) (MvPolynomial (Fin (1 + b)) R))
    (hU : ∀ i j, (U i j).IsHomogeneous (d₂ - d₁))
    (F : Fin (1 + b) → MvPolynomial (Fin (1 + b)) R) :
    multivariateResultant (by omega) hd_pos
        (parabolicBlockForms (g.1.submatrix (Fin.castAdd b) (Fin.castAdd b)) U
          (g.1.submatrix (Fin.natAdd 1) (Fin.natAdd 1)) F) = 0 ↔
      multivariateResultant (by omega) hd_pos F = 0 := by
  have hd₁' : ∀ i : Fin 1, d (Fin.castAdd b i) = d₁ := fun i ↦ by
    fin_cases i; exact hd₁
  have hd₂' : ∀ i : Fin b, d (Fin.natAdd 1 i) = d₂ := fun i ↦ by
    have hsucc : Fin.natAdd 1 i = Fin.cast (Nat.add_comm b 1) i.succ :=
      Fin.ext (by simp [Nat.add_comm])
    rw [hsucc]; exact hd₂ i
  obtain ⟨u, hu⟩ := multivariateResultant_glParabolic_isUnit_scaling (by omega) hd₁' hd₂' hd₁₂
    hd_pos g (fun i j ↦ by fin_cases j; exact hg i) U hU F
  rw [hu]
  exact ⟨fun h ↦ by
    have h1 := congrArg ((u⁻¹ : Rˣ).1 * ·) h
    simpa [← mul_assoc] using h1,
    fun h ↦ by simp [h]⟩

end GLParabolicBridge

/-! ### 4. Concrete Non-Degenerate Witness over `ℤ` -/

-- Non-degenerate witness over `ℤ` with `a = 1, b = 1, d₁ = 1, d₂ = 2` (`d₂ - d₁ = 1`):
-- `F = (X 0, X 1 ^ 2)`, `A = !![3]`, `D = !![2]`, and non-constant linear `U = !![X 0 + 2 * X 1]`.
-- By `multivariateResultant_parabolicBlockAction`, the resultant scales by
-- `3 ^ (1^0 * 2^1) * 2 ^ (1^1 * 2^0) = 9 * 2 = 18`.
example :
    let d : Fin (1 + 1) → ℕ := fun i ↦ if i = 0 then 1 else 2
    let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 3
    let D : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 2
    let U : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin (1 + 1)) ℤ) :=
      Matrix.of fun _ _ ↦ X 0 + 2 * X 1
    let F : Fin (1 + 1) → MvPolynomial (Fin (1 + 1)) ℤ :=
      fun i ↦ if i = 0 then X 0 else X 1 ^ 2
    multivariateResultant (n := 1 + 1) (by decide) (d := d) (fun k ↦ by fin_cases k <;> decide)
        (parabolicBlockForms A U D F) = 18 := by
  intro d A D U F
  have hd₁ : ∀ i : Fin 1, d (Fin.castAdd 1 i) = 1 := fun i ↦ by fin_cases i; rfl
  have hd₂ : ∀ i : Fin 1, d (Fin.natAdd 1 i) = 2 := fun i ↦ by fin_cases i; rfl
  have hU : ∀ i j, (U i j).IsHomogeneous (2 - 1) := fun i j ↦ by
    dsimp only [U, Matrix.of_apply]
    exact (isHomogeneous_X ℤ 0).add ((isHomogeneous_X ℤ 1).C_mul 2)
  have hF_eq : F = fun k : Fin (1 + 1) ↦ (X k : MvPolynomial (Fin (1 + 1)) ℤ) ^ d k := by
    funext k; fin_cases k <;> simp [F, d]
  rw [multivariateResultant_parabolicBlockAction (by decide) hd₁ hd₂ (by decide)
    (fun k ↦ by fin_cases k <;> decide) A U hU D F, hF_eq, multivariateResultant_X_pow]
  norm_num [A, D, Matrix.det_fin_one]

end Discovery
