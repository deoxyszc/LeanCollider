import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial

/-- **D-001 (Mathlib Round-Trip Cut)**:
Eliminating `Irreducible` between `FieldTheory.KummerPolynomial` and
`Analysis.Complex.Polynomial.Basic` proves that every real number has a real
`p`-th root for every odd prime `p`, without using the Intermediate Value Theorem. -/
theorem exists_odd_prime_root_real (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (a : ℝ) :
    ∃ b : ℝ, b ^ p = a := by
  by_contra h
  push Not at h
  have hirr : Irreducible (X ^ p - C a : ℝ[X]) :=
    irreducible_X_pow_sub_C_of_prime hp h
  have hdeg : (X ^ p - C a : ℝ[X]).natDegree ≤ 2 :=
    hirr.natDegree_le_two
  have hdeg_eq : (X ^ p - C a : ℝ[X]).natDegree = p := by
    rw [natDegree_sub_C, natDegree_X_pow]
  omega

#print axioms exists_odd_prime_root_real
