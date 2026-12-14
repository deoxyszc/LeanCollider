import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HelperMatch

open scoped BigOperators

/-- For nonnegative real numbers on a finite set, the sum of squares is at most
the square of the sum. -/
lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, (f x) ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hih : ∑ x ∈ s, (f x) ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hprod : 0 ≤ f a * ∑ x ∈ s, f x := mul_nonneg ha0 hs0
    have hsq : (f a + ∑ x ∈ s, f x) ^ 2 =
        (f a) ^ 2 + 2 * (f a * ∑ x ∈ s, f x) + (∑ x ∈ s, f x) ^ 2 := by ring
    linarith

/-- In a probability distribution on a finite type whose collision probability
`∑ j, (q j)^2` is at least `1 - d^2` with `2 * d^2 < 1`, the maximum entry `q j₀`
strictly exceeds `1 / 2` and satisfies `2 * q j₀ - 1 ≥ √(1 - 2 * d^2)`. -/
lemma row_max_bound {α : Type*} [Fintype α] [DecidableEq α]
    (q : α → ℝ) (d : ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1)
    (hq_sq : 1 - d ^ 2 ≤ ∑ j, (q j) ^ 2)
    (hd : 2 * d ^ 2 < 1) :
    ∃ j₀ : α, Real.sqrt (1 - 2 * d ^ 2) ≤ 2 * q j₀ - 1 ∧ (1 : ℝ) / 2 < q j₀ := by
  have hne : (Finset.univ : Finset α).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hq_sum
    linarith
  obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image Finset.univ q hne
  have hsq_le_max : ∑ j, (q j) ^ 2 ≤ q j₀ := by
    calc
      ∑ j, (q j) ^ 2 ≤ ∑ j, q j₀ * q j := by
        apply Finset.sum_le_sum
        intro j _
        have hj : q j ≤ q j₀ := hj₀_max j (Finset.mem_univ j)
        have h0 : 0 ≤ q j := hq_nonneg j
        nlinarith
      _ = q j₀ * ∑ j, q j := by rw [← Finset.mul_sum]
      _ = q j₀ := by rw [hq_sum, mul_one]
  have hhalf : (1 : ℝ) / 2 < q j₀ := by linarith
  have hsplit_sum : ∑ j ∈ Finset.univ.erase j₀, q j = 1 - q j₀ := by
    have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ j₀)
    linarith
  have hsplit_sq :
      ∑ j, (q j) ^ 2 = (q j₀) ^ 2 + ∑ j ∈ Finset.univ.erase j₀, (q j) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j => (q j) ^ 2) (Finset.mem_univ j₀)).symm
  have hrem_sq : ∑ j ∈ Finset.univ.erase j₀, (q j) ^ 2 ≤ (1 - q j₀) ^ 2 := by
    rw [← hsplit_sum]
    exact sum_sq_le_sq_sum (Finset.univ.erase j₀) q (fun j _ => hq_nonneg j)
  have hident : 2 * ((q j₀) ^ 2 + (1 - q j₀) ^ 2) = (2 * q j₀ - 1) ^ 2 + 1 := by ring
  have hquad : 1 - 2 * d ^ 2 ≤ (2 * q j₀ - 1) ^ 2 := by linarith
  have hsqrt : Real.sqrt (1 - 2 * d ^ 2) ≤ 2 * q j₀ - 1 :=
    (Real.sqrt_le_iff).2 ⟨by linarith, hquad⟩
  exact ⟨j₀, hsqrt, hhalf⟩

/-- Matching lemma (strong form) for doubly stochastic real matrices: if every row
has collision probability `∑ j, (p i j)^2 ≥ 1 - d^2` with `2 * d^2 < 1`, then there
exists a permutation `σ` such that every matched entry satisfies
`2 * p i (σ i) - 1 ≥ √(1 - 2 * d^2)` and `p i (σ i) > 1 / 2`. -/
theorem exists_perm_match_strong {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : α → α → ℝ) (d : ℝ)
    (hp_nonneg : ∀ i j, 0 ≤ p i j)
    (hp_row : ∀ i, ∑ j, p i j = 1)
    (hp_col : ∀ j, ∑ i, p i j = 1)
    (hp_sq : ∀ i, 1 - d ^ 2 ≤ ∑ j, (p i j) ^ 2)
    (hd : 2 * d ^ 2 < 1) :
    ∃ σ : Equiv.Perm α,
      ∀ i, Real.sqrt (1 - 2 * d ^ 2) ≤ 2 * p i (σ i) - 1 ∧ (1 : ℝ) / 2 < p i (σ i) := by
  have hrow : ∀ i, ∃ j, Real.sqrt (1 - 2 * d ^ 2) ≤ 2 * p i j - 1 ∧ (1 : ℝ) / 2 < p i j :=
    fun i => row_max_bound (p i) d (hp_nonneg i) (hp_row i) (hp_sq i) hd
  choose f hf_bound hf_half using hrow
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    by_contra hne
    have hpair : p i₁ (f i₁) + p i₂ (f i₁) ≤ ∑ i, p i (f i₁) := by
      have hsub : ({i₁, i₂} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp_nonneg i (f i₁))
      rwa [Finset.sum_pair hne] at hle
    have h1 : (1 : ℝ) / 2 < p i₁ (f i₁) := hf_half i₁
    have h2 : (1 : ℝ) / 2 < p i₂ (f i₁) := by
      rw [hEq]
      exact hf_half i₂
    have hcol : ∑ i, p i (f i₁) = 1 := hp_col (f i₁)
    linarith
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  exact ⟨Equiv.ofBijective f hf_bij, fun i => ⟨hf_bound i, hf_half i⟩⟩

/-- Matching lemma for doubly stochastic real matrices: if every row has
`∑ j, (p i j)^2 ≥ 1 - d^2` with `2 * d^2 < 1`, then there exists a permutation `σ`
such that `∀ i, √(1 - 2 * d^2) ≤ 2 * p i (σ i) - 1`. -/
theorem exists_perm_match {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : α → α → ℝ) (d : ℝ)
    (hp_nonneg : ∀ i j, 0 ≤ p i j)
    (hp_row : ∀ i, ∑ j, p i j = 1)
    (hp_col : ∀ j, ∑ i, p i j = 1)
    (hp_sq : ∀ i, 1 - d ^ 2 ≤ ∑ j, (p i j) ^ 2)
    (hd : 2 * d ^ 2 < 1) :
    ∃ σ : Equiv.Perm α, ∀ i, Real.sqrt (1 - 2 * d ^ 2) ≤ 2 * p i (σ i) - 1 := by
  obtain ⟨σ, hσ⟩ := exists_perm_match_strong p d hp_nonneg hp_row hp_col hp_sq hd
  exact ⟨σ, fun i => (hσ i).1⟩

/-- Equivalent lower bound on each matched entry `p i (σ i)`. -/
lemma entry_ge_of_two_mul_sub_one_ge {t d : ℝ}
    (h : Real.sqrt (1 - 2 * d ^ 2) ≤ 2 * t - 1) :
    (1 + Real.sqrt (1 - 2 * d ^ 2)) / 2 ≤ t := by
  linarith

end HelperMatch
