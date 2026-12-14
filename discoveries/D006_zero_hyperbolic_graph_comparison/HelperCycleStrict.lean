import HelperBase
import HelperCycleLimit
import Mathlib.Tactic

namespace CycleReduction

variable {n : ℕ} {X : Type*} [PseudoMetricSpace X]

-- Attach a new twig of length ε/2 to each labelled point, including repeated labels.
@[instance_reducible] private noncomputable def twig (f : Fin n → X) (ε : ℝ) (hε : 0 < ε) :
    MetricSpace (Fin n) where
  dist i j := if i = j then 0 else dist (f i) (f j) + ε
  dist_self i := ite_eq_left rfl
  dist_comm i j := by
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h, dist_comm (f i)]
  dist_triangle i j k := by
    have := dist_triangle (f i) (f j) (f k)
    have h₁ : 0 ≤ dist (f i) (f j) := dist_nonneg
    have h₂ : 0 ≤ dist (f j) (f k) := dist_nonneg
    split_ifs <;> subst_vars <;> first | contradiction | (simp only [dist_self] at *; linarith) | linarith
  eq_of_dist_eq_zero := by
    intro i j h
    split at h
    · assumption
    · linarith [dist_nonneg (x := f i) (y := f j)]

private lemma twig_dist (f : Fin n → X) {ε : ℝ} (hε : 0 < ε) {i j : Fin n} (h : i ≠ j) :
    letI := twig f ε hε
    dist i j = dist (f i) (f j) + ε := by
  change (if i = j then 0 else dist (f i) (f j) + ε) = _
  rw [ite_eq_right h]

private lemma twig_zero (f : Fin n → X) (hX : IsZeroHyperbolic X) {ε : ℝ} (hε : 0 < ε) :
    letI := twig f ε hε
    IsZeroHyperbolic (Fin n) := by
  let _ := twig f ε hε
  intro a b c d
  by_cases hab : a = b
  · subst b
    rw [dist_self, zero_add]
    exact le_max_of_le_left (dist_triangle_left _ _ _)
  by_cases hcd : c = d
  · subst d
    rw [dist_self, add_zero]
    exact le_max_of_le_left (dist_triangle_right _ _ _)
  by_cases hac : a = c
  · subst c
    exact le_max_of_le_right (by rw [dist_comm b a, add_comm])
  by_cases had : a = d
  · subst d
    exact le_max_of_le_left (by rw [dist_comm c a, dist_comm b a, add_comm])
  by_cases hbc : b = c
  · subst c
    exact le_max_of_le_left le_rfl
  by_cases hbd : b = d
  · subst d
    exact le_max_of_le_right (by rw [dist_comm c b])
  rw [twig_dist f hε hab, twig_dist f hε hcd, twig_dist f hε hac, twig_dist f hε hbd,
    twig_dist f hε had, twig_dist f hε hbc]
  rcases le_max_iff.mp (hX (f a) (f b) (f c) (f d)) with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

def StrictModel (n : ℕ) : Prop :=
  ∀ (Y : Type) [MetricSpace Y], IsZeroHyperbolic Y →
    ∀ f : Fin n → Y, Function.Injective f →
    (∀ i j k, i ≠ j → j ≠ k → dist (f i) (f k) < dist (f i) (f j) + dist (f j) (f k)) →
    ∃ g : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i j, (cycleGraph n).Adj i j → dist (g i) (g j) ≤ dist (f i) (f j)) ∧
      (∀ i j, dist (f i) (f j) ≤ dist (g i) (g j))

theorem approximate (h : StrictModel n) (hX : IsZeroHyperbolic X) (f : Fin n → X)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i j, (cycleGraph n).Adj i j → dist (g i) (g j) ≤ dist (f i) (f j) + ε) ∧
      (∀ i j, dist (f i) (f j) ≤ dist (g i) (g j)) := by
  let _ := twig f ε hε
  have strict (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) :
      dist i k < dist i j + dist j k := by
    rw [twig_dist f hε hij, twig_dist f hε hjk]
    by_cases hik : i = k
    · subst k
      rw [dist_self]
      linarith [dist_nonneg (x := f i) (y := f j), dist_nonneg (x := f j) (y := f i)]
    rw [twig_dist f hε hik]
    linarith [dist_triangle (f i) (f j) (f k)]
  obtain ⟨g, he, hd⟩ := h (Fin n) (twig_zero f hX hε) id Function.injective_id strict
  refine ⟨g, fun i j e => ?_, fun i j => ?_⟩
  · exact (he i j e).trans_eq (twig_dist f hε e.1)
  · by_cases hij : i = j
    · subst j; simp
    exact le_trans (le_of_lt (lt_add_of_pos_right _ hε)) ((twig_dist f hε hij).symm.le.trans (hd i j))

theorem comparison_of_strict (hn : 4 ≤ n) (h : StrictModel n) (hX : IsZeroHyperbolic X) :
    MeetsComparison (cycleGraph n) X := by
  intro f
  obtain ⟨g, he, hd⟩ := cycle_limit hn f (approximate h hX f)
  exact ⟨2, g, he, fun i j _ _ => hd i j⟩

end CycleReduction
