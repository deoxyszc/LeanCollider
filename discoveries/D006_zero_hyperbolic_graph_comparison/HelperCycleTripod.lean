import HelperCycleBoundary
import HelperGeom

namespace CycleTripod

private lemma missing_leaf {n : ℕ} [NeZero n] (f : Fin n → UnitTripod)
    (S : Set (Fin n)) (hs : ∀ i, i ∈ S ↔ (f i).val = 0)
    (C : ((cycleGraph n).induce S).ConnectedComponent) :
    ∃ k : Fin 4, k ≠ 0 ∧ ∀ x : S, ((cycleGraph n).induce S).connectedComponentMk x = C →
      ∀ y, (cycleGraph n).Adj x.val y → (f y).val ≠ k := by
  by_contra! h
  obtain ⟨a, ha, u, hau, hu⟩ := h 1 (by decide)
  obtain ⟨b, hb, v, hbv, hv⟩ := h 2 (by decide)
  obtain ⟨c, hc, w, hcw, hw⟩ := h 3 (by decide)
  have ad (x y : Fin n) (hxy : (cycleGraph n).Adj x y) :
      ((-y) - -x).val = 1 ∨ ((-x) - -y).val = 1 := by
    simpa only [neg_sub_neg] using hxy.2
  have diff (x y : S) (s t : Fin n)
      (hx : ((cycleGraph n).induce S).connectedComponentMk x = C)
      (hy : ((cycleGraph n).induce S).connectedComponentMk y = C)
      (hs' : (f s).val ≠ 0) (ht' : (f t).val ≠ 0) (hne : (f s).val ≠ (f t).val) :
      ¬ (((s - x.val).val = 1 ∧ (t - y.val).val = 1) ∨
         ((x.val - s).val = 1 ∧ (y.val - t).val = 1)) := by
    have r := SimpleGraph.ConnectedComponent.eq.mp (hy.trans hx.symm)
    have ns := mt (hs s).mp hs'
    have nt := mt (hs t).mp ht'
    apply mt (b := s = t) _ (fun he => hne (he ▸ rfl))
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact cycle_exit_unique id Function.injective_id (G := cycleGraph n)
        (fun _ _ e => e.2.symm) x.property y.property ns nt r h1 h2
    · exact cycle_exit_unique Neg.neg neg_injective ad x.property y.property ns nt r
        (by simpa only [neg_sub_neg] using h1) (by simpa only [neg_sub_neg] using h2)
  have uv := diff a b u v ha hb (by rw [hu]; decide) (by rw [hv]; decide) (by rw [hu,hv]; decide)
  have uw := diff a c u w ha hc (by rw [hu]; decide) (by rw [hw]; decide) (by rw [hu,hw]; decide)
  have vw := diff b c v w hb hc (by rw [hv]; decide) (by rw [hw]; decide) (by rw [hv,hw]; decide)
  have au := hau.2
  have bv := hbv.2
  have cw := hcw.2
  tauto

-- The midpoint indexed by k is opposite vertex k.
private noncomputable def leaf (k : Fin 4) : ℝ × ℝ :=
  if k = 1 then (0, 0) else if k = 2 then (2, 0) else (1, Real.sqrt 3)

private noncomputable def mid (k : Fin 4) : ℝ × ℝ :=
  if k = 1 then (3/2, Real.sqrt 3 / 2) else if k = 2 then (1/2, Real.sqrt 3 / 2) else (1, 0)

private def sq (a b : ℝ × ℝ) := (a.1 - b.1)^2 + (a.2 - b.2)^2

private lemma leaf_sq (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) :
    sq (leaf a) (leaf b) = if a = b then 0 else 4 := by
  fin_cases a <;> fin_cases b <;> norm_num [sq, leaf] at *

private lemma mid_sq (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) :
    sq (mid a) (leaf b) = if b = a then 3 else 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [sq, mid, leaf] at * <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem unit_cycle (n : ℕ) [NeZero n] : MeetsComparison (cycleGraph n) UnitTripod := by
  classical
  intro f
  let S : Set (Fin n) := {x | (f x).val = 0}
  let G := (cycleGraph n).induce S
  choose k hk hd using missing_leaf f S (fun _ => Iff.rfl)
  let p (x : Fin n) := if h : (f x).val = 0 then mid (k (G.connectedComponentMk ⟨x, h⟩))
    else leaf (f x).val
  have mixed (x y : Fin n) (hx : (f x).val = 0) (hy : (f y).val ≠ 0) :
      dist (f x) (f y) ^ 2 ≤ sq (p x) (p y) ∧
      ((cycleGraph n).Adj x y → sq (p x) (p y) ≤ dist (f x) (f y) ^ 2) := by
    have hdist : dist (f x) (f y) = 1 := by simp [dist, tripodDist, hx, hy.symm]
    simp only [p, dite_eq_left hx, dite_eq_right hy, mid_sq _ _ (hk _) hy, hdist, one_pow]
    constructor
    · split <;> norm_num
    · intro e
      rw [ite_eq_right (hd _ ⟨x, hx⟩ rfl y e)]
  have bound (x y : Fin n) : dist (f x) (f y) ^ 2 ≤ sq (p x) (p y) ∧
      ((cycleGraph n).Adj x y → sq (p x) (p y) ≤ dist (f x) (f y) ^ 2) := by
    by_cases hx : (f x).val = 0 <;> by_cases hy : (f y).val = 0
    · have hdist : dist (f x) (f y) = 0 := by simp [dist, tripodDist, hx, hy]
      rw [hdist, zero_pow (by decide : 2 ≠ 0)]
      refine ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), fun e => ?_⟩
      have eq : G.connectedComponentMk ⟨x, hx⟩ = G.connectedComponentMk ⟨y, hy⟩ :=
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable e)
      have he : p x = p y := by simp only [p, dite_eq_left hx, dite_eq_left hy, eq]
      simp [he, sq]
    · exact mixed x y hx hy
    · rw [dist_comm, show sq (p x) (p y) = sq (p y) (p x) by unfold sq; ring]
      exact ⟨(mixed y x hy hx).1, fun h => (mixed y x hy hx).2 h.symm⟩
    · simp only [p, dite_eq_right hx, dite_eq_right hy, leaf_sq _ _ hx hy, dist, tripodDist, hx, hy]
      split <;> norm_num
  exact meetsComparison_of_prod2 p (fun x y e => (bound x y).2 e) (fun x y _ _ => (bound x y).1)

end CycleTripod
