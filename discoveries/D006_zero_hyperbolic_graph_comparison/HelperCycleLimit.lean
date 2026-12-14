import HelperGraphClass
import Mathlib

open Filter Topology

theorem cycle_limit {n : ℕ} (hn : 4 ≤ n) {X : Type*} [PseudoMetricSpace X]
    (f : Fin n → X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i j, (cycleGraph n).Adj i j → dist (g i) (g j) ≤ dist (f i) (f j) + ε) ∧
      (∀ i j, dist (f i) (f j) ≤ dist (g i) (g j))) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i j, (cycleGraph n).Adj i j → dist (g i) (g j) ≤ dist (f i) (f j)) ∧
      (∀ i j, dist (f i) (f j) ≤ dist (g i) (g j)) := by
  haveI : NeZero n := ⟨by omega⟩
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  choose p hp hd using fun k : ℕ => h (ε k) (by unfold ε; positivity)
  let q (k : ℕ) (i : Fin n) := p k i - p k 0
  obtain ⟨R, hR⟩ := (Set.finite_range
    (fun a : Fin n × Fin n => dist (f a.1) (f a.2) + 1)).bddAbove
  have hR' (i j : Fin n) : dist (f i) (f j) + 1 ≤ R := hR ⟨(i, j), rfl⟩
  have hpos : 0 ≤ R := le_trans (by positivity) (hR' 0 0)
  have bounded (k : ℕ) : q k ∈ Metric.closedBall 0 ((n : ℝ) * R) := by
    have aux (m : ℕ) (hm : m < n) : dist (p k 0) (p k ⟨m, hm⟩) ≤ (m : ℝ) * R := by
      induction m with
      | zero => simp [show (⟨0, hm⟩ : Fin n) = 0 from rfl]
      | succ m ih =>
        let i : Fin n := ⟨m, by omega⟩
        let j : Fin n := ⟨m + 1, hm⟩
        have hadj : (cycleGraph n).Adj i j := by
          have he : i + (⟨1, by omega⟩ : Fin n) = j := by
            ext
            simp [i, j, Fin.add_def, Nat.mod_eq_of_lt hm]
          rw [← he]
          exact cycleGraph_adj_succ hn i
        have heps : ε k ≤ 1 := by
          unfold ε
          exact div_le_self zero_le_one (by simp)
        calc
          _ ≤ dist (p k 0) (p k i) + dist (p k i) (p k j) := dist_triangle _ _ _
          _ ≤ (m : ℝ) * R + R := add_le_add (ih i.isLt)
            ((hp k i j hadj).trans ((add_le_add_right heps _).trans (hR' i j)))
          _ = _ := by push_cast; ring
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change ‖p k i - p k 0‖ ≤ _
    rw [← dist_eq_norm, dist_comm]
    exact (aux i.val i.isLt).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr i.isLt.le) hpos)
  obtain ⟨g, _, φ, hφ, hg⟩ := (isCompact_closedBall _ _).tendsto_subseq bounded
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim (i j : Fin n) :
      Tendsto (fun k => dist (p (φ k) i) (p (φ k) j)) atTop (𝓝 (dist (g i) (g j))) := by
    simpa only [Function.comp_apply, q, dist_sub_right] using
      (tendsto_pi_nhds.mp hg i).dist (tendsto_pi_nhds.mp hg j)
  refine ⟨g, ?_, ?_⟩
  · intro i j hij
    have up := (tendsto_const_nhds (x := dist (f i) (f j))).add (hε.comp hφ.tendsto_atTop)
    rw [add_zero] at up
    exact le_of_tendsto_of_tendsto' (lim i j) up (fun k => hp (φ k) i j hij)
  · intro i j
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (lim i j) (fun k => hd (φ k) i j)

#print axioms cycle_limit
