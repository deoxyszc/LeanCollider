import HelperBase
import Mathlib.Tactic

-- A connected vertex set in a cycle has at most one exit in each orientation.
lemma cycle_exit_unique {V : Type*} {G : SimpleGraph V} {S : Set V}
    {n : ℕ} [NeZero n]
    (p : V → Fin n) (hp : Function.Injective p)
    (had : ∀ x y, G.Adj x y → (p y - p x).val = 1 ∨ (p x - p y).val = 1)
    {a b u v : V} (ha : a ∈ S) (hb : b ∈ S) (hu : u ∉ S) (hv : v ∉ S)
    (hc : (G.induce S).Reachable ⟨b, hb⟩ ⟨a, ha⟩)
    (hau : (p u - p a).val = 1) (hbv : (p v - p b).val = 1) : u = v := by
  let r (x : V) := p x - p a
  have hr : Function.Injective r := fun _ _ h => hp (sub_left_inj.mp h)
  have ra : (r a).val = 0 := by simp [r]
  have step (x y : V) (h : (p y - p x).val = 1) :
      (r y).val = (r x).val + 1 ∨ ((r y).val = 0 ∧ (r x).val + 1 = n) := by
    rw [show p y - p x = r y - r x by dsimp [r]; abel, Fin.val_sub] at h
    by_cases hlt : n - (r x).val + (r y).val < n
    · rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  by_cases he : (r b).val = 0
  · have hab := hr (show r a = r b from Fin.ext (ra.trans he.symm))
    subst b
    exact hp (sub_left_inj.mp (Fin.ext (hau.trans hbv.symm)))
  have rv : (r v).val = (r b).val + 1 := by
    rcases step b v hbv with h | h
    · exact h
    · exact False.elim (hv (hr (Fin.ext (h.1.trans ra.symm)) ▸ ha))
  have avoid (x : S) : (r x).val ≠ 1 ∧ (r x).val ≠ (r b).val + 1 := by
    constructor
    · intro h
      exact hu ((hr (show r x = r u from Fin.ext (h.trans hau.symm))) ▸ x.property)
    · intro h
      exact hv ((hr (show r x = r v from Fin.ext (h.trans rv.symm))) ▸ x.property)
  have closed : ∀ {x y : S}, (G.induce S).Walk x y →
      0 < (r x).val → (r x).val ≤ (r b).val →
      0 < (r y).val ∧ (r y).val ≤ (r b).val := by
    intro x y w
    induction w with
    | nil => exact fun h k => ⟨h, k⟩
    | @cons x y z h _ ih =>
      intro hx hxb
      have ax := avoid x
      have ay := avoid y
      rcases had x y h with h | h
      · have := step x y h
        apply ih <;> omega
      · have := step y x h
        apply ih <;> omega
  obtain ⟨w⟩ := hc
  exact False.elim ((Nat.ne_of_gt (closed w (Nat.pos_of_ne_zero he) le_rfl).1) ra)

theorem no_tripod_minor_of_cycle {V : Type*} {G : SimpleGraph V}
    (h : IsCycleGraph G) : ¬ HasFusionMinor tripodGraph G := by
  obtain ⟨n, hn, ⟨e⟩⟩ := h
  let _ : NeZero n := ⟨by omega⟩
  rintro ⟨S, _, hd, hc, hedge, _⟩
  have out (i : Fin 4) (hi : i ≠ 0) := hedge 0 i (Or.inl ⟨rfl, hi⟩)
  obtain ⟨a, ha, u, hu, hau⟩ := out 1 (by decide)
  obtain ⟨b, hb, v, hv, hbv⟩ := out 2 (by decide)
  obtain ⟨c, hc', w, hw, hcw⟩ := out 3 (by decide)
  have ad (x y : V) (hxy : G.Adj x y) :
      (e y - e x).val = 1 ∨ (e x - e y).val = 1 := (e.map_rel_iff.mpr hxy).2.symm
  have rev (x y : V) (hxy : G.Adj x y) :
      (-e y - -e x).val = 1 ∨ (-e x - -e y).val = 1 := by
    simpa only [neg_sub_neg] using (ad x y hxy).symm
  have diff {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
      {x y s t : V} (hx : x ∈ S 0) (hy : y ∈ S 0) (hs : s ∈ S i) (ht : t ∈ S j) :
      ¬ (((e s - e x).val = 1 ∧ (e t - e y).val = 1) ∨
         ((e x - e s).val = 1 ∧ (e y - e t).val = 1)) := by
    have ns := Set.disjoint_left.mp (hd i 0 hi) hs
    have nt := Set.disjoint_left.mp (hd j 0 hj) ht
    have ne : s ≠ t := fun hst => Set.disjoint_left.mp (hd i j hij) hs (hst.symm ▸ ht)
    rintro (⟨hs', ht'⟩ | ⟨hs', ht'⟩)
    · exact ne (cycle_exit_unique e e.injective ad hx hy ns nt ((hc 0).preconnected _ _) hs' ht')
    · exact ne (cycle_exit_unique (fun z => -e z) (neg_injective.comp e.injective)
        rev hx hy ns nt ((hc 0).preconnected _ _)
        (by simpa only [neg_sub_neg] using hs') (by simpa only [neg_sub_neg] using ht'))
  have uv := diff (by decide) (by decide) (by decide) ha hb hu hv
  have vw := diff (by decide) (by decide) (by decide) hb hc' hv hw
  have uw := diff (by decide) (by decide) (by decide) ha hc' hu hw
  have au := ad a u hau
  have bv := ad b v hbv
  have cw := ad c w hcw
  tauto
