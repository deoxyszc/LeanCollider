import HelperBase
import HelperGraph
import HelperGraphClass
import Mathlib.Tactic

/-!
# Graph Classification `(4) → (5)` (Part 3: Chordal Graphs without `T_3` Minor)
-/

section CaseChordal

private lemma conn_triple_chordal {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {a b c : V}
    (hab : Γ.Adj a b) (hbc : Γ.Adj b c) :
    (Γ.induce (({a, b, c} : Finset V) : Set V)).Connected := by
  refine { nonempty := ⟨⟨b, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
  have hreach : ∀ z (hz : z ∈ ({a, b, c} : Finset V)),
      (Γ.induce (({a, b, c} : Finset V) : Set V)).Reachable ⟨z, hz⟩ ⟨b, by simp⟩ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact SimpleGraph.Adj.reachable (by exact hab)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hbc.symm)
  exact (hreach x hx).trans (hreach y hy).symm

/-- Helper: build an induced cycle `HasInducedCycle Γ k` from a function `g : Fin k → V`
satisfying `g` injective and `Γ.Adj (g i) (g j) ↔ (cycleGraph k).Adj i j`. -/
private lemma hasInducedCycle_of_fn {V : Type*} {Γ : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (g : Fin k → V) (hg_inj : Function.Injective g)
    (hg_adj : ∀ i j : Fin k, Γ.Adj (g i) (g j) ↔ (cycleGraph k).Adj i j) :
    HasInducedCycle Γ k :=
  ⟨hk, ⟨⟨g, hg_inj⟩, hg_adj⟩⟩

private lemma cycleGraph_adj_iff_mod {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (cycleGraph k).Adj i j ↔ i ≠ j ∧ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) := by
  have hi := i.isLt; have hj := j.isLt
  have hk1 : 1 < k := by omega
  simp only [cycleGraph, Fin.sub_def]
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, Or.inr ?_⟩
      by_cases hij : j.val ≤ i.val
      · rw [show k - j.val + i.val = k + (i.val - j.val) by omega, Nat.add_mod, Nat.mod_self,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : i.val - j.val < k)] at h
        rw [show j.val + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
      · rw [Nat.mod_eq_of_lt (by omega : k - j.val + i.val < k)] at h
        have hj_eq : j.val = k - 1 := by omega
        have hi0 : i.val = 0 := by omega
        rw [hj_eq, hi0, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · refine ⟨hne, Or.inl ?_⟩
      by_cases hji : i.val ≤ j.val
      · rw [show k - i.val + j.val = k + (j.val - i.val) by omega, Nat.add_mod, Nat.mod_self,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : j.val - i.val < k)] at h
        rw [show i.val + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
      · rw [Nat.mod_eq_of_lt (by omega : k - i.val + j.val < k)] at h
        have hi_eq : i.val = k - 1 := by omega
        have hj0 : j.val = 0 := by omega
        rw [hi_eq, hj0, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, Or.inr ?_⟩
      by_cases hi1 : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi1] at h
        rw [← h, show k - i.val + (i.val + 1) = k + 1 by omega, Nat.add_mod, Nat.mod_self,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk1]
      · have hi_eq : i.val = k - 1 := by omega
        rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self] at h
        rw [hi_eq, ← h, Nat.add_zero, Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt hk1]
    · refine ⟨hne, Or.inl ?_⟩
      by_cases hj1 : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hj1] at h
        rw [← h, show k - j.val + (j.val + 1) = k + 1 by omega, Nat.add_mod, Nat.mod_self,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk1]
      · have hj_eq : j.val = k - 1 := by omega
        rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_self] at h
        rw [hj_eq, ← h, Nat.add_zero, Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt hk1]

/-- In a chordal `T_3`-free graph with diameter `m ≥ 2` and shortest path `v : Fin (m + 1) → V`,
no external vertex `y ∉ range v` can be adjacent ONLY to `v 0`. -/
private lemma no_single_end {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (hno : ¬ HasFusionMinor tripodGraph Γ)
    (hchord : ∀ k : ℕ, 4 ≤ k → ¬ HasInducedCycle Γ k)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_le : ∀ u v : V, Γ.dist u v ≤ m)
    (v : Fin (m + 1) → V)
    (hv_dist : ∀ i j : Fin (m + 1), Γ.dist (v i) (v j) = |(i.val : ℤ) - (j.val : ℤ)|.natAbs)
    (hv_inj : Function.Injective v)
    (hv_adj_iff : ∀ i j : Fin (m + 1), Γ.Adj (v i) (v j) ↔ |(i.val : ℤ) - (j.val : ℤ)| = 1)
    (hno_gap : ∀ (u : V), u ∉ Set.range v →
        ∀ (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m), a + 2 ≤ b →
        Γ.Adj u (v ⟨a, by omega⟩) → Γ.Adj u (v ⟨b, by omega⟩) →
        ∀ (c : ℕ) (_ : a ≤ c) (hcb : c ≤ b), Γ.Adj u (v ⟨c, by omega⟩))
    {y : V} (hy : y ∉ Set.range v) (hy0 : Γ.Adj y (v ⟨0, by omega⟩))
    (hy_none : ∀ j : Fin (m + 1), j.val ≠ 0 → ¬ Γ.Adj y (v j)) : False := by
  classical
  -- Shortest walk from `y` to `v m` has length `≤ m`
  obtain ⟨wy, hwy_len⟩ := (hconn y (v ⟨m, by omega⟩)).exists_walk_length_eq_dist
  have hwy_le : wy.length ≤ m := by rw [hwy_len]; exact hm_le y (v ⟨m, by omega⟩)
  -- `v 0 ∉ wy.support` and `v 1 ∉ wy.support`
  have hv0_not : v ⟨0, by omega⟩ ∉ wy.support := by
    intro hmem
    have h1 : 1 ≤ (wy.takeUntil (v ⟨0, by omega⟩) hmem).length := by
      rcases eq_or_lt_of_le (Nat.zero_le (wy.takeUntil (v ⟨0, by omega⟩) hmem).length) with h0 | hpos
      · exfalso
        have heq := SimpleGraph.Walk.eq_of_length_eq_zero h0.symm
        exact hy ⟨⟨0, by omega⟩, heq.symm⟩
      · exact hpos
    have h2 : m ≤ (wy.dropUntil (v ⟨0, by omega⟩) hmem).length := by
      have hd := SimpleGraph.dist_le (wy.dropUntil (v ⟨0, by omega⟩) hmem)
      rw [hv_dist, Fin.val_mk, Fin.val_mk, Nat.cast_zero] at hd
      have hnat : |(0 : ℤ) - (m : ℤ)|.natAbs = m := by
        rw [zero_sub, abs_neg, abs_of_nonneg (Int.natCast_nonneg m), Int.natAbs_natCast]
      rw [hnat] at hd
      exact hd
    have hsum := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec wy hmem)
    rw [SimpleGraph.Walk.length_append] at hsum
    omega
  have hv1_not : v ⟨1, by omega⟩ ∉ wy.support := by
    intro hmem
    let v1 := v ⟨1, by omega⟩
    have h1 : 2 ≤ (wy.takeUntil v1 hmem).length := by
      by_contra hlt
      have hlen1 : (wy.takeUntil v1 hmem).length ≤ 1 := by omega
      rcases eq_or_lt_of_le hlen1 with h0 | h1'
      · have h0' : (wy.takeUntil v1 hmem).length = 1 := h0
        have hadj : Γ.Adj y v1 := SimpleGraph.dist_eq_one_iff_adj.mp (by
          have hd_le := SimpleGraph.dist_le (wy.takeUntil v1 hmem)
          rw [h0'] at hd_le
          have hne0 : Γ.dist y v1 ≠ 0 := by
            intro h0d
            obtain ⟨w0, hw0⟩ := (hconn y v1).exists_walk_length_eq_dist
            rw [h0d] at hw0
            exact hy ⟨⟨1, by omega⟩, (SimpleGraph.Walk.eq_of_length_eq_zero hw0).symm⟩
          omega)
        exact hy_none ⟨1, by omega⟩ (by simp) hadj
      · have hz : (wy.takeUntil v1 hmem).length = 0 := by omega
        exact hy ⟨⟨1, by omega⟩, (SimpleGraph.Walk.eq_of_length_eq_zero hz).symm⟩
    have h2 : m - 1 ≤ (wy.dropUntil v1 hmem).length := by
      have hd := SimpleGraph.dist_le (wy.dropUntil v1 hmem)
      rw [hv_dist, Fin.val_mk, Fin.val_mk, Nat.cast_one] at hd
      have hnat : |(1 : ℤ) - (m : ℤ)|.natAbs = m - 1 := by
        rw [show (1 : ℤ) - (m : ℤ) = -((m - 1 : ℕ) : ℤ) by zify [show 1 ≤ m by omega]; ring,
          abs_neg, abs_of_nonneg (Int.natCast_nonneg _), Int.natAbs_natCast]
      rw [hnat] at hd
      exact hd
    have hmem' : v1 ∈ wy.support := hmem
    have hsum := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec wy hmem')
    rw [SimpleGraph.Walk.length_append] at hsum
    omega
  -- Find first index `idx` on `wy` whose vertex is adj to some `v j` with `2 ≤ j.val`
  have hex_u : ∃ (idx : ℕ) (hidx : idx ≤ wy.length),
      ∃ j : Fin (m + 1), 2 ≤ j.val ∧ Γ.Adj (wy.getVert idx) (v j) := by
    have hlen_pos : 0 < wy.length := by
      by_contra h0
      have hz : wy.length = 0 := by omega
      exact hy ⟨⟨m, by omega⟩, (SimpleGraph.Walk.eq_of_length_eq_zero hz).symm⟩
    refine ⟨wy.length - 1, Nat.sub_le _ _, ⟨m, by omega⟩, hm2, ?_⟩
    have hadj := wy.adj_getVert_succ (by omega : wy.length - 1 < wy.length)
    rw [Nat.sub_add_cancel hlen_pos, wy.getVert_length] at hadj
    exact hadj
  let idx := Nat.find hex_u
  have hidx_spec := Nat.find_spec hex_u
  have hidx_le : idx ≤ wy.length := hidx_spec.1
  obtain ⟨r, hr2, hr_adj⟩ := hidx_spec.2
  have hidx_pos : 0 < idx := by
    by_contra h0
    have hz : Nat.find hex_u = 0 := by omega
    rw [hz, wy.getVert_zero] at hr_adj
    exact hy_none r (by omega) hr_adj
  have hidx_min : ∀ t : ℕ, t < idx → ∀ j : Fin (m + 1), 2 ≤ j.val → ¬ Γ.Adj (wy.getVert t) (v j) := by
    intro t ht j hj hadj
    have hle := Nat.find_min' hex_u ⟨by omega, j, hj, hadj⟩
    omega
  let u := wy.getVert idx
  have hu_out : u ∉ Set.range v := by
    rintro ⟨j, hj⟩
    by_cases hj0 : j.val = 0
    · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [heq] at hj
      exact hv0_not (hj ▸ wy.getVert_mem_support idx)
    · by_cases hj1 : j.val = 1
      · have heq : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [heq] at hj
        exact hv1_not (hj ▸ wy.getVert_mem_support idx)
      · have hadj_prev := wy.adj_getVert_succ (by omega : idx - 1 < wy.length)
        rw [Nat.sub_add_cancel hidx_pos] at hadj_prev
        exact hidx_min (idx - 1) (by omega) j (by omega) (hj ▸ hadj_prev)
  -- Prefix `P` of `wy` up to `idx - 1`
  let P : Finset V := (Finset.range idx).image (fun t => wy.getVert t)
  have hP_out : ∀ z ∈ P, z ∉ Set.range v := by
    intro z hz ⟨j, hj⟩
    simp only [P, Finset.mem_image, Finset.mem_range] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    by_cases hj0 : j.val = 0
    · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
      exact hv0_not (heq ▸ hj ▸ wy.getVert_mem_support t)
    · by_cases hj1 : j.val = 1
      · have heq : j = ⟨1, by omega⟩ := Fin.ext hj1
        exact hv1_not (heq ▸ hj ▸ wy.getVert_mem_support t)
      · by_cases ht0 : t = 0
        · rw [ht0, wy.getVert_zero] at hj
          exact hy ⟨j, hj⟩
        · have hadj_prev := wy.adj_getVert_succ (by omega : t - 1 < wy.length)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)] at hadj_prev
          exact hidx_min (t - 1) (by omega) j (by omega) (hj ▸ hadj_prev)
  have hP_no_ge2 : ∀ z ∈ P, ∀ j : Fin (m + 1), 2 ≤ j.val → ¬ Γ.Adj z (v j) := by
    intro z hz j hj
    simp only [P, Finset.mem_image, Finset.mem_range] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact hidx_min t ht j hj
  have hyP : y ∈ P := by
    simp only [P, Finset.mem_image, Finset.mem_range]
    exact ⟨0, hidx_pos, wy.getVert_zero⟩
  have huprevP : wy.getVert (idx - 1) ∈ P := by
    simp only [P, Finset.mem_image, Finset.mem_range]
    exact ⟨idx - 1, by omega, rfl⟩
  have huprev_adj : Γ.Adj (wy.getVert (idx - 1)) u := by
    have h := wy.adj_getVert_succ (by omega : idx - 1 < wy.length)
    rwa [Nat.sub_add_cancel hidx_pos] at h
  have hu_notin_P : u ∉ P := by
    intro hmem
    simp only [P, Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨t, ht, heq⟩ := hmem
    exact hidx_min t ht r hr2 (heq ▸ hr_adj)
  have hP_conn : (Γ.induce (P : Set V)).Connected := by
    refine { nonempty := ⟨⟨y, hyP⟩⟩, preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_ }
    have hreach0 : ∀ (t : ℕ) (ht : t < idx),
        (Γ.induce (P : Set V)).Reachable ⟨y, hyP⟩ ⟨wy.getVert t, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩⟩ := by
      intro t ht
      induction t with
      | zero =>
        have h0 : wy.getVert 0 = y := wy.getVert_zero
        have : (⟨y, hyP⟩ : P) = ⟨wy.getVert 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hidx_pos, rfl⟩⟩ :=
          Subtype.ext h0.symm
        rw [← this]
      | succ t ih =>
        have hadj := wy.adj_getVert_succ (by omega : t < wy.length)
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (by exact hadj))
    simp only [Finset.mem_coe, P, Finset.mem_image, Finset.mem_range] at ha hb
    obtain ⟨ta, hta, ha_eq⟩ := ha
    obtain ⟨tb, htb, hb_eq⟩ := hb
    have h1 := hreach0 ta hta
    have h2 := hreach0 tb htb
    have ha' : (⟨a, Finset.mem_image.mpr ⟨ta, Finset.mem_range.mpr hta, ha_eq⟩⟩ : P) =
        ⟨wy.getVert ta, Finset.mem_image.mpr ⟨ta, Finset.mem_range.mpr hta, rfl⟩⟩ := Subtype.ext ha_eq.symm
    have hb' : (⟨b, Finset.mem_image.mpr ⟨tb, Finset.mem_range.mpr htb, hb_eq⟩⟩ : P) =
        ⟨wy.getVert tb, Finset.mem_image.mpr ⟨tb, Finset.mem_range.mpr htb, rfl⟩⟩ := Subtype.ext hb_eq.symm
    exact (ha' ▸ h1).symm.trans (hb' ▸ h2)
  by_cases hu0 : Γ.Adj u (v ⟨0, by omega⟩)
  · -- `u` is adj to `v 0` and `v r` (`r ≥ 2`) → `u` is adj to `v 1, v 2` → `T_3` with `C={u}, L₁=P, L₂={v 0, v 1}, L₃={v 2}`
    let v0 := v ⟨0, by omega⟩
    let v1 := v ⟨1, by omega⟩
    let v2 := v ⟨2, by omega⟩
    have hu1 : Γ.Adj u v1 := hno_gap u hu_out 0 r.val (Nat.zero_le m) (Nat.lt_succ_iff.mp r.isLt) hr2 hu0 hr_adj 1 (by omega) (by omega)
    have hu2 : Γ.Adj u v2 := hno_gap u hu_out 0 r.val (Nat.zero_le m) (Nat.lt_succ_iff.mp r.isLt) hr2 hu0 hr_adj 2 (by omega) hr2
    have h01 : Γ.Adj v0 v1 := (hv_adj_iff _ _).mpr (by simp)
    have h02_n : ¬ Γ.Adj v0 v2 := by rw [hv_adj_iff]; simp
    have hu_ne_v : ∀ j : Fin (m + 1), u ≠ v j := fun j h => hu_out ⟨j, h.symm⟩
    have hP_ne_v : ∀ j : Fin (m + 1), v j ∉ P := fun j h => hP_out (v j) h ⟨j, rfl⟩
    apply hno
    exact hasFusionMinor_tripod_of_finsets {u} P {v0, v1} {v2}
      (by simp) ⟨y, hyP⟩ (by simp) (by simp)
      (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx1; subst hx1; exact hu_notin_P hx2)
      (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx1; subst hx1; simp only [Finset.mem_insert, Finset.mem_singleton] at hx2; rcases hx2 with h | h <;> exact hu_ne_v _ h)
      (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx1 hx2; subst hx1; exact hu_ne_v _ hx2)
      (by rw [Finset.disjoint_left]; rintro x hp hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact hP_ne_v _ hp)
      (by rw [Finset.disjoint_left]; rintro x hp hx; simp only [Finset.mem_singleton] at hx; subst hx; exact hP_ne_v _ hp)
      (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; subst hx2; rcases hx1 with h | h <;> have h' := congrArg Fin.val (hv_inj h) <;> simp at h')
      (conn_singleton Γ u) hP_conn (conn_pair h01) (conn_singleton Γ _)
      ⟨u, by simp, wy.getVert (idx - 1), huprevP, huprev_adj.symm⟩
      ⟨u, by simp, v0, by simp, hu0⟩
      ⟨u, by simp, v2, by simp, hu2⟩
      ⟨y, hyP, v1, by simp, hy_none ⟨1, by omega⟩ (by dsimp; omega)⟩
      ⟨y, hyP, v2, by simp, hP_no_ge2 y hyP ⟨2, by omega⟩ (by dsimp; omega)⟩
      ⟨v0, by simp, v2, by simp, h02_n⟩
  · -- `¬ Γ.Adj u (v 0)`: we get an induced cycle `≥ 4` or `K_1 ∨ P_4` (`T_3`)!
    -- Minimize a path from `v 0` to `u` inside `P ∪ {v 0, u}`?
    -- Actually, find a shortest walk in `Γ.induce (P ∪ {v 0, u})` from `v 0` to `u`!
    -- Since `v 0 ~ y ∈ P` and `P` is connected and `u_prev ∈ P` with `u_prev ~ u`, such a walk exists.
    let Q : Set V := (P : Set V) ∪ {v ⟨0, by omega⟩, u}
    have hQ_conn : (Γ.induce Q).Reachable ⟨v ⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩ ⟨u, Or.inr (Or.inr rfl)⟩ := by
      have hyQ : y ∈ Q := Or.inl hyP
      have h1 : (Γ.induce Q).Adj ⟨v ⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩ ⟨y, hyQ⟩ := hy0.symm
      have h2 : (Γ.induce Q).Reachable ⟨y, hyQ⟩ ⟨wy.getVert (idx - 1), Or.inl huprevP⟩ := by
        obtain ⟨wp⟩ := hP_conn ⟨y, hyP⟩ ⟨wy.getVert (idx - 1), huprevP⟩
        let hom : Γ.induce (P : Set V) →g Γ.induce Q :=
          { toFun := fun a => ⟨a.1, Or.inl a.2⟩, map_rel' := fun h => h }
        exact ⟨wp.map hom⟩
      have h3 : (Γ.induce Q).Adj ⟨wy.getVert (idx - 1), Or.inl huprevP⟩ ⟨u, Or.inr (Or.inr rfl)⟩ := huprev_adj
      exact (SimpleGraph.Adj.reachable h1).trans (h2.trans (SimpleGraph.Adj.reachable h3))
    obtain ⟨p0, hp0_len⟩ := hQ_conn.exists_walk_length_eq_dist
    have hp0_ge2 : 2 ≤ p0.length := by
      by_contra hlt
      have hp0_le1 : p0.length ≤ 1 := by omega
      rcases eq_or_lt_of_le hp0_le1 with h0 | h1'
      · have h0' : p0.length = 1 := by
          by_contra hne1
          have hz : p0.length = 0 := by omega
          have heq := congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero hz)
          exact hu_out ⟨⟨0, by omega⟩, heq⟩
        have hadj : (Γ.induce Q).Adj ⟨v ⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩ ⟨u, Or.inr (Or.inr rfl)⟩ := by
          rw [← SimpleGraph.dist_eq_one_iff_adj, ← hp0_len, h0']
        exact hu0 hadj.symm
      · have hz : p0.length = 0 := by omega
        have heq := congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero hz)
        exact hu_out ⟨⟨0, by omega⟩, heq⟩
    have hp0_dist : ∀ i j : ℕ, i ≤ j → j ≤ p0.length →
        (Γ.induce Q).dist (p0.getVert i) (p0.getVert j) = j - i := by
      have dist_tri_Q : ∀ a b c : Q, (Γ.induce Q).Reachable a b → (Γ.induce Q).Reachable b c →
          (Γ.induce Q).dist a c ≤ (Γ.induce Q).dist a b + (Γ.induce Q).dist b c := by
        intro a b c hab hbc
        obtain ⟨w1, hw1⟩ := hab.exists_walk_length_eq_dist
        obtain ⟨w2, hw2⟩ := hbc.exists_walk_length_eq_dist
        have hle := SimpleGraph.dist_le (w1.append w2)
        rw [SimpleGraph.Walk.length_append, hw1, hw2] at hle
        exact hle
      have hp0_reach : ∀ a b : ℕ, a ≤ b → b ≤ p0.length →
          (Γ.induce Q).Reachable (p0.getVert a) (p0.getVert b) := by
        intro a b hab hbp
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          have h1 := ih (by omega) (by omega)
          have h2 : (Γ.induce Q).Adj (p0.getVert (a + k)) (p0.getVert (a + k + 1)) :=
            p0.adj_getVert_succ (by omega : a + k < p0.length)
          rw [← add_assoc]
          exact h1.trans (SimpleGraph.Adj.reachable h2)
      have aux_le : ∀ a b : ℕ, a ≤ b → b ≤ p0.length →
          (Γ.induce Q).dist (p0.getVert a) (p0.getVert b) ≤ b - a := by
        intro a b hab hbm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 := ih (by omega) (by omega)
          have h2 : (Γ.induce Q).Adj (p0.getVert (a + k)) (p0.getVert (a + k + 1)) :=
            p0.adj_getVert_succ (by omega : a + k < p0.length)
          have h3 : (Γ.induce Q).dist (p0.getVert (a + k)) (p0.getVert (a + k + 1)) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr h2
          have htri := dist_tri_Q (p0.getVert a) (p0.getVert (a + k)) (p0.getVert (a + k + 1))
            (hp0_reach a (a + k) (by omega) (by omega)) (SimpleGraph.Adj.reachable h2)
          rw [← add_assoc]
          omega
      intro i j hij hj
      have hle := aux_le i j hij hj
      have h1 := aux_le 0 i (Nat.zero_le i) (by omega)
      have h2 := aux_le j p0.length hj le_rfl
      have h0 : p0.getVert 0 = ⟨v ⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩ := p0.getVert_zero
      have hlen_end : p0.getVert p0.length = ⟨u, Or.inr (Or.inr rfl)⟩ := p0.getVert_length
      have htri1 := dist_tri_Q (p0.getVert 0) (p0.getVert i) (p0.getVert p0.length)
        (hp0_reach 0 i (Nat.zero_le i) (by omega)) (hp0_reach i p0.length (by omega) le_rfl)
      have htri2 := dist_tri_Q (p0.getVert i) (p0.getVert j) (p0.getVert p0.length)
        (hp0_reach i j hij hj) (hp0_reach j p0.length hj le_rfl)
      have hp0_d : (Γ.induce Q).dist (p0.getVert 0) (p0.getVert p0.length) = p0.length := by
        rw [h0, hlen_end, ← hp0_len]
      rw [hp0_d] at htri1
      omega
    have hp0_adj_iff : ∀ i j : ℕ, (hi : i ≤ p0.length) → (hj : j ≤ p0.length) →
        (Γ.Adj (p0.getVert i).1 (p0.getVert j).1 ↔ (i = j + 1 ∨ j = i + 1)) := by
      intro i j hi hj
      constructor
      · intro hadj
        have hadjQ : (Γ.induce Q).Adj (p0.getVert i) (p0.getVert j) := hadj
        have hd1 : (Γ.induce Q).dist (p0.getVert i) (p0.getVert j) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadjQ
        rcases le_total i j with hij | hji
        · rw [hp0_dist i j hij hj] at hd1; right; omega
        · rw [SimpleGraph.dist_comm, hp0_dist j i hji hi] at hd1; left; omega
      · rintro (rfl | rfl)
        · exact (p0.adj_getVert_succ (by omega : j < p0.length)).symm
        · exact p0.adj_getVert_succ (by omega : i < p0.length)
    have hp0_in_P : ∀ t : ℕ, 0 < t → t < p0.length → (p0.getVert t).1 ∈ P := by
      intro t ht1 ht2
      have hmem := (p0.getVert t).2
      rcases hmem with hP | (h0 | hu)
      · exact hP
      · exfalso
        have h0_eq : p0.getVert 0 = ⟨v ⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩ := p0.getVert_zero
        have heq : p0.getVert t = p0.getVert 0 := by rw [h0_eq]; exact Subtype.ext h0
        have hd0 : (Γ.induce Q).dist (p0.getVert 0) (p0.getVert t) = 0 := by
          rw [heq, SimpleGraph.dist_self]
        rw [hp0_dist 0 t (Nat.zero_le t) (le_of_lt ht2)] at hd0
        omega
      · exfalso
        have hu_eq : p0.getVert p0.length = ⟨u, Or.inr (Or.inr rfl)⟩ := p0.getVert_length
        have heq : p0.getVert t = p0.getVert p0.length := by rw [hu_eq]; exact Subtype.ext hu
        have hd0 : (Γ.induce Q).dist (p0.getVert t) (p0.getVert p0.length) = 0 := by
          rw [heq, SimpleGraph.dist_self]
        rw [hp0_dist t p0.length (le_of_lt ht2) le_rfl] at hd0
        omega
    -- Bridge-to-induced-cycle helper
    have hbridge_cycle : ∀ (t_start t_end s_start s_end : ℕ),
        1 ≤ t_start → t_start < t_end → t_end ≤ p0.length →
        (hsss : s_start < s_end) → (hse : s_end ≤ m) →
        Γ.Adj (p0.getVert t_start).1 (v ⟨s_start, by omega⟩) →
        Γ.Adj (p0.getVert t_end).1 (v ⟨s_end, by omega⟩) →
        (∀ t j : ℕ, t_start ≤ t → t ≤ t_end → s_start ≤ j → (hj_hi : j ≤ s_end) →
          Γ.Adj (p0.getVert t).1 (v ⟨j, by omega⟩) →
          (t = t_start ∧ j = s_start) ∨ (t = t_end ∧ j = s_end)) →
        False := by
      intro t_start t_end s_start s_end hts1 htst hte hsss hse h_left h_right h_only
      let lenP := t_end - t_start + 1
      let lenV := s_end - s_start + 1
      let k := lenP + lenV
      have hlenP : lenP = t_end - t_start + 1 := rfl
      have hlenV : lenV = s_end - s_start + 1 := rfl
      have hk_eq : k = lenP + lenV := rfl
      have hk4 : 4 ≤ k := by omega
      let g : Fin k → V := fun i =>
        if hi : i.val < lenP then (p0.getVert (t_start + i.val)).1
        else v ⟨s_end - (i.val - lenP), by omega⟩
      have hg_out : ∀ (t : ℕ) (_ : t_start ≤ t) (ht2 : t ≤ t_end), (p0.getVert t).1 ∉ Set.range v := by
        intro t ht1 ht2
        by_cases htl : t = p0.length
        · rw [htl, p0.getVert_length]; exact hu_out
        · exact hP_out _ (hp0_in_P t (by omega) (by omega))
      have hg_inj : Function.Injective g := by
        intro i j hij
        have hi_lt := i.isLt; have hj_lt := j.isLt
        by_cases hi : i.val < lenP <;> by_cases hj : j.val < lenP
        · simp only [g, dif_pos hi, dif_pos hj] at hij
          have hsub : p0.getVert (t_start + i.val) = p0.getVert (t_start + j.val) := Subtype.ext hij
          have hd0 : (Γ.induce Q).dist (p0.getVert (t_start + i.val)) (p0.getVert (t_start + j.val)) = 0 := by
            rw [hsub, SimpleGraph.dist_self]
          rcases le_total i.val j.val with hle | hle
          · rw [hp0_dist _ _ (by omega) (by omega)] at hd0; ext; omega
          · rw [SimpleGraph.dist_comm, hp0_dist _ _ (by omega) (by omega)] at hd0; ext; omega
        · exfalso; simp only [g, dif_pos hi, dif_neg hj] at hij; exact hg_out _ (by omega) (by omega) ⟨_, hij.symm⟩
        · exfalso; simp only [g, dif_neg hi, dif_pos hj] at hij; exact hg_out _ (by omega) (by omega) ⟨_, hij⟩
        · simp only [g, dif_neg hi, dif_neg hj] at hij
          have heq := congrArg Fin.val (hv_inj hij)
          ext; simp at heq; omega
      have hg_adj : ∀ i j : Fin k, Γ.Adj (g i) (g j) ↔ (cycleGraph k).Adj i j := by
        intro i j
        rw [cycleGraph_adj_iff_mod hk4]
        have hi_lt := i.isLt; have hj_lt := j.isLt
        by_cases hi : i.val < lenP <;> by_cases hj : j.val < lenP
        · simp only [g, dif_pos hi, dif_pos hj, hp0_adj_iff _ _ (by omega : t_start + i.val ≤ p0.length) (by omega : t_start + j.val ≤ p0.length)]
          constructor
          · rintro (h | h)
            · refine ⟨fun heq => by subst heq; omega, Or.inr ?_⟩
              have h_eq : j.val + 1 = i.val := by omega
              rw [h_eq, Nat.mod_eq_of_lt hi_lt]
            · refine ⟨fun heq => by subst heq; omega, Or.inl ?_⟩
              have h_eq : i.val + 1 = j.val := by omega
              rw [h_eq, Nat.mod_eq_of_lt hj_lt]
          · rintro ⟨_, h | h⟩
            · have hi1 : i.val + 1 < k := by omega
              rw [Nat.mod_eq_of_lt hi1] at h; right; omega
            · have hj1 : j.val + 1 < k := by omega
              rw [Nat.mod_eq_of_lt hj1] at h; left; omega
        · simp only [g, dif_pos hi, dif_neg hj]
          constructor
          · intro hadj
            have hne : i ≠ j := fun h => hj (by rw [← h]; exact hi)
            rcases h_only (t_start + i.val) (s_end - (j.val - lenP)) (by omega) (by omega) (by omega) (by omega) hadj with
              ⟨ht, hs⟩ | ⟨ht, hs⟩
            · refine ⟨hne, Or.inr ?_⟩
              have hi0 : i.val = 0 := by omega
              have hjk : j.val = k - 1 := by omega
              rw [hjk, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self, hi0]
            · refine ⟨hne, Or.inl ?_⟩
              have hil : i.val = lenP - 1 := by omega
              have hj0 : j.val = lenP := by omega
              rw [show i.val + 1 = lenP by omega, Nat.mod_eq_of_lt (by omega : lenP < k), hj0]
          · rintro ⟨_, h | h⟩
            · have hi1 : i.val + 1 < k := by omega
              rw [Nat.mod_eq_of_lt hi1] at h
              have hil : t_start + i.val = t_end := by omega
              have hj0 : (⟨s_end - (j.val - lenP), by omega⟩ : Fin (m + 1)) = ⟨s_end, by omega⟩ := by ext; simp; omega
              rw [hil, hj0]; exact h_right
            · have hj_eq : j.val = k - 1 ∧ i.val = 0 := by
                by_cases hj1 : j.val + 1 < k
                · rw [Nat.mod_eq_of_lt hj1] at h; omega
                · have hjk : j.val = k - 1 := by omega
                  rw [hjk, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self] at h
                  exact ⟨hjk, h.symm⟩
              have hi0 : t_start + i.val = t_start := by omega
              have hjk : (⟨s_end - (j.val - lenP), by omega⟩ : Fin (m + 1)) = ⟨s_start, by omega⟩ := by ext; simp; omega
              rw [hi0, hjk]; exact h_left
        · simp only [g, dif_neg hi, dif_pos hj]
          constructor
          · intro hadj
            have hne : i ≠ j := fun h => hi (by rw [h]; exact hj)
            rcases h_only (t_start + j.val) (s_end - (i.val - lenP)) (by omega) (by omega) (by omega) (by omega) hadj.symm with
              ⟨ht, hs⟩ | ⟨ht, hs⟩
            · refine ⟨hne, Or.inl ?_⟩
              have hj0 : j.val = 0 := by omega
              have hik : i.val = k - 1 := by omega
              rw [hik, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self, hj0]
            · refine ⟨hne, Or.inr ?_⟩
              have hjl : j.val = lenP - 1 := by omega
              have hi0 : i.val = lenP := by omega
              rw [show j.val + 1 = lenP by omega, Nat.mod_eq_of_lt (by omega : lenP < k), hi0]
          · rintro ⟨_, h | h⟩
            · have hi_eq : i.val = k - 1 ∧ j.val = 0 := by
                by_cases hi1 : i.val + 1 < k
                · rw [Nat.mod_eq_of_lt hi1] at h; omega
                · have hik : i.val = k - 1 := by omega
                  rw [hik, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self] at h
                  exact ⟨hik, h.symm⟩
              have hj0 : t_start + j.val = t_start := by omega
              have hik : (⟨s_end - (i.val - lenP), by omega⟩ : Fin (m + 1)) = ⟨s_start, by omega⟩ := by ext; simp; omega
              rw [hj0, hik]; exact h_left.symm
            · have hj1 : j.val + 1 < k := by omega
              rw [Nat.mod_eq_of_lt hj1] at h
              have hjl : t_start + j.val = t_end := by omega
              have hi0 : (⟨s_end - (i.val - lenP), by omega⟩ : Fin (m + 1)) = ⟨s_end, by omega⟩ := by ext; simp; omega
              rw [hjl, hi0]; exact h_right.symm
        · simp only [g, dif_neg hi, dif_neg hj, hv_adj_iff]
          constructor
          · intro hadj
            have h_abs : |(i.val : ℤ) - (j.val : ℤ)| = 1 := by
              have h1 : |(↑(s_end - (i.val - lenP)) : ℤ) - ↑(s_end - (j.val - lenP))| = 1 := hadj
              rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega),
                Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)] at h1
              rwa [show (s_end : ℤ) - (i.val - lenP) - (s_end - (j.val - lenP)) = j.val - i.val by ring, abs_sub_comm] at h1
            have hne : i ≠ j := by intro h; subst h; simp at h_abs
            refine ⟨hne, ?_⟩
            by_cases hgt : j.val < i.val
            · right
              have h_eq : j.val + 1 = i.val := by
                rw [abs_of_pos (by omega : (0 : ℤ) < i.val - j.val)] at h_abs; omega
              rw [h_eq, Nat.mod_eq_of_lt hi_lt]
            · left
              have h_eq : i.val + 1 = j.val := by
                rw [abs_of_nonpos (by omega : (i.val : ℤ) - j.val ≤ 0)] at h_abs; omega
              rw [h_eq, Nat.mod_eq_of_lt hj_lt]
          · rintro ⟨_, h | h⟩
            · have hi1 : i.val + 1 < k := by
                by_contra hcon
                have hik : i.val = k - 1 := by omega
                rw [hik, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self] at h
                omega
              rw [Nat.mod_eq_of_lt hi1] at h
              rw [← h]
              have hsub : s_end - (i.val - lenP) = s_end - (i.val + 1 - lenP) + 1 := by
                dsimp only [lenP, lenV, k] at *; omega
              change |(↑(s_end - (i.val - lenP)) : ℤ) - ↑(s_end - (i.val + 1 - lenP))| = 1
              rw [hsub, Nat.cast_add, Nat.cast_one]; simp
            · have hj1 : j.val + 1 < k := by
                by_contra hcon
                have hjk : j.val = k - 1 := by omega
                rw [hjk, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self] at h
                omega
              rw [Nat.mod_eq_of_lt hj1] at h
              rw [← h]
              have hsub : s_end - (j.val - lenP) = s_end - (j.val + 1 - lenP) + 1 := by
                dsimp only [lenP, lenV, k] at *; omega
              change |(↑(s_end - (j.val + 1 - lenP)) : ℤ) - ↑(s_end - (j.val - lenP))| = 1
              rw [hsub, Nat.cast_add, Nat.cast_one]; simp
      exact hchord k hk4 (hasInducedCycle_of_fn hk4 g hg_inj hg_adj)
    -- Smallest `s ≥ 2` adj to `u`
    have hex_s : ∃ (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ m), Γ.Adj u (v ⟨s, by omega⟩) :=
      ⟨r.val, hr2, Nat.lt_succ_iff.mp r.isLt, hr_adj⟩
    let s_min := Nat.find hex_s
    have hs_spec := Nat.find_spec hex_s
    have hs2 : 2 ≤ s_min := hs_spec.1
    have hsm : s_min ≤ m := hs_spec.2.1
    have hs_adj : Γ.Adj u (v ⟨s_min, by omega⟩) := hs_spec.2.2
    have hs_min : ∀ j : ℕ, 2 ≤ j → (hj2 : j < s_min) → ¬ Γ.Adj u (v ⟨j, by omega⟩) := by
      intro j hj1 hj2 hcon
      exact absurd (Nat.find_min' hex_s ⟨hj1, by omega, hcon⟩) (by omega)
    -- Note `p0.getVert t ∈ P` for `1 ≤ t < p0.length` has no edge to `v j` (`j ≥ 2`)
    have hp0_no_ge2 : ∀ t j : ℕ, 1 ≤ t → t < p0.length → 2 ≤ j → (hj : j ≤ m) →
        ¬ Γ.Adj (p0.getVert t).1 (v ⟨j, by omega⟩) := by
      intro t j ht1 ht2 hj1 hj2
      exact hP_no_ge2 _ (hp0_in_P t ht1 ht2) ⟨j, by omega⟩ (by dsimp; omega)
    by_cases hp1_v1 : Γ.Adj (p0.getVert 1).1 (v ⟨1, by omega⟩)
    · -- `p0.getVert 1 ~ v 1`
      let t1_set := (Finset.range p0.length).filter (fun t => 1 ≤ t ∧ Γ.Adj (p0.getVert t).1 (v ⟨1, by omega⟩))
      have ht1_ne : t1_set.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, hp1_v1⟩⟩
      let t1 := t1_set.max' ht1_ne
      have ht1_mem := Finset.mem_filter.mp (Finset.max'_mem t1_set ht1_ne)
      have ht1_lt : t1 < p0.length := Finset.mem_range.mp ht1_mem.1
      have ht1_ge1 : 1 ≤ t1 := ht1_mem.2.1
      have ht1_adj : Γ.Adj (p0.getVert t1).1 (v ⟨1, by omega⟩) := ht1_mem.2.2
      have ht1_max : ∀ t : ℕ, t1 < t → t < p0.length → ¬ Γ.Adj (p0.getVert t).1 (v ⟨1, by omega⟩) := by
        intro t ht1' ht2' hcon
        have hle := Finset.le_max' t1_set t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2', by omega, hcon⟩)
        omega
      by_cases hu1 : Γ.Adj u (v ⟨1, by omega⟩)
      · let L2 : Finset V := ((Finset.Icc t1 p0.length).image (fun t => (p0.getVert t).1))
        have hu2 : Γ.Adj u (v ⟨2, by omega⟩) := by
          by_cases hr2_eq : r.val = 2
          · convert hr_adj using 2; ext; exact hr2_eq.symm
          · exact hno_gap u hu_out 1 r.val (by omega) (Nat.lt_succ_iff.mp r.isLt) (by omega)
              hu1 hr_adj 2 (by decide) (by omega)
        have h01 : Γ.Adj (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) := (hv_adj_iff _ _).mpr (by simp)
        have h02_n : ¬ Γ.Adj (v ⟨0, by omega⟩) (v ⟨2, by omega⟩) := by rw [hv_adj_iff]; simp
        have huL2 : u ∈ L2 := Finset.mem_image.mpr ⟨p0.length, Finset.mem_Icc.mpr ⟨le_of_lt ht1_lt, le_rfl⟩, congrArg Subtype.val p0.getVert_length⟩
        have hL2_ne : L2.Nonempty := ⟨u, huL2⟩
        have hL2_out : ∀ x ∈ L2, x ∉ Set.range v := by
          intro x hx
          simp only [L2, Finset.mem_image, Finset.mem_Icc] at hx
          obtain ⟨t, ⟨ht1', ht2'⟩, rfl⟩ := hx
          by_cases htl : t = p0.length
          · rw [htl, p0.getVert_length]; exact hu_out
          · exact hP_out _ (hp0_in_P t (by omega) (by omega))
        have hL2_conn : (Γ.induce (L2 : Set V)).Connected := by
          refine { nonempty := ⟨⟨u, huL2⟩⟩, preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_ }
          have hreach_t1 : ∀ (t : ℕ) (ht1' : t1 ≤ t) (ht2' : t ≤ p0.length),
              (Γ.induce (L2 : Set V)).Reachable ⟨(p0.getVert t1).1, Finset.mem_image.mpr ⟨t1, Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt ht1_lt⟩, rfl⟩⟩
                ⟨(p0.getVert t).1, Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1', ht2'⟩, rfl⟩⟩ := by
            intro t ht1' ht2'
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1'
            induction d with
            | zero => exact SimpleGraph.Reachable.refl _
            | succ d ih =>
              have h1 := ih (by omega) (by omega)
              have hadj : Γ.Adj (p0.getVert (t1 + d)).1 (p0.getVert (t1 + d + 1)).1 :=
                p0.adj_getVert_succ (by omega : t1 + d < p0.length)
              exact h1.trans (SimpleGraph.Adj.reachable (by exact hadj))
          simp only [Finset.mem_coe, L2, Finset.mem_image, Finset.mem_Icc] at ha hb
          obtain ⟨ta, ⟨hta1, hta2⟩, ha_eq⟩ := ha
          obtain ⟨tb, ⟨htb1, htb2⟩, hb_eq⟩ := hb
          have h1 := hreach_t1 ta hta1 hta2
          have h2 := hreach_t1 tb htb1 htb2
          have ha' : (⟨a, Finset.mem_image.mpr ⟨ta, Finset.mem_Icc.mpr ⟨hta1, hta2⟩, ha_eq⟩⟩ : L2) =
              ⟨(p0.getVert ta).1, Finset.mem_image.mpr ⟨ta, Finset.mem_Icc.mpr ⟨hta1, hta2⟩, rfl⟩⟩ := Subtype.ext ha_eq.symm
          have hb' : (⟨b, Finset.mem_image.mpr ⟨tb, Finset.mem_Icc.mpr ⟨htb1, htb2⟩, hb_eq⟩⟩ : L2) =
              ⟨(p0.getVert tb).1, Finset.mem_image.mpr ⟨tb, Finset.mem_Icc.mpr ⟨htb1, htb2⟩, rfl⟩⟩ := Subtype.ext hb_eq.symm
          exact (ha' ▸ h1).symm.trans (hb' ▸ h2)
        apply hno
        exact hasFusionMinor_tripod_of_finsets {v ⟨1, by omega⟩} {v ⟨0, by omega⟩} L2 {v ⟨2, by omega⟩}
          (by simp) (by simp) hL2_ne (by simp)
          (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx1 hx2; subst hx1; have := congrArg Fin.val (hv_inj hx2); simp at this)
          (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx1; subst hx1; exact hL2_out _ hx2 ⟨_, rfl⟩)
          (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx1 hx2; subst hx1; have := congrArg Fin.val (hv_inj hx2); simp at this)
          (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx1; subst hx1; exact hL2_out _ hx2 ⟨_, rfl⟩)
          (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx1 hx2; subst hx1; have := congrArg Fin.val (hv_inj hx2); simp at this)
          (by rw [Finset.disjoint_left]; rintro x hx1 hx2; simp only [Finset.mem_singleton] at hx2; subst hx2; exact hL2_out _ hx1 ⟨_, rfl⟩)
          (conn_singleton Γ _) (conn_singleton Γ _) hL2_conn (conn_singleton Γ _)
          ⟨v ⟨1, by omega⟩, by simp, v ⟨0, by omega⟩, by simp, h01.symm⟩
          ⟨v ⟨1, by omega⟩, by simp, (p0.getVert t1).1, Finset.mem_image.mpr ⟨t1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩, ht1_adj.symm⟩
          ⟨v ⟨1, by omega⟩, by simp, v ⟨2, by omega⟩, by simp, (hv_adj_iff _ _).mpr (by simp)⟩
          ⟨v ⟨0, by omega⟩, by simp, u, Finset.mem_image.mpr ⟨p0.length, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, congrArg Subtype.val p0.getVert_length⟩, fun h => hu0 h.symm⟩
          ⟨v ⟨0, by omega⟩, by simp, v ⟨2, by omega⟩, by simp, h02_n⟩
          ⟨(p0.getVert t1).1, Finset.mem_image.mpr ⟨t1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩, v ⟨2, by omega⟩, by simp, hp0_no_ge2 t1 2 ht1_ge1 ht1_lt (by omega) hm2⟩
      · -- `¬ Γ.Adj u (v 1)`: `hbridge_cycle t1 p0.length 1 s_min`!
        refine hbridge_cycle t1 p0.length 1 s_min ht1_ge1 ht1_lt le_rfl (by omega) hsm
          ht1_adj (by rw [p0.getVert_length]; exact hs_adj) ?_
        intro t j ht_lo ht_hi hj_lo hj_hi hadj
        by_cases htl : t = p0.length
        · subst htl; rw [p0.getVert_length] at hadj
          right; refine ⟨rfl, ?_⟩
          by_contra hne
          rcases eq_or_lt_of_le hj_lo with rfl | hj2
          · exact hu1 hadj
          · exact hs_min j hj2 (by omega) hadj
        · by_cases hj1 : j = 1
          · subst hj1
            left; refine ⟨?_, rfl⟩
            by_contra hne
            exact ht1_max t (by omega) (by omega) hadj
          · exfalso; exact hp0_no_ge2 t j (by omega) (by omega) (by omega) (by omega) hadj
    · -- `¬ Γ.Adj (p0.getVert 1).1 (v 1)`
      have hp1_v0 : Γ.Adj (p0.getVert 1).1 (v ⟨0, by omega⟩) := by
        have h := (hp0_adj_iff 0 1 (by omega) (by omega)).mpr (Or.inr rfl)
        rw [p0.getVert_zero] at h
        exact h.symm
      have hp0_not_v0 : ∀ t : ℕ, 2 ≤ t → t ≤ p0.length → ¬ Γ.Adj (p0.getVert t).1 (v ⟨0, by omega⟩) := by
        intro t ht1 ht2 hadj
        have h := (hp0_adj_iff t 0 ht2 (Nat.zero_le _)).mp (by rw [p0.getVert_zero]; exact hadj)
        omega
      by_cases hex_v1 : ∃ (t : ℕ) (ht2 : 2 ≤ t) (htl : t ≤ p0.length), Γ.Adj (p0.getVert t).1 (v ⟨1, by omega⟩)
      · let t_v1 := Nat.find hex_v1
        have htv1_spec := Nat.find_spec hex_v1
        have htv1_ge2 : 2 ≤ t_v1 := htv1_spec.1
        have htv1_le : t_v1 ≤ p0.length := htv1_spec.2.1
        have htv1_adj : Γ.Adj (p0.getVert t_v1).1 (v ⟨1, by omega⟩) := htv1_spec.2.2
        refine hbridge_cycle 1 t_v1 0 1 le_rfl (by omega) htv1_le (by omega) (by omega)
          hp1_v0 htv1_adj ?_
        intro t j ht_lo ht_hi hj_lo hj_hi hadj
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · left; refine ⟨?_, rfl⟩
          by_contra hne
          exact hp0_not_v0 t (by omega) (by omega) hadj
        · right; refine ⟨?_, rfl⟩
          by_contra hne
          rcases eq_or_lt_of_le ht_lo with rfl | ht2
          · exact hp1_v1 hadj
          · exact absurd (Nat.find_min' hex_v1 ⟨ht2, by omega, hadj⟩) (by omega)
      · push Not at hex_v1
        refine hbridge_cycle 1 p0.length 0 s_min le_rfl (by omega) le_rfl (by omega) hsm
          hp1_v0 (by rw [p0.getVert_length]; exact hs_adj) ?_
        intro t j ht_lo ht_hi hj_lo hj_hi hadj
        by_cases hj0 : j = 0
        · subst hj0
          left; refine ⟨?_, rfl⟩
          by_contra hne
          exact hp0_not_v0 t (by omega) ht_hi hadj
        · by_cases hj1 : j = 1
          · subst hj1
            exfalso
            rcases eq_or_lt_of_le ht_lo with rfl | ht2
            · exact hp1_v1 hadj
            · exact hex_v1 t ht2 ht_hi hadj
          · by_cases htl : t = p0.length
            · subst htl; rw [p0.getVert_length] at hadj
              right; refine ⟨rfl, ?_⟩
              by_contra hne
              exact hs_min j (by omega) (by omega) hadj
            · exfalso; exact hp0_no_ge2 t j (by omega) (by omega) (by omega) (by omega) hadj

private lemma c4_of_four_pts {V : Type*} {Γ : SimpleGraph V}
    (a b c d : V)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : Γ.Adj a b) (hbc : Γ.Adj b c) (hcd : Γ.Adj c d) (hda : Γ.Adj d a)
    (nac : ¬ Γ.Adj a c) (nbd : ¬ Γ.Adj b d) :
    HasInducedCycle Γ 4 := by
  let g : Fin 4 → V := fun i => match i with
    | 0 => a | 1 => b | 2 => c | 3 => d
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [g, Fin.isValue] at hij <;>
      first | rfl | exact absurd hij hab_ne | exact absurd hij.symm hab_ne |
        exact absurd hij hac_ne | exact absurd hij.symm hac_ne |
        exact absurd hij had_ne | exact absurd hij.symm had_ne |
        exact absurd hij hbc_ne | exact absurd hij.symm hbc_ne |
        exact absurd hij hbd_ne | exact absurd hij.symm hbd_ne |
        exact absurd hij hcd_ne | exact absurd hij.symm hcd_ne
  have hg_adj : ∀ i j : Fin 4, Γ.Adj (g i) (g j) ↔ (cycleGraph 4).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [g, cycleGraph, Fin.isValue]
    all_goals first
      | exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, fun h => (h.1 rfl).elim⟩
      | exact iff_of_true hab (by decide)
      | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true hbc (by decide)
      | exact iff_of_true hbc.symm (by decide)
      | exact iff_of_true hcd (by decide)
      | exact iff_of_true hcd.symm (by decide)
      | exact iff_of_true hda (by decide)
      | exact iff_of_true hda.symm (by decide)
      | exact iff_of_false nac (by decide)
      | exact iff_of_false (fun h => nac h.symm) (by decide)
      | exact iff_of_false nbd (by decide)
      | exact iff_of_false (fun h => nbd h.symm) (by decide)
  exact hasInducedCycle_of_fn (by omega) g hg_inj hg_adj

private lemma hasFusionMinor_k1JoinP4_of_fn {V : Type*} {Γ : SimpleGraph V}
    (u a b c d : V)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eu_a : Γ.Adj u a) (eu_b : Γ.Adj u b) (eu_c : Γ.Adj u c) (eu_d : Γ.Adj u d)
    (eab : Γ.Adj a b) (ebc : Γ.Adj b c) (ecd : Γ.Adj c d)
    (nac : ¬ Γ.Adj a c) (nad : ¬ Γ.Adj a d) (nbd : ¬ Γ.Adj b d) :
    HasFusionMinor k1JoinP4 Γ := by
  let g : Unit ⊕ Fin 4 → V := fun x => match x with
    | .inl () => u
    | .inr 0 => a
    | .inr 1 => b
    | .inr 2 => c
    | .inr 3 => d
  have hg_inj : Function.Injective g := by
    intro x y hxy
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · rfl
    · fin_cases y <;> simp [g] at hxy <;>
        first | exact absurd hxy hua | exact absurd hxy hub | exact absurd hxy huc | exact absurd hxy hud
    · fin_cases x <;> simp [g] at hxy <;>
        first | exact absurd hxy.symm hua | exact absurd hxy.symm hub | exact absurd hxy.symm huc | exact absurd hxy.symm hud
    · fin_cases x <;> fin_cases y <;> simp [g] at hxy <;>
        first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab |
          exact absurd hxy hac | exact absurd hxy.symm hac |
          exact absurd hxy had | exact absurd hxy.symm had |
          exact absurd hxy hbc | exact absurd hxy.symm hbc |
          exact absurd hxy hbd | exact absurd hxy.symm hbd |
          exact absurd hxy hcd | exact absurd hxy.symm hcd
  have nac' : ¬ Γ.Adj c a := fun h => nac h.symm
  have nad' : ¬ Γ.Adj d a := fun h => nad h.symm
  have nbd' : ¬ Γ.Adj d b := fun h => nbd h.symm
  refine ⟨fun x => {g x}, fun x => ⟨g x, rfl⟩, fun x y hne => ?_, fun x => ?_, ?_, ?_⟩
  · simp only [Set.disjoint_singleton]; exact fun h => hne (hg_inj h)
  · refine { nonempty := ⟨⟨g x, rfl⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
    rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq; exact SimpleGraph.Reachable.refl _
  · intro x y hxy
    refine ⟨g x, rfl, g y, rfl, ?_⟩
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · simp [k1JoinP4] at hxy
    · fin_cases y <;> simp [g, eu_a, eu_b, eu_c, eu_d]
    · fin_cases x <;> simp [g, eu_a.symm, eu_b.symm, eu_c.symm, eu_d.symm]
    · fin_cases x <;> fin_cases y <;> simp [k1JoinP4] at hxy <;>
        simp [g, eab, eab.symm, ebc, ebc.symm, ecd, ecd.symm]
  · intro x y hne hnon
    refine ⟨g x, rfl, g y, rfl, ?_⟩
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · exact (hne rfl).elim
    · simp [k1JoinP4] at hnon
    · simp [k1JoinP4] at hnon
    · fin_cases x <;> fin_cases y <;> simp [k1JoinP4] at hnon <;>
        simp [g, nac, nac', nad, nad', nbd, nbd']

set_option maxHeartbeats 800000 in
/-- Case I: If `Γ` is finite, connected, forbids `T_3`, `K_1 ∨ P_4`, and `K_{2,2,2}`,
and has no induced cycle of length `≥ 4`, then `IsTrivialMultipath Γ` (Class A). -/
theorem isTrivialMultipath_of_chordal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (hno : ¬ HasFusionMinor tripodGraph Γ)
    (hnoP4 : ¬ HasFusionMinor k1JoinP4 Γ)
    (hno222 : ¬ HasFusionMinor k222 Γ)
    (hchord : ∀ k : ℕ, 4 ≤ k → ¬ HasInducedCycle Γ k) :
    IsTrivialMultipath Γ := by
  classical
  let m := (Finset.univ : Finset (V × V)).sup (fun p => Γ.dist p.1 p.2)
  have hm_le : ∀ u v : V, Γ.dist u v ≤ m := fun u v =>
    Finset.le_sup (f := fun p : V × V => Γ.dist p.1 p.2) (Finset.mem_univ (u, v))
  by_cases hm1 : m ≤ 1
  · -- `Γ` is complete!
    refine ⟨0, fun _ => 0, fun i => ⟨Classical.arbitrary V, (Fin.eq_zero i).symm⟩, ?_, Or.inl (by omega)⟩
    intro u v
    constructor
    · intro huv; exact ⟨huv.ne, by simp⟩
    · rintro ⟨hne, _⟩
      have hle : Γ.dist u v ≤ 1 := le_trans (hm_le u v) hm1
      have hpos : 0 < Γ.dist u v := by
        by_contra h0
        have heq0 : Γ.dist u v = 0 := by omega
        obtain ⟨wu, hwu⟩ := (hconn u v).exists_walk_length_eq_dist
        rw [heq0] at hwu
        cases wu with
        | nil => exact hne rfl
        | cons _ _ => simp at hwu
      have heq1 : Γ.dist u v = 1 := by omega
      exact SimpleGraph.dist_eq_one_iff_adj.mp heq1
  · -- `2 ≤ m`
    have hm2 : 2 ≤ m := by omega
    obtain ⟨pq, _, hpq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (V × V))
      Finset.univ_nonempty (fun p : V × V => Γ.dist p.1 p.2)
    have hdist_pq : Γ.dist pq.1 pq.2 = m := hpq.symm
    obtain ⟨w, hw_len⟩ := (hconn pq.1 pq.2).exists_walk_length_eq_dist
    rw [hdist_pq] at hw_len
    let v : Fin (m + 1) → V := fun i => w.getVert i.val
    have hv_adj : ∀ i : ℕ, (hi : i < m) → Γ.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) := by
      intro i hi
      exact w.adj_getVert_succ (by omega : i < w.length)
    have hv_dist : ∀ i j : Fin (m + 1), Γ.dist (v i) (v j) = |(i.val : ℤ) - (j.val : ℤ)|.natAbs := by
      have dist_tri : ∀ a b c : V, Γ.dist a c ≤ Γ.dist a b + Γ.dist b c := by
        intro a b c
        obtain ⟨w1, hw1⟩ := (hconn a b).exists_walk_length_eq_dist
        obtain ⟨w2, hw2⟩ := (hconn b c).exists_walk_length_eq_dist
        have hle := SimpleGraph.dist_le (w1.append w2)
        rw [SimpleGraph.Walk.length_append, hw1, hw2] at hle
        exact hle
      have aux_le : ∀ a b : ℕ, a ≤ b → b ≤ m → Γ.dist (w.getVert a) (w.getVert b) ≤ b - a := by
        intro a b hab hbm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 : Γ.dist (w.getVert a) (w.getVert (a + k)) ≤ k := by
            have hk := ih (by omega) (by omega)
            omega
          have h2 : Γ.Adj (w.getVert (a + k)) (w.getVert (a + k + 1)) :=
            w.adj_getVert_succ (by omega : a + k < w.length)
          have h3 : Γ.dist (w.getVert (a + k)) (w.getVert (a + k + 1)) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr h2
          have htri := dist_tri (w.getVert a) (w.getVert (a + k)) (w.getVert (a + k + 1))
          rw [← add_assoc]
          omega
      have aux_eq : ∀ a b : ℕ, a ≤ b → b ≤ m → Γ.dist (w.getVert a) (w.getVert b) = b - a := by
        intro a b hab hbm
        have hle := aux_le a b hab hbm
        have h1 : Γ.dist (w.getVert 0) (w.getVert a) ≤ a := by
          have := aux_le 0 a (Nat.zero_le a) (by omega); omega
        have h2 : Γ.dist (w.getVert b) (w.getVert m) ≤ m - b := aux_le b m hbm le_rfl
        have h0 : w.getVert 0 = pq.1 := w.getVert_zero
        have hm_end : w.getVert m = pq.2 := by rw [← hw_len]; exact w.getVert_length
        have htri1 := dist_tri (w.getVert 0) (w.getVert a) (w.getVert m)
        have htri2 := dist_tri (w.getVert a) (w.getVert b) (w.getVert m)
        rw [h0, hm_end, hdist_pq] at htri1
        rw [hm_end] at htri2
        rw [h0] at h1; rw [hm_end] at h2
        omega
      intro i j
      have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
      have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
      rcases le_total i.val j.val with hij | hji
      · have h := aux_eq i.val j.val hij hj
        have hnat : |(i.val : ℤ) - (j.val : ℤ)|.natAbs = j.val - i.val := by
          zify [hij]
          rw [abs_of_nonneg (abs_nonneg _), abs_of_nonpos (by omega)]
          omega
        rw [hnat]; exact h
      · have h := aux_eq j.val i.val hji hi
        rw [SimpleGraph.dist_comm] at h
        have hnat : |(i.val : ℤ) - (j.val : ℤ)|.natAbs = i.val - j.val := by
          zify [hji]
          rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (by omega)]
        rw [hnat]; exact h
    have hv_inj : Function.Injective v := by
      intro i j h
      have h0 : Γ.dist (v i) (v j) = 0 := by rw [h, SimpleGraph.dist_self]
      rw [hv_dist] at h0
      have hnat : |(i.val : ℤ) - (j.val : ℤ)| = 0 := Int.natAbs_eq_zero.mp h0
      ext
      exact Int.ofNat.inj (sub_eq_zero.mp (abs_eq_zero.mp hnat))
    have hv_adj_iff : ∀ i j : Fin (m + 1), Γ.Adj (v i) (v j) ↔ |(i.val : ℤ) - (j.val : ℤ)| = 1 := by
      intro i j
      rw [← SimpleGraph.dist_eq_one_iff_adj, hv_dist]
      have hnn : 0 ≤ |(i.val : ℤ) - (j.val : ℤ)| := abs_nonneg _
      constructor <;> intro h <;> omega
    -- Contiguous neighbor interval on `v` for any `u ∉ Set.range v`
    have hno_gap : ∀ (u : V), u ∉ Set.range v →
        ∀ (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m), a + 2 ≤ b →
        Γ.Adj u (v ⟨a, by omega⟩) → Γ.Adj u (v ⟨b, by omega⟩) →
        ∀ (c : ℕ) (_ : a ≤ c) (hcb : c ≤ b), Γ.Adj u (v ⟨c, by omega⟩) := by
      intro u hu a b ha hb hab hadj_a hadj_b c hca hcb
      -- Strong induction on `b - a`
      suffices aux : ∀ (d a b : ℕ) (ha : a ≤ m) (hb : b ≤ m), b - a = d → a + 2 ≤ b →
          Γ.Adj u (v ⟨a, by omega⟩) → Γ.Adj u (v ⟨b, by omega⟩) →
          ∀ (c : ℕ) (_ : a ≤ c) (hcb : c ≤ b), Γ.Adj u (v ⟨c, by omega⟩) by
        exact aux (b - a) a b ha hb rfl hab hadj_a hadj_b c hca hcb
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro a b ha hb hd hab hadj_a hadj_b c hca hcb
        rcases eq_or_lt_of_le hca with rfl | hca_lt
        · exact hadj_a
        rcases eq_or_lt_of_le hcb with rfl | hcb_lt
        · exact hadj_b
        have hex_next : ∃ (c' : ℕ) (h1 : a < c') (h2 : c' ≤ b), Γ.Adj u (v ⟨c', by omega⟩) :=
          ⟨b, by omega, le_rfl, hadj_b⟩
        let c1 := Nat.find hex_next
        have hc1_spec := Nat.find_spec hex_next
        have hc1_gt : a < c1 := hc1_spec.1
        have hc1_le : c1 ≤ b := hc1_spec.2.1
        have hc1_adj : Γ.Adj u (v ⟨c1, by omega⟩) := hc1_spec.2.2
        have hc1_min : ∀ (x : ℕ) (_ : a < x) (_ : x < c1), ¬ Γ.Adj u (v ⟨x, by omega⟩) := by
          intro x hax hxc hcon
          have hle := Nat.find_min' hex_next ⟨hax, by omega, hcon⟩
          omega
        by_cases hc1_eq : c1 = a + 1
        · -- Recurse on `(a + 1, b)`
          have hc1_adj' : Γ.Adj u (v ⟨a + 1, by omega⟩) := by
            have heq : (⟨c1, by omega⟩ : Fin (m + 1)) = ⟨a + 1, by omega⟩ := by ext; exact hc1_eq
            rwa [heq] at hc1_adj
          by_cases hc_eq : c = a + 1
          · subst hc_eq; exact hc1_adj'
          · by_cases hab' : (a + 1) + 2 ≤ b
            · exact ih (b - (a + 1)) (by omega) (a + 1) b (by omega) hb rfl hab'
                hc1_adj' hadj_b c (by omega) hcb
            · omega
        · -- `c1 ≥ a + 2`: `(u, v a, ..., v c1)` is an induced cycle of length `c1 - a + 2 ≥ 4`!
          exfalso
          let k := c1 - a + 2
          have hk4 : 4 ≤ k := by omega
          let g : Fin k → V := fun i =>
            if hi : i.val = 0 then u
            else v ⟨a + (i.val - 1), by omega⟩
          have hg_inj : Function.Injective g := by
            intro i j hij
            by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
            · ext; omega
            · exfalso; simp only [g, dif_pos hi, dif_neg hj] at hij; exact hu ⟨_, hij.symm⟩
            · exfalso; simp only [g, dif_neg hi, dif_pos hj] at hij; exact hu ⟨_, hij⟩
            · simp only [g, dif_neg hi, dif_neg hj] at hij
              have heq := congrArg Fin.val (hv_inj hij)
              ext; simp at heq; omega
          have hg_adj : ∀ i j : Fin k, Γ.Adj (g i) (g j) ↔ (cycleGraph k).Adj i j := by
            intro i j
            by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
            · simp only [g, dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj),
                cycleGraph]
              exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, fun h => (h.1 (Fin.ext (by omega))).elim⟩
            · simp only [g, dif_pos hi, dif_neg hj]
              have hj_lt := j.isLt
              constructor
              · intro hadj
                have hne : i ≠ j := fun h => hj (by rw [← h]; exact hi)
                by_cases hj1 : j.val = 1
                · refine ⟨hne, Or.inr ?_⟩
                  simp [Fin.sub_def, hi, hj1, Nat.mod_eq_of_lt (by omega : 1 < k)]
                · by_cases hjl : j.val = k - 1
                  · refine ⟨hne, Or.inl ?_⟩
                    simp only [Fin.sub_def, hi, hjl, Nat.add_zero]
                    rw [Nat.mod_eq_of_lt (by omega : k - (k - 1) < k)]
                    omega
                  · exfalso
                    have hcon := hc1_min (a + (j.val - 1)) (by omega) (by omega)
                    exact hcon hadj
              · rintro ⟨_, h⟩
                rcases h with h | h
                · have hjl : j.val = k - 1 := by
                    have := congrArg id h
                    simp [Fin.sub_def, hi] at this
                    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
                    rw [Nat.mod_eq_of_lt (by omega : k - j.val < k)] at this
                    omega
                  have heq : (⟨a + (j.val - 1), by omega⟩ : Fin (m + 1)) = ⟨c1, by omega⟩ := by
                    ext; simp [hjl, k]; omega
                  rw [heq]; exact hc1_adj
                · have hj1 : j.val = 1 := by
                    have := congrArg id h
                    simp [Fin.sub_def, hi] at this
                    rw [Nat.mod_eq_of_lt (by omega : j.val < k)] at this
                    exact this
                  have heq : (⟨a + (j.val - 1), by omega⟩ : Fin (m + 1)) = ⟨a, by omega⟩ := by
                    ext; simp [hj1]
                  rw [heq]; exact hadj_a
            · simp only [g, dif_neg hi, dif_pos hj]
              have hi_lt := i.isLt
              constructor
              · intro hadj
                have hne : i ≠ j := fun h => hi (by rw [h]; exact hj)
                by_cases hi1 : i.val = 1
                · refine ⟨hne, Or.inl ?_⟩
                  simp [Fin.sub_def, hj, hi1, Nat.mod_eq_of_lt (by omega : 1 < k)]
                · by_cases hil : i.val = k - 1
                  · refine ⟨hne, Or.inr ?_⟩
                    simp only [Fin.sub_def, hj, hil, Nat.add_zero]
                    rw [Nat.mod_eq_of_lt (by omega : k - (k - 1) < k)]
                    omega
                  · exfalso
                    have hcon := hc1_min (a + (i.val - 1)) (by omega) (by omega)
                    exact hcon hadj.symm
              · rintro ⟨_, h⟩
                rcases h with h | h
                · have hi1 : i.val = 1 := by
                    have := congrArg id h
                    simp [Fin.sub_def, hj] at this
                    rw [Nat.mod_eq_of_lt (by omega : i.val < k)] at this
                    exact this
                  have heq : (⟨a + (i.val - 1), by omega⟩ : Fin (m + 1)) = ⟨a, by omega⟩ := by
                    ext; simp [hi1]
                  rw [heq]; exact hadj_a.symm
                · have hil : i.val = k - 1 := by
                    have := congrArg id h
                    simp [Fin.sub_def, hj] at this
                    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
                    rw [Nat.mod_eq_of_lt (by omega : k - i.val < k)] at this
                    omega
                  have heq : (⟨a + (i.val - 1), by omega⟩ : Fin (m + 1)) = ⟨c1, by omega⟩ := by
                    ext; simp [hil, k]; omega
                  rw [heq]; exact hc1_adj.symm
            · simp only [g, dif_neg hi, dif_neg hj, hv_adj_iff]
              have hi_lt := i.isLt; have hj_lt := j.isLt
              have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi
              have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj
              have hk1 : 1 < k := lt_of_lt_of_le (by omega) hk4
              constructor
              · intro hadj
                have h_abs : |(i.val : ℤ) - (j.val : ℤ)| = 1 := by
                  zify [hi1, hj1] at hadj
                  rwa [show (a : ℤ) + (i.val - 1) - (a + (j.val - 1)) = i.val - j.val by ring] at hadj
                have hne : i ≠ j := by intro h; subst h; simp at h_abs
                refine ⟨hne, ?_⟩
                by_cases hgt : j.val < i.val
                · left
                  have h_eq : i.val = j.val + 1 := by
                    rw [abs_of_pos (by omega : (0 : ℤ) < i.val - j.val)] at h_abs; omega
                  simp only [Fin.sub_def]
                  rw [h_eq, ← add_assoc, Nat.sub_add_cancel (le_of_lt hj_lt), Nat.add_mod, Nat.mod_self,
                    Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk1]
                · right
                  have h_eq : j.val = i.val + 1 := by
                    rw [abs_of_nonpos (by omega : (i.val : ℤ) - j.val ≤ 0)] at h_abs; omega
                  simp only [Fin.sub_def]
                  rw [h_eq, ← add_assoc, Nat.sub_add_cancel (le_of_lt hi_lt), Nat.add_mod, Nat.mod_self,
                    Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk1]
              · rintro ⟨_, h | h⟩
                · simp only [Fin.sub_def] at h
                  have h_eq : i.val = j.val + 1 := by
                    by_cases hij : j.val ≤ i.val
                    · rw [show k - j.val + i.val = k + (i.val - j.val) by omega, Nat.add_mod, Nat.mod_self,
                        Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : i.val - j.val < k)] at h
                      omega
                    · rw [Nat.mod_eq_of_lt (by omega : k - j.val + i.val < k)] at h
                      omega
                  zify [hi1, hj1]; rw [h_eq]; simp
                · simp only [Fin.sub_def] at h
                  have h_eq : j.val = i.val + 1 := by
                    by_cases hji : i.val ≤ j.val
                    · rw [show k - i.val + j.val = k + (j.val - i.val) by omega, Nat.add_mod, Nat.mod_self,
                        Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : j.val - i.val < k)] at h
                      omega
                    · rw [Nat.mod_eq_of_lt (by omega : k - i.val + j.val < k)] at h
                      omega
                  zify [hi1, hj1]; rw [h_eq]; simp
          exact hchord k hk4 (hasInducedCycle_of_fn hk4 g hg_inj hg_adj)
    -- 1. Single-end exclusions at `0` and `m`
    have no_single_end_0 : ∀ y : V, y ∉ Set.range v → Γ.Adj y (v ⟨0, by omega⟩) →
        ∃ j : Fin (m + 1), j.val ≠ 0 ∧ Γ.Adj y (v j) := by
      intro y hy hy0
      by_contra h
      push Not at h
      exact no_single_end hconn hno hchord hm2 hm_le v hv_dist hv_inj hv_adj_iff hno_gap hy hy0 h
    have no_single_end_m : ∀ y : V, y ∉ Set.range v → Γ.Adj y (v ⟨m, by omega⟩) →
        ∃ j : Fin (m + 1), j.val ≠ m ∧ Γ.Adj y (v j) := by
      let v_rev : Fin (m + 1) → V := fun i => v ⟨m - i.val, by omega⟩
      have hv_rev_dist : ∀ i j : Fin (m + 1), Γ.dist (v_rev i) (v_rev j) = |(i.val : ℤ) - (j.val : ℤ)|.natAbs := by
        intro i j
        simp only [v_rev, hv_dist]
        congr 1
        have hi := Nat.lt_succ_iff.mp i.isLt
        have hj := Nat.lt_succ_iff.mp j.isLt
        rw [Int.ofNat_sub hi, Int.ofNat_sub hj, show (m : ℤ) - ↑↑i - ((m : ℤ) - ↑↑j) = -(↑↑i - ↑↑j) by ring, abs_neg]
      have hv_rev_inj : Function.Injective v_rev := by
        intro i j h
        have heq := congrArg Fin.val (hv_inj h)
        ext; dsimp at heq; omega
      have hv_rev_adj : ∀ i j : Fin (m + 1), Γ.Adj (v_rev i) (v_rev j) ↔ |(i.val : ℤ) - (j.val : ℤ)| = 1 := by
        intro i j
        simp only [v_rev, hv_adj_iff]
        have hi := Nat.lt_succ_iff.mp i.isLt
        have hj := Nat.lt_succ_iff.mp j.isLt
        zify [hi, hj]
        rw [show (m : ℤ) - i.val - (m - j.val) = -(i.val - j.val) by ring, abs_neg]
      have hno_gap_rev : ∀ (u : V), u ∉ Set.range v_rev →
          ∀ (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m), a + 2 ≤ b →
          Γ.Adj u (v_rev ⟨a, by omega⟩) → Γ.Adj u (v_rev ⟨b, by omega⟩) →
          ∀ (c : ℕ) (_ : a ≤ c) (hcb : c ≤ b), Γ.Adj u (v_rev ⟨c, by omega⟩) := by
        intro u hu a b ha hb hab hadj_a hadj_b c hca hcb
        have hu' : u ∉ Set.range v := by
          rintro ⟨j, rfl⟩
          exact hu ⟨⟨m - j.val, by omega⟩, by simp only [v_rev]; congr 1; ext; dsimp; have := j.isLt; omega⟩
        dsimp only [v_rev] at hadj_a hadj_b ⊢
        exact hno_gap u hu' (m - b) (m - a) (by omega) (by omega) (by omega) hadj_b hadj_a (m - c) (by omega) (by omega)
      intro y hy hym
      have hy' : y ∉ Set.range v_rev := by
        rintro ⟨j, rfl⟩; exact hy ⟨_, rfl⟩
      have hym' : Γ.Adj y (v_rev ⟨0, by omega⟩) := by simpa [v_rev] using hym
      by_contra h
      push Not at h
      have h' : ∀ j : Fin (m + 1), j.val ≠ 0 → ¬ Γ.Adj y (v_rev j) := by
        intro j hj0
        exact h ⟨m - j.val, by omega⟩ (by dsimp; have := j.isLt; omega)
      exact no_single_end hconn hno hchord hm2 hm_le v_rev hv_rev_dist hv_rev_inj hv_rev_adj hno_gap_rev hy' hym' h'
    -- 2. Every `u ∉ Set.range v` has at least one neighbor in `Set.range v`
    have h_has_nbr : ∀ u : V, u ∉ Set.range v → ∃ j : Fin (m + 1), Γ.Adj u (v j) := by
      intro u hu
      by_contra hnone
      push Not at hnone
      obtain ⟨w, hw_len⟩ := (hconn.preconnected u (v ⟨0, by omega⟩)).exists_walk_length_eq_dist
      have hex_k : ∃ (k : ℕ) (_ : k ≤ w.length), ∃ j : Fin (m + 1), Γ.Adj (w.getVert k) (v j) := by
        have hw_pos : 0 < w.length := by
          by_contra h0
          have hz : w.length = 0 := by omega
          exact hu ⟨⟨0, by omega⟩, (SimpleGraph.Walk.eq_of_length_eq_zero hz).symm⟩
        refine ⟨w.length - 1, Nat.sub_le _ _, ⟨0, by omega⟩, ?_⟩
        have hadj := w.adj_getVert_succ (by omega : w.length - 1 < w.length)
        rwa [Nat.sub_add_cancel hw_pos, w.getVert_length] at hadj
      let k := Nat.find hex_k
      have hk_spec := Nat.find_spec hex_k
      have hk_le : k ≤ w.length := hk_spec.1
      obtain ⟨j0, hj0_adj⟩ := hk_spec.2
      have hk_pos : 0 < k := by
        by_contra h0
        have hz : Nat.find hex_k = 0 := by omega
        rw [hz, w.getVert_zero] at hj0_adj
        exact hnone j0 hj0_adj
      have hk_min : ∀ t : ℕ, t < k → ∀ j : Fin (m + 1), ¬ Γ.Adj (w.getVert t) (v j) := by
        intro t ht j hadj
        exact absurd (Nat.find_min' hex_k ⟨by omega, j, hadj⟩) (by omega)
      let z := w.getVert k
      let z' := w.getVert (k - 1)
      have hz'_adj : Γ.Adj z' z := by
        have h := w.adj_getVert_succ (by omega : k - 1 < w.length)
        rwa [Nat.sub_add_cancel hk_pos] at h
      have hz'_no : ∀ j : Fin (m + 1), ¬ Γ.Adj z' (v j) := hk_min (k - 1) (by omega)
      have hz'_out : z' ∉ Set.range v := by
        rintro ⟨j, hj⟩
        have h0 : z' = v j := hj.symm
        have hj_lt := j.isLt
        by_cases hj0' : j.val = 0
        · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0'
          rw [heq] at h0
          exact hz'_no ⟨1, by omega⟩ (h0 ▸ (hv_adj_iff ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (by simp))
        · exact hz'_no ⟨j.val - 1, by omega⟩ (h0 ▸ (hv_adj_iff j ⟨j.val - 1, by omega⟩).mpr (by
            rw [Int.ofNat_sub (Nat.pos_of_ne_zero hj0')]; simp))
      have hz_out : z ∉ Set.range v := by
        rintro ⟨j, hj⟩
        exact hz'_no j (hj ▸ hz'_adj)
      let nbrs := Finset.univ.filter (fun j : Fin (m + 1) => Γ.Adj z (v j))
      have hnbrs_ne : nbrs.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_adj⟩⟩
      let a := (nbrs.image Fin.val).min' (hnbrs_ne.image _)
      let b := (nbrs.image Fin.val).max' (hnbrs_ne.image _)
      have ha_mem := Finset.min'_mem (nbrs.image Fin.val) (hnbrs_ne.image _)
      have hb_mem := Finset.max'_mem (nbrs.image Fin.val) (hnbrs_ne.image _)
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem hb_mem
      obtain ⟨fa, hfa_adj, hfa_eq⟩ := ha_mem
      obtain ⟨fb, hfb_adj, hfb_eq⟩ := hb_mem
      have ha_le_m : a ≤ m := by
        change (nbrs.image Fin.val).min' (hnbrs_ne.image _) ≤ m
        rw [← hfa_eq]; exact Nat.lt_succ_iff.mp fa.isLt
      have hb_le_m : b ≤ m := by
        change (nbrs.image Fin.val).max' (hnbrs_ne.image _) ≤ m
        rw [← hfb_eq]; exact Nat.lt_succ_iff.mp fb.isLt
      have hab_le : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem _ _)
      have hz_a : Γ.Adj z (v ⟨a, by omega⟩) := by
        have heq : (⟨a, by omega⟩ : Fin (m + 1)) = fa :=
          Fin.ext (by change (nbrs.image Fin.val).min' (hnbrs_ne.image _) = fa.val; rw [hfa_eq])
        rw [heq]; exact (Finset.mem_filter.mp hfa_adj).2
      have hz_b : Γ.Adj z (v ⟨b, by omega⟩) := by
        have heq : (⟨b, by omega⟩ : Fin (m + 1)) = fb :=
          Fin.ext (by change (nbrs.image Fin.val).max' (hnbrs_ne.image _) = fb.val; rw [hfb_eq])
        rw [heq]; exact (Finset.mem_filter.mp hfb_adj).2
      have ha_min : ∀ j : Fin (m + 1), Γ.Adj z (v j) → a ≤ j.val := fun j hj =>
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      have hb_max : ∀ j : Fin (m + 1), Γ.Adj z (v j) → j.val ≤ b := fun j hj =>
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      have hz'_ne_z : z' ≠ z := fun h => Γ.loopless.irrefl _ (h ▸ hz'_adj)
      have h_single_conn : ∀ x : V, (Γ.induce ({x} : Set V)).Connected := fun x => by
        refine { nonempty := ⟨⟨x, rfl⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
        rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq; exact SimpleGraph.Reachable.refl _
      have h_pair_conn : ∀ x y : V, Γ.Adj x y → (Γ.induce ({x, y} : Set V)).Connected := fun x y hxy => by
        refine { nonempty := ⟨⟨x, Set.mem_insert _ _⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (by exact hxy)
        · exact SimpleGraph.Adj.reachable (by exact hxy.symm)
        · exact SimpleGraph.Reachable.refl _
      by_cases hab2 : a + 2 ≤ b
      · -- `C = {z}`, `L₁ = {v a}`, `L₂ = {v b}`, `L₃ = {z'}`
        have h12 : v ⟨a, by omega⟩ ≠ v ⟨b, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
        have h13 : v ⟨a, by omega⟩ ≠ z' := fun h => hz'_out ⟨_, h⟩
        have h23 : v ⟨b, by omega⟩ ≠ z' := fun h => hz'_out ⟨_, h⟩
        have hC1 : z ≠ v ⟨a, by omega⟩ := fun h => hz_out ⟨_, h.symm⟩
        have hC2 : z ≠ v ⟨b, by omega⟩ := fun h => hz_out ⟨_, h.symm⟩
        exact hno (hasFusionMinor_tripod_of_finsets {z} {v ⟨a, by omega⟩} {v ⟨b, by omega⟩} {z'}
          (by simp) (by simp) (by simp) (by simp)
          (Finset.disjoint_singleton.mpr hC1) (Finset.disjoint_singleton.mpr hC2) (Finset.disjoint_singleton.mpr hz'_ne_z.symm)
          (Finset.disjoint_singleton.mpr h12) (Finset.disjoint_singleton.mpr h13) (Finset.disjoint_singleton.mpr h23)
          (by rw [Finset.coe_singleton]; exact h_single_conn z)
          (by rw [Finset.coe_singleton]; exact h_single_conn (v ⟨a, by omega⟩))
          (by rw [Finset.coe_singleton]; exact h_single_conn (v ⟨b, by omega⟩))
          (by rw [Finset.coe_singleton]; exact h_single_conn z')
          ⟨z, by simp, v ⟨a, by omega⟩, by simp, hz_a⟩
          ⟨z, by simp, v ⟨b, by omega⟩, by simp, hz_b⟩
          ⟨z, by simp, z', by simp, hz'_adj.symm⟩
          ⟨v ⟨a, by omega⟩, by simp, v ⟨b, by omega⟩, by simp,
            fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk] at h; rw [abs_of_neg (by omega : (a : ℤ) - b < 0)] at h; omega⟩
          ⟨v ⟨a, by omega⟩, by simp, z', by simp, fun h => hz'_no _ h.symm⟩
          ⟨v ⟨b, by omega⟩, by simp, z', by simp, fun h => hz'_no _ h.symm⟩)
      · by_cases hab_eq : a = b
        · by_cases ha0 : a = 0
          · have hz0 : Γ.Adj z (v ⟨0, by omega⟩) := by convert hz_a using 2; ext; exact ha0.symm
            obtain ⟨j, hj0', hj_adj'⟩ := no_single_end_0 z hz_out hz0
            have h1 := ha_min j hj_adj'
            have h2 := hb_max j hj_adj'
            omega
          · by_cases ham : a = m
            · have hzm : Γ.Adj z (v ⟨m, by omega⟩) := by convert hz_a using 2; ext; exact ham.symm
              obtain ⟨j, hjm', hj_adj'⟩ := no_single_end_m z hz_out hzm
              have h1 := ha_min j hj_adj'
              have h2 := hb_max j hj_adj'
              omega
            · -- `1 ≤ a = b ≤ m - 1`: `C = {v a}`, `L₁ = {v (a-1)}`, `L₂ = {v (a+1)}`, `L₃ = {z}`
              have hC1 : v ⟨a, by omega⟩ ≠ v ⟨a - 1, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
              have hC2 : v ⟨a, by omega⟩ ≠ v ⟨a + 1, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
              have hC3 : v ⟨a, by omega⟩ ≠ z := fun h => hz_out ⟨_, h⟩
              have h12 : v ⟨a - 1, by omega⟩ ≠ v ⟨a + 1, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
              have h13 : v ⟨a - 1, by omega⟩ ≠ z := fun h => hz_out ⟨_, h⟩
              have h23 : v ⟨a + 1, by omega⟩ ≠ z := fun h => hz_out ⟨_, h⟩
              exact hno (hasFusionMinor_tripod_of_finsets {v ⟨a, by omega⟩} {v ⟨a - 1, by omega⟩} {v ⟨a + 1, by omega⟩} {z}
                (by simp) (by simp) (by simp) (by simp)
                (Finset.disjoint_singleton.mpr hC1) (Finset.disjoint_singleton.mpr hC2) (Finset.disjoint_singleton.mpr hC3)
                (Finset.disjoint_singleton.mpr h12) (Finset.disjoint_singleton.mpr h13) (Finset.disjoint_singleton.mpr h23)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                ⟨v ⟨a, by omega⟩, by simp, v ⟨a - 1, by omega⟩, by simp,
                  by rw [hv_adj_iff]; simp only [Fin.val_mk]; rw [Int.ofNat_sub (by omega)]; simp⟩
                ⟨v ⟨a, by omega⟩, by simp, v ⟨a + 1, by omega⟩, by simp,
                  by rw [hv_adj_iff]; simp only [Fin.val_mk]; push_cast; simp⟩
                ⟨v ⟨a, by omega⟩, by simp, z, by simp, hz_a.symm⟩
                ⟨v ⟨a - 1, by omega⟩, by simp, v ⟨a + 1, by omega⟩, by simp,
                  fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk] at h; rw [Int.ofNat_sub (by omega), Nat.cast_add, Nat.cast_one, abs_of_neg (by omega)] at h; omega⟩
                ⟨v ⟨a - 1, by omega⟩, by simp, z, by simp, fun h => by have := ha_min ⟨a - 1, by omega⟩ h.symm; dsimp at this; omega⟩
                ⟨v ⟨a + 1, by omega⟩, by simp, z, by simp, fun h => by have := hb_max ⟨a + 1, by omega⟩ h.symm; dsimp at this; omega⟩)
        · -- `b = a + 1`
          have hb_eq : b = a + 1 := by omega
          by_cases ha0 : a = 0
          · -- `a = 0, b = 1`: `C = {v 1, z}`, `L₁ = {v 0}`, `L₂ = {v 2}`, `L₃ = {z'}`
            have hz1 : Γ.Adj z (v ⟨1, by omega⟩) := by convert hz_b using 2; ext; dsimp; omega
            have h01 : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
            have h21 : v ⟨2, by omega⟩ ≠ v ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
            have h02 : v ⟨0, by omega⟩ ≠ v ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
            exact hno (hasFusionMinor_tripod_of_finsets {v ⟨1, by omega⟩, z} {v ⟨0, by omega⟩} {v ⟨2, by omega⟩} {z'}
              (by simp) (by simp) (by simp) (by simp)
              (Finset.disjoint_left.mpr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) h <;> first | exact h01.symm h | exact hz_out ⟨_, h.symm⟩))
              (Finset.disjoint_left.mpr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) h <;> first | exact h21.symm h | exact hz_out ⟨_, h.symm⟩))
              (Finset.disjoint_left.mpr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) h <;> first | exact hz'_out ⟨_, h⟩ | exact hz'_ne_z.symm h))
              (Finset.disjoint_singleton.mpr h02)
              (Finset.disjoint_singleton.mpr (fun h : v ⟨0, by omega⟩ = z' => hz'_out ⟨_, h⟩))
              (Finset.disjoint_singleton.mpr (fun h : v ⟨2, by omega⟩ = z' => hz'_out ⟨_, h⟩))
              (by rw [Finset.coe_insert, Finset.coe_singleton]; exact h_pair_conn (v ⟨1, by omega⟩) z hz1.symm)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              ⟨v ⟨1, by omega⟩, by simp, v ⟨0, by omega⟩, by simp, by rw [hv_adj_iff]; simp⟩
              ⟨v ⟨1, by omega⟩, by simp, v ⟨2, by omega⟩, by simp, by rw [hv_adj_iff]; simp⟩
              ⟨z, by simp, z', by simp, hz'_adj.symm⟩
              ⟨v ⟨0, by omega⟩, by simp, v ⟨2, by omega⟩, by simp, fun h => by rw [hv_adj_iff] at h; simp at h⟩
              ⟨v ⟨0, by omega⟩, by simp, z', by simp, fun h => hz'_no _ h.symm⟩
              ⟨v ⟨2, by omega⟩, by simp, z', by simp, fun h => hz'_no _ h.symm⟩)
          · -- `a ≥ 1`: `C = {v a, z}`, `L₁ = {v (a-1)}`, `L₂ = {v (a+1)}`, `L₃ = {z'}`
            have ha1 : v ⟨a - 1, by omega⟩ ≠ v ⟨a, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
            have ha2 : v ⟨a + 1, by omega⟩ ≠ v ⟨a, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
            have h12 : v ⟨a - 1, by omega⟩ ≠ v ⟨a + 1, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
            exact hno (hasFusionMinor_tripod_of_finsets {v ⟨a, by omega⟩, z} {v ⟨a - 1, by omega⟩} {v ⟨a + 1, by omega⟩} {z'}
              (by simp) (by simp) (by simp) (by simp)
              (Finset.disjoint_left.mpr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) h <;> first | exact ha1.symm h | exact hz_out ⟨_, h.symm⟩))
              (Finset.disjoint_left.mpr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) h <;> first | exact ha2.symm h | exact hz_out ⟨_, h.symm⟩))
              (Finset.disjoint_left.mpr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) h <;> first | exact hz'_out ⟨_, h⟩ | exact hz'_ne_z.symm h))
              (Finset.disjoint_singleton.mpr h12)
              (Finset.disjoint_singleton.mpr (fun h : v ⟨a - 1, by omega⟩ = z' => hz'_out ⟨_, h⟩))
              (Finset.disjoint_singleton.mpr (fun h : v ⟨a + 1, by omega⟩ = z' => hz'_out ⟨_, h⟩))
              (by rw [Finset.coe_insert, Finset.coe_singleton]; exact h_pair_conn (v ⟨a, by omega⟩) z hz_a.symm)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              ⟨v ⟨a, by omega⟩, by simp, v ⟨a - 1, by omega⟩, by simp,
                by rw [hv_adj_iff]; simp only [Fin.val_mk]; rw [Int.ofNat_sub (by omega)]; simp⟩
              ⟨v ⟨a, by omega⟩, by simp, v ⟨a + 1, by omega⟩, by simp,
                by rw [hv_adj_iff]; simp only [Fin.val_mk]; push_cast; simp⟩
              ⟨z, by simp, z', by simp, hz'_adj.symm⟩
              ⟨v ⟨a - 1, by omega⟩, by simp, v ⟨a + 1, by omega⟩, by simp,
                fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk] at h; rw [Int.ofNat_sub (by omega), Nat.cast_add, Nat.cast_one, abs_of_neg (by omega)] at h; omega⟩
              ⟨v ⟨a - 1, by omega⟩, by simp, z', by simp, fun h => hz'_no _ h.symm⟩
              ⟨v ⟨a + 1, by omega⟩, by simp, z', by simp, fun h => hz'_no _ h.symm⟩)
    -- 3. For every `u ∉ Set.range v`, characterize `N(u) ∩ Set.range v`
    let minN : ∀ u : V, u ∉ Set.range v → ℕ := fun u hu =>
      ((Finset.univ.filter (fun j : Fin (m + 1) => Γ.Adj u (v j))).image Fin.val).min'
        (by obtain ⟨j, hj⟩ := h_has_nbr u hu; exact ⟨j.val, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩)
    let maxN : ∀ u : V, u ∉ Set.range v → ℕ := fun u hu =>
      ((Finset.univ.filter (fun j : Fin (m + 1) => Γ.Adj u (v j))).image Fin.val).max'
        (by obtain ⟨j, hj⟩ := h_has_nbr u hu; exact ⟨j.val, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩)
    have h_int_prop : ∀ (u : V) (hu : u ∉ Set.range v),
        minN u hu ≤ maxN u hu ∧ maxN u hu ≤ m ∧
        Γ.Adj u (v ⟨minN u hu, by
          have := Finset.min'_mem _ (by obtain ⟨j, hj⟩ := h_has_nbr u hu; exact ⟨j.val, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩ : ((Finset.univ.filter (fun j : Fin (m + 1) => Γ.Adj u (v j))).image Fin.val).Nonempty)
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at this
          obtain ⟨j, _, hj⟩ := this; have hj' : j.val = minN u hu := hj; rw [← hj']; exact j.isLt⟩) ∧
        Γ.Adj u (v ⟨maxN u hu, by
          have := Finset.max'_mem _ (by obtain ⟨j, hj⟩ := h_has_nbr u hu; exact ⟨j.val, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩ : ((Finset.univ.filter (fun j : Fin (m + 1) => Γ.Adj u (v j))).image Fin.val).Nonempty)
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at this
          obtain ⟨j, _, hj⟩ := this; have hj' : j.val = maxN u hu := hj; rw [← hj']; exact j.isLt⟩) ∧
        (∀ j : Fin (m + 1), Γ.Adj u (v j) ↔ minN u hu ≤ j.val ∧ j.val ≤ maxN u hu) ∧
        ((minN u hu = 0 ∧ maxN u hu = 1) ∨
         (minN u hu = m - 1 ∧ maxN u hu = m) ∨
         (maxN u hu = minN u hu + 2)) := by
      intro u hu
      let S := (Finset.univ.filter (fun j : Fin (m + 1) => Γ.Adj u (v j))).image Fin.val
      have hSne : S.Nonempty := by
        obtain ⟨j, hj⟩ := h_has_nbr u hu
        exact ⟨j.val, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩
      have ha_mem := Finset.min'_mem S hSne
      have hb_mem := Finset.max'_mem S hSne
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem hb_mem
      obtain ⟨fa, hfa_adj, hfa_eq⟩ := ha_mem
      obtain ⟨fb, hfb_adj, hfb_eq⟩ := hb_mem
      have ha_le_m : minN u hu ≤ m := by change S.min' hSne ≤ m; rw [← hfa_eq]; exact Nat.lt_succ_iff.mp fa.isLt
      have hb_le_m : maxN u hu ≤ m := by change S.max' hSne ≤ m; rw [← hfb_eq]; exact Nat.lt_succ_iff.mp fb.isLt
      have hab_le : minN u hu ≤ maxN u hu := Finset.min'_le _ _ (Finset.max'_mem S hSne)
      have hua : Γ.Adj u (v ⟨minN u hu, by omega⟩) := by convert hfa_adj using 2; exact Fin.ext hfa_eq.symm
      have hub : Γ.Adj u (v ⟨maxN u hu, by omega⟩) := by convert hfb_adj using 2; exact Fin.ext hfb_eq.symm
      have hiff : ∀ j : Fin (m + 1), Γ.Adj u (v j) ↔ minN u hu ≤ j.val ∧ j.val ≤ maxN u hu := by
        intro j
        constructor
        · intro hj
          exact ⟨Finset.min'_le S j.val (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩),
                 Finset.le_max' S j.val (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)⟩
        · rintro ⟨h1, h2⟩
          by_cases hab2 : minN u hu + 2 ≤ maxN u hu
          · convert hno_gap u hu (minN u hu) (maxN u hu) ha_le_m hb_le_m hab2 hua hub j.val h1 h2 using 2
          · have hj_eq : j = ⟨minN u hu, by omega⟩ ∨ j = ⟨maxN u hu, by omega⟩ := by
              have hj_lt := j.isLt
              by_cases h1' : j.val = minN u hu
              · left; exact Fin.ext h1'
              · right; refine Fin.ext ?_; change j.val = maxN u hu; omega
            rcases hj_eq with hj_eq | hj_eq
            · rw [hj_eq]; exact hua
            · rw [hj_eq]; exact hub
      refine ⟨hab_le, hb_le_m, hua, hub, hiff, ?_⟩
      -- Bound `maxN - minN ≤ 2`
      have h_le2 : maxN u hu ≤ minN u hu + 2 := by
        by_contra hgt
        have hd_le2 : Γ.dist (v ⟨minN u hu, by omega⟩) (v ⟨maxN u hu, by omega⟩) ≤ 2 := by
          let w2 : Γ.Walk (v ⟨minN u hu, by omega⟩) (v ⟨maxN u hu, by omega⟩) :=
            SimpleGraph.Walk.cons hua.symm (SimpleGraph.Walk.cons hub SimpleGraph.Walk.nil)
          exact (SimpleGraph.dist_le w2).trans (by rfl)
        rw [hv_dist] at hd_le2
        have hd_le2' : |(↑(minN u hu) : ℤ) - ↑(maxN u hu)| ≤ 2 := by
          have := Int.ofNat_le.mpr hd_le2
          dsimp only at this
          rwa [Int.ofNat_natAbs_of_nonneg (abs_nonneg _)] at this
        rw [abs_of_nonpos (by omega)] at hd_le2'
        omega
      have h_single_conn : ∀ x : V, (Γ.induce ({x} : Set V)).Connected := fun x => by
        refine { nonempty := ⟨⟨x, rfl⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
        rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq; exact SimpleGraph.Reachable.refl _
      have h_pair_conn : ∀ x y : V, Γ.Adj x y → (Γ.induce ({x, y} : Set V)).Connected := fun x y hxy => by
        refine { nonempty := ⟨⟨x, Set.mem_insert _ _⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (by exact hxy)
        · exact SimpleGraph.Adj.reachable (by exact hxy.symm)
        · exact SimpleGraph.Reachable.refl _
      rcases eq_or_lt_of_le hab_le with heq | hlt
      · exfalso
        by_cases ha0 : minN u hu = 0
        · have hu0 : Γ.Adj u (v ⟨0, by omega⟩) := by convert hua using 2; ext; exact ha0.symm
          obtain ⟨j, hj0', hj_adj'⟩ := no_single_end_0 u hu hu0
          have := (hiff j).mp hj_adj'; omega
        · by_cases ham : minN u hu = m
          · have hum : Γ.Adj u (v ⟨m, by omega⟩) := by convert hua using 2; ext; exact ham.symm
            obtain ⟨j, hjm', hj_adj'⟩ := no_single_end_m u hu hum
            have := (hiff j).mp hj_adj'; omega
          · refine hno (hasFusionMinor_tripod_of_finsets {v ⟨minN u hu, by omega⟩}
              {v ⟨minN u hu - 1, by omega⟩} {v ⟨minN u hu + 1, by omega⟩} {u}
              (by simp) (by simp) (by simp) (by simp)
              (Finset.disjoint_singleton.mpr (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega))
              (Finset.disjoint_singleton.mpr (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega))
              (Finset.disjoint_singleton.mpr (fun h : v ⟨minN u hu, by omega⟩ = u => hu ⟨_, h⟩))
              (Finset.disjoint_singleton.mpr (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega))
              (Finset.disjoint_singleton.mpr (fun h : v ⟨minN u hu - 1, by omega⟩ = u => hu ⟨_, h⟩))
              (Finset.disjoint_singleton.mpr (fun h : v ⟨minN u hu + 1, by omega⟩ = u => hu ⟨_, h⟩))
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              (by rw [Finset.coe_singleton]; exact h_single_conn _)
              ⟨v ⟨minN u hu, by omega⟩, by simp, v ⟨minN u hu - 1, by omega⟩, by simp,
                by rw [hv_adj_iff]; simp only [Fin.val_mk]; rw [Int.ofNat_sub (by omega)]; simp⟩
              ⟨v ⟨minN u hu, by omega⟩, by simp, v ⟨minN u hu + 1, by omega⟩, by simp,
                by rw [hv_adj_iff]; simp only [Fin.val_mk]; push_cast; simp⟩
              ⟨v ⟨minN u hu, by omega⟩, by simp, u, by simp, hua.symm⟩
              ⟨v ⟨minN u hu - 1, by omega⟩, by simp, v ⟨minN u hu + 1, by omega⟩, by simp,
                fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk] at h; rw [Int.ofNat_sub (by omega), Nat.cast_add, Nat.cast_one, abs_of_neg (by omega)] at h; omega⟩
              ⟨v ⟨minN u hu - 1, by omega⟩, by simp, u, by simp, fun h => by have := (hiff ⟨minN u hu - 1, by omega⟩).mp h.symm; dsimp at this; omega⟩
              ⟨v ⟨minN u hu + 1, by omega⟩, by simp, u, by simp, fun h => by have := (hiff ⟨minN u hu + 1, by omega⟩).mp h.symm; dsimp at this; omega⟩)
      · by_cases h2 : maxN u hu = minN u hu + 2
        · exact Or.inr (Or.inr h2)
        · have hb1 : maxN u hu = minN u hu + 1 := by omega
          by_cases ha0 : minN u hu = 0
          · exact Or.inl ⟨ha0, by omega⟩
          · by_cases hbm : maxN u hu = m
            · exact Or.inr (Or.inl ⟨by omega, hbm⟩)
            · exfalso
              refine hno (hasFusionMinor_tripod_of_finsets {v ⟨minN u hu, by omega⟩, v ⟨maxN u hu, by omega⟩}
                {v ⟨minN u hu - 1, by omega⟩} {v ⟨maxN u hu + 1, by omega⟩} {u}
                (by simp) (by simp) (by simp) (by simp)
                (Finset.disjoint_left.mpr (fun x hx hx' => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
                  rw [hx'] at hx
                  rcases hx with h | h <;> have := congrArg Fin.val (hv_inj h) <;> dsimp at this <;> omega))
                (Finset.disjoint_left.mpr (fun x hx hx' => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
                  rw [hx'] at hx
                  rcases hx with h | h <;> have := congrArg Fin.val (hv_inj h) <;> dsimp at this <;> omega))
                (Finset.disjoint_left.mpr (fun x hx hx' => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
                  rw [hx'] at hx
                  rcases hx with h | h <;> exact hu ⟨_, h.symm⟩))
                (Finset.disjoint_singleton.mpr (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega))
                (Finset.disjoint_singleton.mpr (fun h : v ⟨minN u hu - 1, by omega⟩ = u => hu ⟨_, h⟩))
                (Finset.disjoint_singleton.mpr (fun h : v ⟨maxN u hu + 1, by omega⟩ = u => hu ⟨_, h⟩))
                (by rw [Finset.coe_insert, Finset.coe_singleton]; exact h_pair_conn _ _ (by rw [hv_adj_iff]; simp only [Fin.val_mk, hb1]; push_cast; simp))
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                ⟨v ⟨minN u hu, by omega⟩, by simp, v ⟨minN u hu - 1, by omega⟩, by simp,
                  by rw [hv_adj_iff]; simp only [Fin.val_mk]; rw [Int.ofNat_sub (by omega)]; simp⟩
                ⟨v ⟨maxN u hu, by omega⟩, by simp, v ⟨maxN u hu + 1, by omega⟩, by simp,
                  by rw [hv_adj_iff]; simp only [Fin.val_mk]; push_cast; simp⟩
                ⟨v ⟨minN u hu, by omega⟩, by simp, u, by simp, hua.symm⟩
                ⟨v ⟨minN u hu - 1, by omega⟩, by simp, v ⟨maxN u hu + 1, by omega⟩, by simp,
                  fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk] at h; rw [Int.ofNat_sub (by omega), Nat.cast_add, Nat.cast_one, abs_of_neg (by omega)] at h; omega⟩
                ⟨v ⟨minN u hu - 1, by omega⟩, by simp, u, by simp, fun h => by have := (hiff ⟨minN u hu - 1, by omega⟩).mp h.symm; dsimp at this; omega⟩
                ⟨v ⟨maxN u hu + 1, by omega⟩, by simp, u, by simp, fun h => by have := (hiff ⟨maxN u hu + 1, by omega⟩).mp h.symm; dsimp at this; omega⟩)
    -- 4. Define `ℓ : V → Fin (m + 1)`
    let ℓ : V → Fin (m + 1) := fun x =>
      if hx : x ∈ Set.range v then Classical.choose hx
      else
        if h : maxN x hx = minN x hx + 2 then ⟨minN x hx + 1, by have := (h_int_prop x hx).2.1; omega⟩
        else if minN x hx = 0 then ⟨0, by omega⟩
        else ⟨m, by omega⟩
    have hℓ_v : ∀ i : Fin (m + 1), ℓ (v i) = i := fun i => by
      have hx : v i ∈ Set.range v := ⟨i, rfl⟩
      simp only [ℓ, dif_pos hx]
      exact hv_inj (Classical.choose_spec hx)
    have hℓ_surj : Function.Surjective ℓ := fun i => ⟨v i, hℓ_v i⟩
    have hℓ_nbr_v : ∀ (x : V) (j : Fin (m + 1)), x ∉ Set.range v →
        (Γ.Adj x (v j) ↔ |((ℓ x).val : ℤ) - (j.val : ℤ)| ≤ 1) := by
      intro x j hx
      have hp := h_int_prop x hx
      have hp1 := hp.1
      have hp2 := hp.2.1
      rw [hp.2.2.2.2.1 j]
      rcases hp.2.2.2.2.2 with ⟨h0, h1⟩ | ⟨hm1, hmm⟩ | h2
      · have hn2 : maxN x hx ≠ minN x hx + 2 := by omega
        have hℓ_eq : (ℓ x).val = 0 := by simp only [ℓ, dif_neg hx, dif_neg hn2, if_pos h0, Fin.val_mk]
        rw [hℓ_eq, h0, h1, Nat.cast_zero, abs_le]; constructor <;> intro h <;> omega
      · have hn2 : maxN x hx ≠ minN x hx + 2 := by omega
        have hn0 : minN x hx ≠ 0 := by omega
        have hℓ_eq : (ℓ x).val = m := by simp only [ℓ, dif_neg hx, dif_neg hn2, if_neg hn0, Fin.val_mk]
        rw [hℓ_eq, hm1, hmm, abs_le]; constructor <;> intro h <;> omega
      · have hℓ_eq : (ℓ x).val = minN x hx + 1 := by simp only [ℓ, dif_neg hx, dif_pos h2, Fin.val_mk]
        rw [hℓ_eq, h2, Nat.cast_add, Nat.cast_one, abs_le]; constructor <;> intro h <;> omega
    -- 5. Check `Γ.Adj x y ↔ x ≠ y ∧ |(ℓ x : ℤ) - (ℓ y : ℤ)| ≤ 1` for ALL `x y`
    have hℓ_adj : ∀ x y : V, Γ.Adj x y ↔ x ≠ y ∧ |((ℓ x).val : ℤ) - ((ℓ y).val : ℤ)| ≤ 1 := by
      intro x y
      by_cases hx : x ∈ Set.range v <;> by_cases hy : y ∈ Set.range v
      · obtain ⟨ix, rfl⟩ := hx; obtain ⟨iy, rfl⟩ := hy
        rw [hℓ_v ix, hℓ_v iy, hv_adj_iff]
        constructor
        · intro h
          refine ⟨fun heq => by have := hv_inj heq; subst this; simp at h, le_of_eq h⟩
        · rintro ⟨hne, hle⟩
          have hne' : ix.val ≠ iy.val := fun h => hne (congrArg v (Fin.ext h))
          rw [abs_le] at hle
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
      · obtain ⟨ix, rfl⟩ := hx
        rw [hℓ_v ix, SimpleGraph.adj_comm, hℓ_nbr_v y ix hy]
        constructor
        · intro h; exact ⟨fun heq => hy ⟨ix, heq⟩, by rwa [abs_sub_comm]⟩
        · rintro ⟨_, h⟩; rwa [abs_sub_comm]
      · obtain ⟨iy, rfl⟩ := hy
        rw [hℓ_v iy, hℓ_nbr_v x iy hx]
        constructor
        · intro h; exact ⟨fun heq => hx ⟨iy, heq.symm⟩, h⟩
        · exact And.right
      · -- Both `x, y ∉ Set.range v`
        have h_no_diff2 : ∀ a b : V, a ∉ Set.range v → b ∉ Set.range v →
            (ℓ b).val = (ℓ a).val + 2 → ¬ Γ.Adj a b := by
          intro a b ha hb hdiff hadj
          let la := (ℓ a).val
          have hla_eq : la = (ℓ a).val := rfl
          have hla1 : la + 2 ≤ m := by
            have := (ℓ b).isLt; omega
          have he_a0 : Γ.Adj a (v ⟨la, by omega⟩) := (hℓ_nbr_v a ⟨la, by omega⟩ ha).mpr (by simp only [Fin.val_mk, hla_eq]; rw [abs_le]; constructor <;> omega)
          have he_a1 : Γ.Adj a (v ⟨la + 1, by omega⟩) := (hℓ_nbr_v a ⟨la + 1, by omega⟩ ha).mpr (by simp only [Fin.val_mk, hla_eq]; rw [abs_le]; constructor <;> omega)
          have hn_a2 : ¬ Γ.Adj a (v ⟨la + 2, by omega⟩) := by
            rw [hℓ_nbr_v a ⟨la + 2, by omega⟩ ha]; simp only [Fin.val_mk, hla_eq, abs_le]; omega
          have he_b1 : Γ.Adj b (v ⟨la + 1, by omega⟩) := (hℓ_nbr_v b ⟨la + 1, by omega⟩ hb).mpr (by simp only [Fin.val_mk, hla_eq, hdiff]; rw [abs_le]; constructor <;> omega)
          have he_b2 : Γ.Adj b (v ⟨la + 2, by omega⟩) := (hℓ_nbr_v b ⟨la + 2, by omega⟩ hb).mpr (by simp only [Fin.val_mk, hla_eq, hdiff]; rw [abs_le]; constructor <;> omega)
          have hn_b0 : ¬ Γ.Adj b (v ⟨la, by omega⟩) := by
            rw [hℓ_nbr_v b ⟨la, by omega⟩ hb]; simp only [Fin.val_mk, hla_eq, hdiff, abs_le]; omega
          have hab_ne : a ≠ b := fun h => Γ.loopless.irrefl _ (h ▸ hadj)
          exact hnoP4 (hasFusionMinor_k1JoinP4_of_fn (v ⟨la + 1, by omega⟩) (v ⟨la, by omega⟩) a b (v ⟨la + 2, by omega⟩)
            (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
            (fun h => ha ⟨_, by first | exact h | exact h.symm⟩) (fun h => hb ⟨_, by first | exact h | exact h.symm⟩)
            (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
            (fun h => ha ⟨_, by first | exact h | exact h.symm⟩) (fun h => hb ⟨_, by first | exact h | exact h.symm⟩)
            (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
            hab_ne (fun h => ha ⟨_, by first | exact h | exact h.symm⟩) (fun h => hb ⟨_, by first | exact h | exact h.symm⟩)
            ((hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Nat.cast_add, Nat.cast_one]; norm_num)) he_a1.symm he_b1.symm
            ((hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Nat.cast_add, Nat.cast_one]; norm_num))
            he_a0.symm hadj he_b2
            (fun h => hn_b0 h.symm)
            (fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk, Nat.cast_add, Nat.cast_one] at h; rw [abs_of_neg (by omega)] at h; omega)
            hn_a2)
        constructor
        · intro hadj
          refine ⟨fun h => Γ.loopless.irrefl _ (h ▸ hadj), ?_⟩
          by_contra hgt
          rw [abs_le] at hgt
          have h3 : (ℓ y).val ≥ (ℓ x).val + 3 ∨ (ℓ x).val ≥ (ℓ y).val + 3 ∨
              (ℓ y).val = (ℓ x).val + 2 ∨ (ℓ x).val = (ℓ y).val + 2 := by omega
          rcases h3 with h | h | h | h
          · -- `ℓ y ≥ ℓ x + 3`
            by_cases h3eq : (ℓ y).val = (ℓ x).val + 3
            · -- `C_4`: `(x, y, v (ℓ x + 2), v (ℓ x + 1))`
              let la := (ℓ x).val
              have hla_eq : la = (ℓ x).val := rfl
              have hla3 : la + 3 ≤ m := by have := (ℓ y).isLt; omega
              have hxy : x ≠ y := fun h => Γ.loopless.irrefl _ (h ▸ hadj)
              have hx1 : Γ.Adj x (v ⟨la + 1, by omega⟩) := (hℓ_nbr_v x ⟨la + 1, by omega⟩ hx).mpr (by simp only [Fin.val_mk, hla_eq]; rw [abs_le]; constructor <;> omega)
              have hx2 : ¬ Γ.Adj x (v ⟨la + 2, by omega⟩) := by rw [hℓ_nbr_v x ⟨la + 2, by omega⟩ hx]; simp only [Fin.val_mk, hla_eq, abs_le]; omega
              have hy1 : ¬ Γ.Adj y (v ⟨la + 1, by omega⟩) := by rw [hℓ_nbr_v y ⟨la + 1, by omega⟩ hy]; simp only [Fin.val_mk, h3eq, hla_eq, abs_le]; omega
              have hy2 : Γ.Adj y (v ⟨la + 2, by omega⟩) := (hℓ_nbr_v y ⟨la + 2, by omega⟩ hy).mpr (by simp only [Fin.val_mk, h3eq, hla_eq]; rw [abs_le]; constructor <;> omega)
              have hv12 : Γ.Adj (v ⟨la + 1, by omega⟩) (v ⟨la + 2, by omega⟩) := (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; norm_num)
              exact hchord 4 (by omega) (c4_of_four_pts x y (v ⟨la + 2, by omega⟩) (v ⟨la + 1, by omega⟩)
                hxy (fun h => hx ⟨_, h.symm⟩) (fun h => hx ⟨_, h.symm⟩)
                (fun h => hy ⟨_, h.symm⟩) (fun h => hy ⟨_, h.symm⟩)
                (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                hadj hy2 hv12.symm hx1.symm hx2 hy1)
            · -- `ℓ y ≥ ℓ x + 4`: distance contradiction
              have hx_adj : Γ.Adj (v (ℓ x)) x := ((hℓ_nbr_v x (ℓ x) hx).mpr (by simp)).symm
              have hy_adj : Γ.Adj y (v (ℓ y)) := (hℓ_nbr_v y (ℓ y) hy).mpr (by simp)
              have hd3 : Γ.dist (v (ℓ x)) (v (ℓ y)) ≤ 3 := by
                have hle := SimpleGraph.dist_le
                  (SimpleGraph.Walk.cons hx_adj (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hy_adj SimpleGraph.Walk.nil)))
                simpa only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] using hle
              rw [hv_dist] at hd3
              have hd3' := Int.ofNat_le.mpr hd3
              have hnonpos : ((ℓ x).val : ℤ) - ((ℓ y).val : ℤ) ≤ 0 := by omega
              rw [Int.ofNat_natAbs_of_nonneg (abs_nonneg _), abs_of_nonpos hnonpos] at hd3'
              omega
          · by_cases h3eq : (ℓ x).val = (ℓ y).val + 3
            · let la := (ℓ y).val
              have hla_eq : la = (ℓ y).val := rfl
              have hla3 : la + 3 ≤ m := by have := (ℓ x).isLt; omega
              have hxy : y ≠ x := fun h => Γ.loopless.irrefl _ (h ▸ hadj)
              have hy1 : Γ.Adj y (v ⟨la + 1, by omega⟩) := (hℓ_nbr_v y ⟨la + 1, by omega⟩ hy).mpr (by simp only [Fin.val_mk, hla_eq]; rw [abs_le]; constructor <;> omega)
              have hy2 : ¬ Γ.Adj y (v ⟨la + 2, by omega⟩) := by rw [hℓ_nbr_v y ⟨la + 2, by omega⟩ hy]; simp only [Fin.val_mk, hla_eq, abs_le]; omega
              have hx1 : ¬ Γ.Adj x (v ⟨la + 1, by omega⟩) := by rw [hℓ_nbr_v x ⟨la + 1, by omega⟩ hx]; simp only [Fin.val_mk, h3eq, hla_eq, abs_le]; omega
              have hx2 : Γ.Adj x (v ⟨la + 2, by omega⟩) := (hℓ_nbr_v x ⟨la + 2, by omega⟩ hx).mpr (by simp only [Fin.val_mk, h3eq, hla_eq]; rw [abs_le]; constructor <;> omega)
              have hv12 : Γ.Adj (v ⟨la + 1, by omega⟩) (v ⟨la + 2, by omega⟩) :=
                (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Nat.cast_add, Nat.cast_one]; rw [abs_of_neg (by omega)]; omega)
              exact hchord 4 (by omega) (c4_of_four_pts y x (v ⟨la + 2, by omega⟩) (v ⟨la + 1, by omega⟩)
                hxy (fun h => hy ⟨_, h.symm⟩) (fun h => hy ⟨_, h.symm⟩)
                (fun h => hx ⟨_, h.symm⟩) (fun h => hx ⟨_, h.symm⟩)
                (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                hadj.symm hx2 hv12.symm hy1.symm hy2 hx1)
            · have hy_adj : Γ.Adj (v (ℓ y)) y := ((hℓ_nbr_v y (ℓ y) hy).mpr (by simp)).symm
              have hx_adj : Γ.Adj x (v (ℓ x)) := (hℓ_nbr_v x (ℓ x) hx).mpr (by simp)
              have hd3 : Γ.dist (v (ℓ y)) (v (ℓ x)) ≤ 3 := by
                have hle := SimpleGraph.dist_le
                  (SimpleGraph.Walk.cons hy_adj (SimpleGraph.Walk.cons hadj.symm (SimpleGraph.Walk.cons hx_adj SimpleGraph.Walk.nil)))
                simpa only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] using hle
              rw [hv_dist] at hd3
              have hd3' := Int.ofNat_le.mpr hd3
              have hnonpos : ((ℓ y).val : ℤ) - ((ℓ x).val : ℤ) ≤ 0 := by omega
              rw [Int.ofNat_natAbs_of_nonneg (abs_nonneg _), abs_of_nonpos hnonpos] at hd3'
              omega
          · exact h_no_diff2 x y hx hy h hadj
          · exact h_no_diff2 y x hy hx h hadj.symm
        · rintro ⟨hne, hle⟩
          by_contra hnon
          have h_single_conn : ∀ z : V, (Γ.induce ({z} : Set V)).Connected := fun z => by
            refine { nonempty := ⟨⟨z, rfl⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
            rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq; exact SimpleGraph.Reachable.refl _
          by_cases heq : (ℓ x).val = (ℓ y).val
          · let c := (ℓ x).val
            have hc_eq : c = (ℓ x).val := rfl
            have hc_le : c ≤ m := Nat.lt_succ_iff.mp (ℓ x).isLt
            by_cases hc0 : c = 0
            · -- `C = {v 1}`, `L₁ = {x}`, `L₂ = {y}`, `L₃ = {v 2}`
              exact hno (hasFusionMinor_tripod_of_finsets {v ⟨1, by omega⟩} {x} {y} {v ⟨2, by omega⟩}
                (by simp) (by simp) (by simp) (by simp)
                (Finset.disjoint_singleton.mpr (fun h : v ⟨1, by omega⟩ = x => hx ⟨_, h⟩))
                (Finset.disjoint_singleton.mpr (fun h : v ⟨1, by omega⟩ = y => hy ⟨_, h⟩))
                (Finset.disjoint_singleton.mpr (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega))
                (Finset.disjoint_singleton.mpr hne)
                (Finset.disjoint_singleton.mpr (fun h : x = v ⟨2, by omega⟩ => hx ⟨_, h.symm⟩))
                (Finset.disjoint_singleton.mpr (fun h : y = v ⟨2, by omega⟩ => hy ⟨_, h.symm⟩))
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                (by rw [Finset.coe_singleton]; exact h_single_conn _)
                ⟨v ⟨1, by omega⟩, by simp, x, by simp, ((hℓ_nbr_v x ⟨1, by omega⟩ hx).mpr (by simp only [Fin.val_mk, ← hc_eq, hc0]; norm_num)).symm⟩
                ⟨v ⟨1, by omega⟩, by simp, y, by simp, ((hℓ_nbr_v y ⟨1, by omega⟩ hy).mpr (by simp only [Fin.val_mk, ← heq, ← hc_eq, hc0]; norm_num)).symm⟩
                ⟨v ⟨1, by omega⟩, by simp, v ⟨2, by omega⟩, by simp, by rw [hv_adj_iff]; simp only [Fin.val_mk]; norm_num⟩
                ⟨x, by simp, y, by simp, hnon⟩
                ⟨x, by simp, v ⟨2, by omega⟩, by simp, by rw [hℓ_nbr_v x ⟨2, by omega⟩ hx]; simp only [Fin.val_mk, ← hc_eq, hc0]; norm_num⟩
                ⟨y, by simp, v ⟨2, by omega⟩, by simp, by rw [hℓ_nbr_v y ⟨2, by omega⟩ hy]; simp only [Fin.val_mk, ← heq, ← hc_eq, hc0]; norm_num⟩)
            · by_cases hcm : c = m
              · -- `C = {v (m - 1)}`, `L₁ = {x}`, `L₂ = {y}`, `L₃ = {v (m - 2)}`
                exact hno (hasFusionMinor_tripod_of_finsets {v ⟨m - 1, by omega⟩} {x} {y} {v ⟨m - 2, by omega⟩}
                  (by simp) (by simp) (by simp) (by simp)
                  (Finset.disjoint_singleton.mpr (fun h : v ⟨m - 1, by omega⟩ = x => hx ⟨_, h⟩))
                  (Finset.disjoint_singleton.mpr (fun h : v ⟨m - 1, by omega⟩ = y => hy ⟨_, h⟩))
                  (Finset.disjoint_singleton.mpr (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega))
                  (Finset.disjoint_singleton.mpr hne)
                  (Finset.disjoint_singleton.mpr (fun h : x = v ⟨m - 2, by omega⟩ => hx ⟨_, h.symm⟩))
                  (Finset.disjoint_singleton.mpr (fun h : y = v ⟨m - 2, by omega⟩ => hy ⟨_, h.symm⟩))
                  (by rw [Finset.coe_singleton]; exact h_single_conn _)
                  (by rw [Finset.coe_singleton]; exact h_single_conn _)
                  (by rw [Finset.coe_singleton]; exact h_single_conn _)
                  (by rw [Finset.coe_singleton]; exact h_single_conn _)
                  ⟨v ⟨m - 1, by omega⟩, by simp, x, by simp, ((hℓ_nbr_v x ⟨m - 1, by omega⟩ hx).mpr (by simp only [Fin.val_mk, ← hc_eq, hcm, abs_le]; constructor <;> omega)).symm⟩
                  ⟨v ⟨m - 1, by omega⟩, by simp, y, by simp, ((hℓ_nbr_v y ⟨m - 1, by omega⟩ hy).mpr (by simp only [Fin.val_mk, ← heq, ← hc_eq, hcm, abs_le]; constructor <;> omega)).symm⟩
                  ⟨v ⟨m - 1, by omega⟩, by simp, v ⟨m - 2, by omega⟩, by simp, by rw [hv_adj_iff]; simp only [Fin.val_mk]; rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega), abs_of_pos (by omega)]; omega⟩
                  ⟨x, by simp, y, by simp, hnon⟩
                  ⟨x, by simp, v ⟨m - 2, by omega⟩, by simp, by rw [hℓ_nbr_v x ⟨m - 2, by omega⟩ hx]; simp only [Fin.val_mk, ← hc_eq, hcm, abs_le]; rw [Int.ofNat_sub (by omega)]; omega⟩
                  ⟨y, by simp, v ⟨m - 2, by omega⟩, by simp, by rw [hℓ_nbr_v y ⟨m - 2, by omega⟩ hy]; simp only [Fin.val_mk, ← heq, ← hc_eq, hcm, abs_le]; rw [Int.ofNat_sub (by omega)]; omega⟩)
              · -- `1 ≤ c ≤ m - 1`: `C_4` `(v (c-1), x, v (c+1), y)`
                have hx1 : Γ.Adj (v ⟨c - 1, by omega⟩) x := ((hℓ_nbr_v x ⟨c - 1, by omega⟩ hx).mpr (by simp only [Fin.val_mk, ← hc_eq, abs_le]; constructor <;> omega)).symm
                have hx2 : Γ.Adj x (v ⟨c + 1, by omega⟩) := (hℓ_nbr_v x ⟨c + 1, by omega⟩ hx).mpr (by simp only [Fin.val_mk, ← hc_eq, abs_le]; constructor <;> omega)
                have hy2 : Γ.Adj (v ⟨c + 1, by omega⟩) y := ((hℓ_nbr_v y ⟨c + 1, by omega⟩ hy).mpr (by simp only [Fin.val_mk, ← heq, ← hc_eq, abs_le]; constructor <;> omega)).symm
                have hy1 : Γ.Adj y (v ⟨c - 1, by omega⟩) := (hℓ_nbr_v y ⟨c - 1, by omega⟩ hy).mpr (by simp only [Fin.val_mk, ← heq, ← hc_eq, abs_le]; constructor <;> omega)
                have hv12 : ¬ Γ.Adj (v ⟨c - 1, by omega⟩) (v ⟨c + 1, by omega⟩) := by
                  intro h; rw [hv_adj_iff, Fin.val_mk, Fin.val_mk, Int.ofNat_sub (by omega), Nat.cast_add, Nat.cast_one, abs_of_neg (by omega)] at h; omega
                exact hchord 4 (by omega) (c4_of_four_pts (v ⟨c - 1, by omega⟩) x (v ⟨c + 1, by omega⟩) y
                  (fun h => hx ⟨_, by first | exact h | exact h.symm⟩)
                  (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                  (fun h => hy ⟨_, by first | exact h | exact h.symm⟩)
                  (fun h => hx ⟨_, by first | exact h | exact h.symm⟩) hne
                  (fun h => hy ⟨_, by first | exact h | exact h.symm⟩)
                  hx1 hx2 hy2 hy1 hv12 hnon)
          · -- `|ℓ x - ℓ y| = 1`, `x ≁ y`: induced `k1JoinP4`
            have h_diff1_non : ∀ a b : V, a ∉ Set.range v → b ∉ Set.range v →
                (ℓ b).val = (ℓ a).val + 1 → ¬ Γ.Adj a b → False := by
              intro a b ha hb h1 hnon'
              let la := (ℓ a).val
              have hla_eq : la = (ℓ a).val := rfl
              have hlb_le : la + 1 ≤ m := by have := (ℓ b).isLt; omega
              by_cases ha0 : la = 0
              · -- `v 1` universal to `a - v 0 - b - v 2`
                have hab_ne : a ≠ b := fun h => by have := congrArg (fun z => (ℓ z).val) h; omega
                exact hnoP4 (hasFusionMinor_k1JoinP4_of_fn (v ⟨1, by omega⟩) a (v ⟨0, by omega⟩) b (v ⟨2, by omega⟩)
                  (fun h => ha ⟨⟨1, by omega⟩, h⟩)
                  (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                  (fun h => hb ⟨⟨1, by omega⟩, h⟩)
                  (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                  (fun h => ha ⟨⟨0, by omega⟩, h.symm⟩) hab_ne
                  (fun h => ha ⟨⟨2, by omega⟩, h.symm⟩) (fun h => hb ⟨⟨0, by omega⟩, h⟩)
                  (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                  (fun h => hb ⟨⟨2, by omega⟩, h.symm⟩)
                  ((hℓ_nbr_v a ⟨1, by omega⟩ ha).mpr (by simp only [Fin.val_mk, ← hla_eq, ha0]; norm_num)).symm
                  ((hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Nat.cast_one, Nat.cast_zero]; norm_num))
                  ((hℓ_nbr_v b ⟨1, by omega⟩ hb).mpr (by simp only [Fin.val_mk, h1, ← hla_eq, ha0]; norm_num)).symm
                  ((hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Nat.cast_one]; norm_num))
                  ((hℓ_nbr_v a ⟨0, by omega⟩ ha).mpr (by simp only [Fin.val_mk, ← hla_eq, ha0]; norm_num))
                  ((hℓ_nbr_v b ⟨0, by omega⟩ hb).mpr (by simp only [Fin.val_mk, h1, ← hla_eq, ha0]; norm_num)).symm
                  ((hℓ_nbr_v b ⟨2, by omega⟩ hb).mpr (by simp only [Fin.val_mk, h1, ← hla_eq, ha0]; norm_num))
                  hnon' (by rw [hℓ_nbr_v a ⟨2, by omega⟩ ha]; simp only [Fin.val_mk, ← hla_eq, ha0]; norm_num)
                  (fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk, Nat.cast_zero] at h; norm_num at h))
              · by_cases hbm : la + 1 = m
                · -- `v (m - 1)` universal to `b - v m - a - v (m - 2)`
                  have hba_ne : b ≠ a := fun h => by have := congrArg (fun z => (ℓ z).val) h; omega
                  exact hnoP4 (hasFusionMinor_k1JoinP4_of_fn (v ⟨m - 1, by omega⟩) b (v ⟨m, by omega⟩) a (v ⟨m - 2, by omega⟩)
                    (fun h => hb ⟨⟨m - 1, by omega⟩, h⟩)
                    (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                    (fun h => ha ⟨⟨m - 1, by omega⟩, h⟩)
                    (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                    (fun h => hb ⟨⟨m, by omega⟩, h.symm⟩) hba_ne
                    (fun h => hb ⟨⟨m - 2, by omega⟩, h.symm⟩) (fun h => ha ⟨⟨m, by omega⟩, h⟩)
                    (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                    (fun h => ha ⟨⟨m - 2, by omega⟩, h.symm⟩)
                    ((hℓ_nbr_v b ⟨m - 1, by omega⟩ hb).mpr (by simp only [Fin.val_mk, h1, ← hla_eq, hbm, abs_le]; constructor <;> omega)).symm
                    ((hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Int.ofNat_sub (by omega : 1 ≤ m)]; rw [abs_of_neg (by omega)]; omega))
                    ((hℓ_nbr_v a ⟨m - 1, by omega⟩ ha).mpr (by simp only [Fin.val_mk, ← hla_eq, abs_le]; constructor <;> omega)).symm
                    ((hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Int.ofNat_sub (by omega : 1 ≤ m), Int.ofNat_sub (by omega : 2 ≤ m)]; rw [abs_of_pos (by omega)]; omega))
                    ((hℓ_nbr_v b ⟨m, by omega⟩ hb).mpr (by simp only [Fin.val_mk, h1, ← hla_eq, hbm, abs_le]; constructor <;> omega))
                    ((hℓ_nbr_v a ⟨m, by omega⟩ ha).mpr (by simp only [Fin.val_mk, ← hla_eq, hbm, abs_le]; constructor <;> omega)).symm
                    ((hℓ_nbr_v a ⟨m - 2, by omega⟩ ha).mpr (by simp only [Fin.val_mk, ← hla_eq, abs_le]; rw [Int.ofNat_sub (by omega)]; constructor <;> omega))
                    (fun h => hnon' h.symm)
                    (by rw [hℓ_nbr_v b ⟨m - 2, by omega⟩ hb]; simp only [Fin.val_mk, h1, ← hla_eq, hbm, abs_le]; rw [Int.ofNat_sub (by omega)]; omega)
                    (fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk, Int.ofNat_sub (by omega : 2 ≤ m)] at h; rw [abs_of_pos (by omega)] at h; omega))
                · -- `1 ≤ la` and `la + 1 ≤ m - 1`: `v la` universal to `v (la-1) - a - v (la+1) - b`
                  have hab_ne : a ≠ b := fun h => by have := congrArg (fun z => (ℓ z).val) h; omega
                  exact hnoP4 (hasFusionMinor_k1JoinP4_of_fn (v ⟨la, by omega⟩) (v ⟨la - 1, by omega⟩) a (v ⟨la + 1, by omega⟩) b
                    (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                    (fun h => ha ⟨⟨la, by omega⟩, h⟩)
                    (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                    (fun h => hb ⟨⟨la, by omega⟩, h⟩)
                    (fun h => ha ⟨⟨la - 1, by omega⟩, h⟩)
                    (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
                    (fun h => hb ⟨⟨la - 1, by omega⟩, h⟩)
                    (fun h => ha ⟨⟨la + 1, by omega⟩, h.symm⟩) hab_ne
                    (fun h => hb ⟨⟨la + 1, by omega⟩, h⟩)
                    ((hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Int.ofNat_sub (by omega : 1 ≤ la)]; rw [abs_of_pos (by omega)]; omega))
                    ((hℓ_nbr_v a ⟨la, by omega⟩ ha).mpr (by simp only [Fin.val_mk, ← hla_eq]; norm_num)).symm
                    ((hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Nat.cast_add, Nat.cast_one]; rw [abs_of_neg (by omega)]; omega))
                    ((hℓ_nbr_v b ⟨la, by omega⟩ hb).mpr (by simp only [Fin.val_mk, h1, ← hla_eq]; rw [abs_le]; constructor <;> omega)).symm
                    ((hℓ_nbr_v a ⟨la - 1, by omega⟩ ha).mpr (by simp only [Fin.val_mk, ← hla_eq, abs_le]; rw [Int.ofNat_sub (by omega)]; constructor <;> omega)).symm
                    ((hℓ_nbr_v a ⟨la + 1, by omega⟩ ha).mpr (by simp only [Fin.val_mk, ← hla_eq, abs_le]; constructor <;> omega))
                    ((hℓ_nbr_v b ⟨la + 1, by omega⟩ hb).mpr (by simp only [Fin.val_mk, h1, ← hla_eq]; norm_num)).symm
                    (fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk, Int.ofNat_sub (by omega : 1 ≤ la), Nat.cast_add, Nat.cast_one] at h; rw [abs_of_neg (by omega)] at h; omega)
                    (fun h => by rw [SimpleGraph.adj_comm, hℓ_nbr_v b ⟨la - 1, by omega⟩ hb] at h; simp only [Fin.val_mk, h1, ← hla_eq, abs_le] at h; rw [Int.ofNat_sub (by omega)] at h; omega)
                    hnon')
            rw [abs_le] at hle
            rcases (by omega : (ℓ y).val = (ℓ x).val + 1 ∨ (ℓ x).val = (ℓ y).val + 1) with h | h
            · exact h_diff1_non x y hx hy h hnon
            · exact h_diff1_non y x hy hx h (fun ha => hnon ha.symm)
    -- 6. Level multiplicity conditions of `IsTrivialMultipath`
    refine ⟨m, ℓ, hℓ_surj, hℓ_adj, ?_⟩
    dsimp only
    let k : Fin (m + 1) → ℕ := fun i => (Finset.univ.filter (fun x => ℓ x = i)).card
    have hk_ge2_witness : ∀ i : Fin (m + 1), ¬ k i = 1 → ∃ x : V, x ≠ v i ∧ ℓ x = i := by
      intro i hne1
      have hmem : v i ∈ Finset.univ.filter (fun x => ℓ x = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_v i⟩
      have hpos : 1 ≤ k i := Finset.card_pos.mpr ⟨v i, hmem⟩
      have hge2 : 1 < k i := lt_of_le_of_ne hpos (Ne.symm hne1)
      obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne hge2 (v i)
      exact ⟨x, hne, (Finset.mem_filter.mp hx).2⟩
    by_cases hm2_eq : m = 2
    · refine Or.inr (Or.inl ⟨hm2_eq, ?_⟩)
      by_contra hnone
      push Not at hnone
      have hf0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [hm2_eq])
      have hf1 : (⟨1, by omega⟩ : Fin (m + 1)) = 1 := Fin.ext (by simp [hm2_eq])
      have hf2 : (⟨2, by omega⟩ : Fin (m + 1)) = 2 := Fin.ext (by simp [hm2_eq])
      obtain ⟨x, hx_ne, hx_l⟩ := hk_ge2_witness ⟨0, by omega⟩ (hf0 ▸ hnone.1)
      obtain ⟨y, hy_ne, hy_l⟩ := hk_ge2_witness ⟨1, by omega⟩ (hf1 ▸ hnone.2.1)
      obtain ⟨z, hz_ne, hz_l⟩ := hk_ge2_witness ⟨2, by omega⟩ (hf2 ▸ hnone.2.2)
      -- Build `HasFusionMinor k222 Γ` using `{v 0, x, v 1, y, v 2, z}`
      let g : Fin 3 × Fin 2 → V := fun p => match p with
        | (0, 0) => v ⟨0, by omega⟩ | (0, 1) => x
        | (1, 0) => v ⟨1, by omega⟩ | (1, 1) => y
        | (2, 0) => v ⟨2, by omega⟩ | (2, 1) => z
      have hg_inj : Function.Injective g := by
        intro p q hpq
        have hℓ_eq := congrArg ℓ hpq
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
          simp only [g, hℓ_v, hx_l, hy_l, hz_l, Fin.isValue] at hℓ_eq hpq <;>
          first | rfl | exact absurd hpq hx_ne.symm | exact absurd hpq hx_ne |
            exact absurd hpq hy_ne.symm | exact absurd hpq hy_ne |
            exact absurd hpq hz_ne.symm | exact absurd hpq hz_ne |
            (have := congrArg Fin.val hℓ_eq; dsimp at this; omega)
      have h_fst : ∀ r : Fin 3 × Fin 2, (ℓ (g r)).val = r.1.val := fun ⟨r1, r2⟩ => by
        fin_cases r1 <;> fin_cases r2 <;> simp [g, hℓ_v, hx_l, hy_l, hz_l]
      refine hno222 ⟨fun p => {g p}, fun p => ⟨g p, rfl⟩,
        fun p q hne => by simp only [Set.disjoint_singleton]; exact fun h => hne (hg_inj h),
        fun p => by refine { nonempty := ⟨⟨g p, rfl⟩⟩, preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_ }; rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _,
        fun p q hpq => ⟨g p, rfl, g q, rfl, ?_⟩,
        fun p q hne hnon => ⟨g p, rfl, g q, rfl, ?_⟩⟩
      · rw [hℓ_adj, h_fst p, h_fst q]
        exact ⟨fun h => hpq.1 (hg_inj h), hpq.2⟩
      · rw [hℓ_adj, h_fst p, h_fst q]
        rintro ⟨_, hle⟩
        exact hnon ⟨hne, hle⟩
    · by_cases hm3_eq : m = 3
      · refine Or.inr (Or.inr (Or.inl ⟨hm3_eq, ?_⟩))
        by_contra hnone
        push Not at hnone
        have hf1 : (⟨1, by omega⟩ : Fin (m + 1)) = 1 := Fin.ext (by simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
        have hf2 : (⟨2, by omega⟩ : Fin (m + 1)) = 2 := Fin.ext (by simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 2 < m + 1)])
        obtain ⟨x, hx_ne, hx_l⟩ := hk_ge2_witness ⟨1, by omega⟩ (hf1 ▸ hnone.1)
        obtain ⟨y, hy_ne, hy_l⟩ := hk_ge2_witness ⟨2, by omega⟩ (hf2 ▸ hnone.2)
        -- Build `HasFusionMinor k1JoinP4 Γ` with `U = {v 1, v 2}`, `v 0 - x - y - v 3`
        let S : Unit ⊕ Fin 4 → Set V := fun s => match s with
          | .inl () => {v ⟨1, by omega⟩, v ⟨2, by omega⟩}
          | .inr 0 => {v ⟨0, by omega⟩}
          | .inr 1 => {x}
          | .inr 2 => {y}
          | .inr 3 => {v ⟨3, by omega⟩}
        have hv01 : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
        have hv02 : v ⟨0, by omega⟩ ≠ v ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
        have hv31 : v ⟨3, by omega⟩ ≠ v ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
        have hv32 : v ⟨3, by omega⟩ ≠ v ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
        have hx1 : x ≠ v ⟨1, by omega⟩ := hx_ne
        have hx2 : x ≠ v ⟨2, by omega⟩ := fun h => by have := congrArg ℓ h; rw [hx_l, hℓ_v] at this; have := congrArg Fin.val this; dsimp at this; omega
        have hy1 : y ≠ v ⟨1, by omega⟩ := fun h => by have := congrArg ℓ h; rw [hy_l, hℓ_v] at this; have := congrArg Fin.val this; dsimp at this; omega
        have hy2 : y ≠ v ⟨2, by omega⟩ := hy_ne
        have hxy : x ≠ y := fun h => by have := congrArg ℓ h; rw [hx_l, hy_l] at this; have := congrArg Fin.val this; dsimp at this; omega
        have hx0 : x ≠ v ⟨0, by omega⟩ := fun h => by have := congrArg ℓ h; rw [hx_l, hℓ_v] at this; have := congrArg Fin.val this; dsimp at this; omega
        have hy3 : y ≠ v ⟨3, by omega⟩ := fun h => by have := congrArg ℓ h; rw [hy_l, hℓ_v] at this; have := congrArg Fin.val this; dsimp at this; omega
        have h_single_conn : ∀ z : V, (Γ.induce ({z} : Set V)).Connected := fun z => by
          refine { nonempty := ⟨⟨z, rfl⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
          rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq; exact SimpleGraph.Reachable.refl _
        refine hnoP4 ⟨S, ?_, ?_, ?_, ?_, ?_⟩
        · intro s; rcases s with ⟨⟩ | s
          · exact ⟨v ⟨1, by omega⟩, by simp [S]⟩
          · fin_cases s <;> simp [S]
        · intro s t hst
          rcases s with ⟨⟩ | s <;> rcases t with ⟨⟩ | t
          · exact (hst rfl).elim
          · fin_cases t <;> simp only [S, Set.disjoint_singleton_right, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
              (intro h; rcases h with h | h <;>
                (try exact hv01 h) <;> (try exact hv02 h) <;> (try exact hx1 h) <;> (try exact hx2 h) <;>
                (try exact hy1 h) <;> (try exact hy2 h) <;> (try exact hv31 h) <;> (try exact hv32 h))
          · fin_cases s <;> simp only [S, Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
              (intro h; rcases h with h | h <;>
                (try exact hv01 h) <;> (try exact hv02 h) <;> (try exact hx1 h) <;> (try exact hx2 h) <;>
                (try exact hy1 h) <;> (try exact hy2 h) <;> (try exact hv31 h) <;> (try exact hv32 h))
          · fin_cases s <;> fin_cases t <;> try exact (hst rfl).elim
            all_goals simp only [S, Set.disjoint_singleton]
            all_goals first | exact hxy | exact hxy.symm |
              (intro h; have := congrArg ℓ h; rw [hℓ_v, hx_l] at this; have := congrArg Fin.val this; dsimp at this; omega) |
              (intro h; have := congrArg ℓ h; rw [hx_l, hℓ_v] at this; have := congrArg Fin.val this; dsimp at this; omega) |
              (intro h; have := congrArg ℓ h; rw [hℓ_v, hy_l] at this; have := congrArg Fin.val this; dsimp at this; omega) |
              (intro h; have := congrArg ℓ h; rw [hy_l, hℓ_v] at this; have := congrArg Fin.val this; dsimp at this; omega) |
              (intro h; have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        · intro s; rcases s with ⟨⟩ | s
          · refine { nonempty := ⟨⟨v ⟨1, by omega⟩, by simp [S]⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
            simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
            have hadj : Γ.Adj (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) := (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk]; norm_num)
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable (by exact hadj)
            · exact SimpleGraph.Adj.reachable (by exact hadj.symm)
            · exact SimpleGraph.Reachable.refl _
          · fin_cases s <;> exact h_single_conn _
        · intro s t hst
          rcases s with ⟨⟩ | s <;> rcases t with ⟨⟩ | t
          · simp [k1JoinP4] at hst
          · fin_cases t
            · exact ⟨v ⟨1, by omega⟩, by simp [S], v ⟨0, by omega⟩, by simp [S], (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk]; norm_num)⟩
            · exact ⟨v ⟨1, by omega⟩, by simp [S], x, by simp [S], (hℓ_adj _ _).mpr ⟨hx1.symm, by rw [hℓ_v, hx_l]; simp⟩⟩
            · exact ⟨v ⟨2, by omega⟩, by simp [S], y, by simp [S], (hℓ_adj _ _).mpr ⟨hy2.symm, by rw [hℓ_v, hy_l]; simp⟩⟩
            · exact ⟨v ⟨2, by omega⟩, by simp [S], v ⟨3, by omega⟩, by simp [S], (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk]; norm_num)⟩
          · fin_cases s
            · exact ⟨v ⟨0, by omega⟩, by simp [S], v ⟨1, by omega⟩, by simp [S], (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk]; norm_num)⟩
            · exact ⟨x, by simp [S], v ⟨1, by omega⟩, by simp [S], (hℓ_adj _ _).mpr ⟨hx1, by rw [hℓ_v, hx_l]; simp⟩⟩
            · exact ⟨y, by simp [S], v ⟨2, by omega⟩, by simp [S], (hℓ_adj _ _).mpr ⟨hy2, by rw [hℓ_v, hy_l]; simp⟩⟩
            · exact ⟨v ⟨3, by omega⟩, by simp [S], v ⟨2, by omega⟩, by simp [S], (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk]; norm_num)⟩
          · fin_cases s <;> fin_cases t
            · exfalso; simp [k1JoinP4] at hst
            · exact ⟨v ⟨0, by omega⟩, rfl, x, rfl, (hℓ_adj _ _).mpr ⟨hx0.symm, by rw [hℓ_v, hx_l]; dsimp; rw [abs_le]; constructor <;> omega⟩⟩
            · exfalso; simp [k1JoinP4] at hst
            · exfalso; simp [k1JoinP4] at hst
            · exact ⟨x, rfl, v ⟨0, by omega⟩, rfl, (hℓ_adj _ _).mpr ⟨hx0, by rw [hℓ_v, hx_l]; dsimp; rw [abs_le]; constructor <;> omega⟩⟩
            · exfalso; simp [k1JoinP4] at hst
            · exact ⟨x, rfl, y, rfl, (hℓ_adj _ _).mpr ⟨hxy, by rw [hx_l, hy_l]; dsimp; norm_num⟩⟩
            · exfalso; simp [k1JoinP4] at hst
            · exfalso; simp [k1JoinP4] at hst
            · exact ⟨y, rfl, x, rfl, (hℓ_adj _ _).mpr ⟨hxy.symm, by rw [hx_l, hy_l]; dsimp; norm_num⟩⟩
            · exfalso; simp [k1JoinP4] at hst
            · exact ⟨y, rfl, v ⟨3, by omega⟩, rfl, (hℓ_adj _ _).mpr ⟨hy3, by rw [hℓ_v, hy_l]; dsimp; rw [abs_le]; constructor <;> omega⟩⟩
            · exfalso; simp [k1JoinP4] at hst
            · exfalso; simp [k1JoinP4] at hst
            · exact ⟨v ⟨3, by omega⟩, rfl, y, rfl, (hℓ_adj _ _).mpr ⟨hy3.symm, by rw [hℓ_v, hy_l]; dsimp; rw [abs_le]; constructor <;> omega⟩⟩
            · exfalso; simp [k1JoinP4] at hst
        · intro s t hne hnon
          rcases s with ⟨⟩ | s <;> rcases t with ⟨⟩ | t
          · exact (hne rfl).elim
          · simp [k1JoinP4] at hnon
          · simp [k1JoinP4] at hnon
          · match s, t with
            | 0, 2 => exact ⟨v ⟨0, by omega⟩, rfl, y, rfl, by rw [hℓ_adj]; rintro ⟨_, hle⟩; rw [hℓ_v, hy_l] at hle; dsimp at hle; rw [abs_le] at hle; omega⟩
            | 0, 3 => exact ⟨v ⟨0, by omega⟩, rfl, v ⟨3, by omega⟩, rfl, by rw [hℓ_adj]; rintro ⟨_, hle⟩; rw [hℓ_v, hℓ_v] at hle; dsimp at hle; rw [abs_le] at hle; omega⟩
            | 1, 3 => exact ⟨x, rfl, v ⟨3, by omega⟩, rfl, by rw [hℓ_adj]; rintro ⟨_, hle⟩; rw [hx_l, hℓ_v] at hle; dsimp at hle; rw [abs_le] at hle; omega⟩
            | 2, 0 => exact ⟨y, rfl, v ⟨0, by omega⟩, rfl, by rw [hℓ_adj]; rintro ⟨_, hle⟩; rw [hy_l, hℓ_v] at hle; dsimp at hle; rw [abs_le] at hle; omega⟩
            | 3, 0 => exact ⟨v ⟨3, by omega⟩, rfl, v ⟨0, by omega⟩, rfl, by rw [hℓ_adj]; rintro ⟨_, hle⟩; rw [hℓ_v, hℓ_v] at hle; dsimp at hle; rw [abs_le] at hle; omega⟩
            | 3, 1 => exact ⟨v ⟨3, by omega⟩, rfl, x, rfl, by rw [hℓ_adj]; rintro ⟨_, hle⟩; rw [hℓ_v, hx_l] at hle; dsimp at hle; rw [abs_le] at hle; omega⟩
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hne rfl).elim
            | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => exfalso; apply hnon; simp only [k1JoinP4, Fin.isValue]; norm_num
      · -- `4 ≤ m`: `∀ i, 2 ≤ i.val → i.val ≤ m - 2 → k i = 1`
        have hm4 : 4 ≤ m := by omega
        refine Or.inr (Or.inr (Or.inr ⟨hm4, fun i hi2 him2 => ?_⟩))
        by_contra hne1
        obtain ⟨x, hx_ne, hx_l⟩ := hk_ge2_witness i hne1
        -- `C = {v j | 1 ≤ j ≤ m - 1}`, `L₁ = {v 0}`, `L₂ = {x}`, `L₃ = {v m}`
        let C_mid : Finset V := (Finset.Icc 1 (m - 1)).attach.image (fun j => v ⟨j.1, by have := (Finset.mem_Icc.mp j.2).2; omega⟩)
        have hv_mem_C : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1), v ⟨j, by omega⟩ ∈ C_mid := by
          intro j hj1 hjm
          exact Finset.mem_image.mpr ⟨⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩⟩, Finset.mem_attach _ _, rfl⟩
        have hC_conn : (Γ.induce (C_mid : Set V)).Connected := by
          refine { nonempty := ⟨⟨v ⟨1, by omega⟩, hv_mem_C 1 le_rfl (by omega)⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
          have h_from_1 : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1),
              (Γ.induce (C_mid : Set V)).Reachable ⟨v ⟨1, by omega⟩, hv_mem_C 1 le_rfl (by omega)⟩
                ⟨v ⟨j, by omega⟩, hv_mem_C j hj1 hjm⟩ := by
            intro j hj1 hjm
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
            induction d with
            | zero => exact SimpleGraph.Reachable.refl _
            | succ d ih =>
              have h1 := ih (by omega) (by omega)
              have hadj : Γ.Adj (v ⟨1 + d, by omega⟩) (v ⟨1 + d + 1, by omega⟩) :=
                (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Nat.cast_add, Nat.cast_one]; rw [abs_of_neg (by omega)]; omega)
              exact h1.trans (SimpleGraph.Adj.reachable (by exact hadj))
          simp only [Finset.mem_coe, C_mid, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp hq
          obtain ⟨jp, hjp, rfl⟩ := hp
          obtain ⟨jq, hjq, rfl⟩ := hq
          have hp_mem := Finset.mem_Icc.mp hjp
          have hq_mem := Finset.mem_Icc.mp hjq
          exact (h_from_1 jp hp_mem.1 hp_mem.2).symm.trans (h_from_1 jq hq_mem.1 hq_mem.2)
        have h_single_conn : ∀ z : V, (Γ.induce ({z} : Set V)).Connected := fun z => by
          refine { nonempty := ⟨⟨z, rfl⟩⟩, preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_ }
          rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq; exact SimpleGraph.Reachable.refl _
        have hC_disj_0 : Disjoint C_mid {v ⟨0, by omega⟩} := by
          rw [Finset.disjoint_singleton_right]
          simp only [C_mid, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          rintro ⟨j, hj, heq⟩
          have hj1 := (Finset.mem_Icc.mp hj).1
          have := congrArg Fin.val (hv_inj heq); dsimp at this; omega
        have hC_disj_m : Disjoint C_mid {v ⟨m, by omega⟩} := by
          rw [Finset.disjoint_singleton_right]
          simp only [C_mid, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          rintro ⟨j, hj, heq⟩
          have hjm := (Finset.mem_Icc.mp hj).2
          have := congrArg Fin.val (hv_inj heq); dsimp at this; omega
        have hC_disj_x : Disjoint C_mid {x} := by
          rw [Finset.disjoint_singleton_right]
          simp only [C_mid, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          rintro ⟨j, hj, heq⟩
          have := congrArg ℓ heq
          rw [hℓ_v, hx_l] at this
          have := congrArg Fin.val this
          dsimp at this
          exact hx_ne (by rw [← heq]; exact congrArg v (Fin.ext this))
        refine hno (hasFusionMinor_tripod_of_finsets C_mid {v ⟨0, by omega⟩} {x} {v ⟨m, by omega⟩}
          ⟨v ⟨1, by omega⟩, hv_mem_C 1 le_rfl (by omega)⟩ (by simp) (by simp) (by simp)
          hC_disj_0 hC_disj_x hC_disj_m
          (Finset.disjoint_singleton.mpr (fun h => by have := congrArg ℓ h; rw [hℓ_v, hx_l] at this; have := congrArg Fin.val this; dsimp at this; omega))
          (Finset.disjoint_singleton.mpr (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega))
          (Finset.disjoint_singleton.mpr (fun h => by have := congrArg ℓ h; rw [hx_l, hℓ_v] at this; have := congrArg Fin.val this; dsimp at this; omega))
          hC_conn
          (by rw [Finset.coe_singleton]; exact h_single_conn _)
          (by rw [Finset.coe_singleton]; exact h_single_conn _)
          (by rw [Finset.coe_singleton]; exact h_single_conn _)
          ⟨v ⟨1, by omega⟩, hv_mem_C 1 le_rfl (by omega), v ⟨0, by omega⟩, by simp, (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk]; norm_num)⟩
          ⟨v i, hv_mem_C i.val (by omega) (by omega), x, by simp, (hℓ_adj _ _).mpr ⟨hx_ne.symm, by rw [hℓ_v, hx_l]; simp⟩⟩
          ⟨v ⟨m - 1, by omega⟩, hv_mem_C (m - 1) (by omega) le_rfl, v ⟨m, by omega⟩, by simp,
            (hv_adj_iff _ _).mpr (by simp only [Fin.val_mk, Int.ofNat_sub (by omega : 1 ≤ m), Nat.cast_one]; ring_nf; norm_num)⟩
          ⟨v ⟨0, by omega⟩, by simp, x, by simp, by rw [hℓ_adj]; rintro ⟨_, hle⟩; rw [hℓ_v, hx_l, Fin.val_mk, abs_le] at hle; omega⟩
          ⟨v ⟨0, by omega⟩, by simp, v ⟨m, by omega⟩, by simp, fun h => by rw [hv_adj_iff] at h; simp only [Fin.val_mk] at h; rw [abs_of_neg (by omega)] at h; omega⟩
          ⟨x, by simp, v ⟨m, by omega⟩, by simp, by rw [hℓ_adj]; rintro ⟨_, hle⟩; rw [hℓ_v, hx_l, abs_le] at hle; dsimp only at hle; omega⟩)

end CaseChordal
