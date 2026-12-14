import HelperBase
import HelperGraph
import Mathlib.Tactic

/-!
# Graph Classification `(4) → (5)` (Part 1: Long Cycles)
-/

section Helpers

/-- Induced cycle of length `k` in `Γ`. -/
def HasInducedCycle {V : Type*} (Γ : SimpleGraph V) (k : ℕ) : Prop :=
  4 ≤ k ∧ ∃ f : Fin k ↪ V, ∀ i j : Fin k, Γ.Adj (f i) (f j) ↔ (cycleGraph k).Adj i j

lemma fin_add_sub_cancel {k : ℕ} (a b : Fin k) : (a + b) - a = b := by
  have : NeZero k := ⟨Fin.pos a |>.ne'⟩
  abel

lemma fin_sub_add_cancel {k : ℕ} (a b : Fin k) : a - (a + b) = -b := by
  have : NeZero k := ⟨Fin.pos a |>.ne'⟩
  abel

lemma fin_add_nat {k : ℕ} (i : Fin k) (x y : ℕ) (hx : x < k) (hy : y < k) (hxy : x + y < k) :
    (i + ⟨x, hx⟩) + ⟨y, hy⟩ = i + ⟨x + y, hxy⟩ := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (⟨x, hx⟩ : Fin k) + ⟨y, hy⟩ = ⟨x + y, hxy⟩ := by
    ext; simp [Fin.add_def, Nat.mod_eq_of_lt hxy]
  rw [← h1]; abel

lemma fin_sub_add_nat {k : ℕ} (i : Fin k) (x y : ℕ) (hx : x < k) (hy : y < k) (hxy : x + y < k) :
    (i - ⟨x, hx⟩) + ⟨x + y, hxy⟩ = i + ⟨y, hy⟩ := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (⟨x, hx⟩ : Fin k) + ⟨y, hy⟩ = ⟨x + y, hxy⟩ := by
    ext; simp [Fin.add_def, Nat.mod_eq_of_lt hxy]
  rw [← h1]; abel

lemma fin_sub_add_self {k : ℕ} (i : Fin k) (x : ℕ) (hx : x < k) :
    (i - ⟨x, hx⟩) + ⟨x, hx⟩ = i := by
  have : NeZero k := ⟨by omega⟩
  abel

lemma cycleGraph_adj_succ {k : ℕ} (hk : 4 ≤ k) (i : Fin k) :
    (cycleGraph k).Adj i (i + ⟨1, by omega⟩) := by
  refine ⟨?_, Or.inr ?_⟩
  · intro h
    have h1 : (i + ⟨1, by omega⟩) - i = i - i := congrArg (· - i) h.symm
    rw [fin_add_sub_cancel] at h1
    have : NeZero k := ⟨by omega⟩
    simp [sub_self] at h1
  · rw [fin_add_sub_cancel]

lemma cycleGraph_not_adj_add {k : ℕ} (hk : 4 ≤ k) (i : Fin k) (d : ℕ) (hd1 : 2 ≤ d) (hd2 : d ≤ k - 2) :
    ¬ (cycleGraph k).Adj i (i + ⟨d, by omega⟩) := by
  intro ⟨_, h⟩
  rw [fin_sub_add_cancel, fin_add_sub_cancel] at h
  rcases h with h | h
  · have : NeZero k := ⟨by omega⟩
    have hne0 : (⟨d, by omega⟩ : Fin k) ≠ 0 := by
      intro h0; have := congrArg Fin.val h0; simp at this; omega
    rw [Fin.val_neg, if_neg hne0] at h
    simp only [Fin.val_mk] at h
    omega
  · simp at h; omega

lemma conn_singleton {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) (a : V) :
    (Γ.induce (({a} : Finset V) : Set V)).Connected := by
  refine { nonempty := ⟨⟨a, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
  simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
  subst hx; subst hy
  exact SimpleGraph.Reachable.refl _

lemma conn_pair {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {a b : V} (hab : Γ.Adj a b) :
    (Γ.induce (({a, b} : Finset V) : Set V)).Connected := by
  refine { nonempty := ⟨⟨a, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by exact hab)
  · exact SimpleGraph.Adj.reachable (by exact hab.symm)
  · exact SimpleGraph.Reachable.refl _

/-- If `Γ` is connected and `S` is a proper nonempty subset of `V`, there exists `v ∉ S`
adjacent to some `s ∈ S`. -/
lemma exists_adj_outside_of_connected {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {S : Set V} (hne : S.Nonempty) (hproper : ∃ x, x ∉ S) :
    ∃ v ∉ S, ∃ s ∈ S, Γ.Adj v s := by
  obtain ⟨x, hx⟩ := hproper
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨w⟩ := hconn x s₀
  have aux : ∀ {a b : V} (w : Γ.Walk a b), a ∉ S → b ∈ S → ∃ v ∉ S, ∃ s ∈ S, Γ.Adj v s := by
    intro a b w ha hb
    induction w with
    | nil => exact (ha hb).elim
    | @cons u v c huv _ ih =>
      by_cases hv : v ∈ S
      · exact ⟨u, ha, v, hv, huv⟩
      · exact ih hv hb
  exact aux w hx hs₀

end Helpers

section CaseLongCycle

/-- Case II: If `Γ` is finite, connected, has no `T_3` minor, and has an induced cycle
of length `k ≥ 5`, then `Γ ≃g cycleGraph k` (Class B). -/
theorem isCycleGraph_of_induced_ge5 {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (hno : ¬ HasFusionMinor tripodGraph Γ)
    {k : ℕ} (hk : 5 ≤ k) (f : Fin k ↪ V)
    (hf : ∀ i j : Fin k, Γ.Adj (f i) (f j) ↔ (cycleGraph k).Adj i j) :
    IsCycleGraph Γ := by
  classical
  by_cases hsurj : Function.Surjective f
  · refine ⟨k, by omega, ⟨{
      toEquiv := (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm
      map_rel_iff' := by
        intro u v
        obtain ⟨i, rfl⟩ := hsurj u
        obtain ⟨j, rfl⟩ := hsurj v
        have hi : (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm (f i) = i :=
          (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm_apply_apply i
        have hj : (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm (f j) = j :=
          (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm_apply_apply j
        change (cycleGraph k).Adj ((Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm (f i))
          ((Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm (f j)) ↔ Γ.Adj (f i) (f j)
        rw [hi, hj]
        exact (hf i j).symm }⟩⟩
  · exfalso
    have hproper : ∃ x : V, x ∉ Set.range f := by
      simpa [Function.Surjective] using hsurj
    obtain ⟨v, hv_out, s, hs_in, hvs⟩ :=
      exists_adj_outside_of_connected hconn ⟨f ⟨0, by omega⟩, Set.mem_range_self _⟩ hproper
    obtain ⟨i_hit, rfl⟩ := hs_in
    have hv_ne : ∀ i : Fin k, v ≠ f i := fun i h => hv_out ⟨i, h.symm⟩
    have hnot_add : ∀ (a : Fin k) (d : ℕ) (_ : 2 ≤ d) (hd2 : d ≤ k - 2),
        ¬ Γ.Adj (f a) (f (a + ⟨d, by omega⟩)) := by
      intro a d hd1 hd2
      rw [hf]
      exact cycleGraph_not_adj_add (by omega) a d hd1 hd2
    have hstep_adj : ∀ a : Fin k, Γ.Adj (f a) (f (a + ⟨1, by omega⟩)) := by
      intro a; rw [hf]; exact cycleGraph_adj_succ (by omega) a
    have hne_add : ∀ (a : Fin k) (d : ℕ) (_ : 1 ≤ d) (hd2 : d ≤ k - 1),
        f a ≠ f (a + ⟨d, by omega⟩) := by
      intro a d hd1 hd2 h
      have heq := f.injective h
      have h1 : (a + ⟨d, by omega⟩) - a = a - a := congrArg (· - a) heq.symm
      rw [fin_add_sub_cancel] at h1
      have : NeZero k := ⟨by omega⟩
      have h2 : (⟨d, by omega⟩ : Fin k) = 0 := by simpa [sub_self] using h1
      have h3 := congrArg Fin.val h2
      rw [Fin.val_mk, Fin.val_zero] at h3
      omega
    by_cases hall : ∀ i : Fin k, Γ.Adj v (f i)
    · -- `r = k`: `C = {v}, L₁ = {f 0}, L₂ = {f 2}, L₃ = {f 3, f 4}`
      have h34 : Γ.Adj (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) := by
        have h34' : (⟨4, by omega⟩ : Fin k) = ⟨3, by omega⟩ + ⟨1, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_mk, Nat.mod_eq_of_lt (by omega : 4 < k)]
        rw [h34']; exact hstep_adj ⟨3, by omega⟩
      have h02 : ¬ Γ.Adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) := by
        have h02' : (⟨2, by omega⟩ : Fin k) = ⟨0, by omega⟩ + ⟨2, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_mk, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 < k)]
        rw [h02']; exact hnot_add ⟨0, by omega⟩ 2 (by omega) (by omega)
      have h03 : ¬ Γ.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩) := by
        have h03' : (⟨3, by omega⟩ : Fin k) = ⟨0, by omega⟩ + ⟨3, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_mk, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 3 < k)]
        rw [h03']; exact hnot_add ⟨0, by omega⟩ 3 (by omega) (by omega)
      have h24 : ¬ Γ.Adj (f ⟨2, by omega⟩) (f ⟨4, by omega⟩) := by
        have h24' : (⟨4, by omega⟩ : Fin k) = ⟨2, by omega⟩ + ⟨2, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_mk, Nat.mod_eq_of_lt (by omega : 4 < k)]
        rw [h24']; exact hnot_add ⟨2, by omega⟩ 2 (by omega) (by omega)
      have hne02 : f ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ := by simp [f.injective.eq_iff, Fin.ext_iff]
      have hne03 : f ⟨0, by omega⟩ ≠ f ⟨3, by omega⟩ := by simp [f.injective.eq_iff, Fin.ext_iff]
      have hne04 : f ⟨0, by omega⟩ ≠ f ⟨4, by omega⟩ := by simp [f.injective.eq_iff, Fin.ext_iff]
      have hne23 : f ⟨2, by omega⟩ ≠ f ⟨3, by omega⟩ := by simp [f.injective.eq_iff, Fin.ext_iff]
      have hne24 : f ⟨2, by omega⟩ ≠ f ⟨4, by omega⟩ := by simp [f.injective.eq_iff, Fin.ext_iff]
      apply hno
      refine hasFusionMinor_tripod_of_finsets {v} {f ⟨0, by omega⟩} {f ⟨2, by omega⟩}
        {f ⟨3, by omega⟩, f ⟨4, by omega⟩}
        (by simp) (by simp) (by simp) (by simp)
        (by simp [hv_ne _]) (by simp [hv_ne _]) (by simp [hv_ne _])
        (by simp [hne02]) (by simp [hne03, hne04]) (by simp [hne23, hne24])
        (conn_singleton Γ v) (conn_singleton Γ _) (conn_singleton Γ _) (conn_pair h34)
        ⟨v, by simp, f ⟨0, by omega⟩, by simp, hall _⟩
        ⟨v, by simp, f ⟨2, by omega⟩, by simp, hall _⟩
        ⟨v, by simp, f ⟨3, by omega⟩, by simp, hall _⟩
        ⟨f ⟨0, by omega⟩, by simp, f ⟨2, by omega⟩, by simp, h02⟩
        ⟨f ⟨0, by omega⟩, by simp, f ⟨3, by omega⟩, by simp, h03⟩
        ⟨f ⟨2, by omega⟩, by simp, f ⟨4, by omega⟩, by simp, h24⟩
    · push Not at hall
      obtain ⟨i_miss, hmiss⟩ := hall
      have hex_start : ∃ i₀ : Fin k, Γ.Adj v (f i₀) ∧ ¬ Γ.Adj v (f (i₀ - ⟨1, by omega⟩)) := by
        have aux : ∀ n : ℕ, (¬ Γ.Adj v (f (i_hit - ⟨n % k, Nat.mod_lt _ (by omega)⟩))) →
            ∃ i₀ : Fin k, Γ.Adj v (f i₀) ∧ ¬ Γ.Adj v (f (i₀ - ⟨1, by omega⟩)) := by
          intro n
          induction n with
          | zero =>
            intro h
            have : NeZero k := ⟨by omega⟩
            have h0 : (⟨0 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = 0 := by ext; simp
            rw [h0, sub_zero] at h
            exact (h hvs).elim
          | succ m ih =>
            intro hm
            by_cases hm' : Γ.Adj v (f (i_hit - ⟨m % k, Nat.mod_lt _ (by omega)⟩))
            · refine ⟨i_hit - ⟨m % k, Nat.mod_lt _ (by omega)⟩, hm', ?_⟩
              have : NeZero k := ⟨by omega⟩
              have hm1 : (⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                  ⟨m % k, Nat.mod_lt _ (by omega)⟩ + ⟨1, by omega⟩ := by
                ext; simp [Fin.add_def, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
              have heq : (i_hit - ⟨m % k, Nat.mod_lt _ (by omega)⟩ : Fin k) - ⟨1, by omega⟩ =
                  i_hit - ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
                rw [hm1]; abel
              rw [heq]; exact hm
            · exact ih hm'
        let d := (i_hit - i_miss).val
        have hd_lt : d < k := (i_hit - i_miss).isLt
        apply aux d
        have hd_eq : (⟨d % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i_hit - i_miss := by
          ext; simp [d, Nat.mod_eq_of_lt hd_lt]
        have : NeZero k := ⟨by omega⟩
        have heq : i_hit - ⟨d % k, Nat.mod_lt _ (by omega)⟩ = i_miss := by rw [hd_eq]; abel
        rw [heq]; exact hmiss
      obtain ⟨i₀, h0_adj, hpred_non⟩ := hex_start
      have hex_r_exists : ∃ r : ℕ, 1 ≤ r ∧ r ≤ k - 1 ∧
          ¬ Γ.Adj v (f (i₀ + ⟨r % k, Nat.mod_lt _ (by omega)⟩)) := by
        refine ⟨k - 1, by omega, le_rfl, ?_⟩
        have : NeZero k := ⟨by omega⟩
        have hkm1 : (⟨(k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) + ⟨1, by omega⟩ = 0 := by
          ext; simp only [Fin.val_add, Fin.val_zero, Fin.val_mk,
            Nat.mod_eq_of_lt (by omega : k - 1 < k), Nat.mod_eq_of_lt (by omega : 1 < k)]
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        have heq : i₀ + ⟨(k - 1) % k, Nat.mod_lt _ (by omega)⟩ = i₀ - ⟨1, by omega⟩ := by
          calc i₀ + ⟨(k - 1) % k, Nat.mod_lt _ (by omega)⟩
              = i₀ + (⟨(k - 1) % k, Nat.mod_lt _ (by omega)⟩ + ⟨1, by omega⟩) - ⟨1, by omega⟩ := by abel
            _ = i₀ + 0 - ⟨1, by omega⟩ := by rw [hkm1]
            _ = i₀ - ⟨1, by omega⟩ := by abel
        rw [heq]; exact hpred_non
      set r := Nat.find hex_r_exists
      have hr_spec := Nat.find_spec hex_r_exists
      have hr1 : 1 ≤ r := hr_spec.1
      have hr2 : r ≤ k - 1 := hr_spec.2.1
      have hrmod : r % k = r := Nat.mod_eq_of_lt (by omega)
      have hr_non : ¬ Γ.Adj v (f (i₀ + ⟨r, by omega⟩)) := by
        have h := hr_spec.2.2
        have h' : (⟨r % k, Nat.mod_lt r (by omega)⟩ : Fin k) = ⟨r, by omega⟩ := by
          ext; simp [hrmod]
        rwa [h'] at h
      have hr_adj : ∀ (j : ℕ) (hj : j < r), Γ.Adj v (f (i₀ + ⟨j, lt_of_lt_of_le hj (le_trans hr2 (Nat.sub_le k 1))⟩)) := by
        intro j hj
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
        · have heq : i₀ + ⟨0, by omega⟩ = i₀ := by ext; simp [Fin.val_add, Nat.mod_eq_of_lt i₀.isLt]
          rw [heq]; exact h0_adj
        · by_contra hcon
          have hj_lt_k : j < k := lt_of_lt_of_le hj (le_trans hr2 (Nat.sub_le k 1))
          have hjmod : (⟨j % k, Nat.mod_lt j (by omega)⟩ : Fin k) = ⟨j, hj_lt_k⟩ := by
            ext; simp [Nat.mod_eq_of_lt hj_lt_k]
          have hle := Nat.find_min' hex_r_exists ⟨hj1, by omega, by rwa [hjmod]⟩
          exact absurd hle (Nat.not_le_of_gt hj)
      let v0 := f i₀
      let v1 := f (i₀ + ⟨1, by omega⟩)
      let v2 := f (i₀ + ⟨2, by omega⟩)
      let v3 := f (i₀ + ⟨3, by omega⟩)
      let vm1 := f (i₀ - ⟨1, by omega⟩)
      have h01 : Γ.Adj v0 v1 := hstep_adj i₀
      have hm10 : Γ.Adj vm1 v0 := by
        dsimp only [vm1, v0]
        conv_rhs => rw [← fin_sub_add_self i₀ 1 (by omega)]
        exact hstep_adj _
      have h12 : Γ.Adj v1 v2 := by
        dsimp only [v1, v2]
        rw [← fin_add_nat i₀ 1 1 (by omega) (by omega) (by omega)]
        exact hstep_adj _
      have h23 : Γ.Adj v2 v3 := by
        dsimp only [v2, v3]
        rw [← fin_add_nat i₀ 2 1 (by omega) (by omega) (by omega)]
        exact hstep_adj _
      have h02 : ¬ Γ.Adj v0 v2 := hnot_add i₀ 2 (by omega) (by omega)
      have h03 : ¬ Γ.Adj v0 v3 := hnot_add i₀ 3 (by omega) (by omega)
      have h13 : ¬ Γ.Adj v1 v3 := by
        dsimp only [v1, v3]
        rw [← fin_add_nat i₀ 1 2 (by omega) (by omega) (by omega)]
        exact hnot_add _ 2 (by omega) (by omega)
      have hm1_1 : ¬ Γ.Adj vm1 v1 := by
        dsimp only [vm1, v1]
        rw [← fin_sub_add_nat i₀ 1 1 (by omega) (by omega) (by omega)]
        exact hnot_add _ 2 (by omega) (by omega)
      have hne_0_1 : v0 ≠ v1 := hne_add i₀ 1 (by omega) (by omega)
      have hne_0_2 : v0 ≠ v2 := hne_add i₀ 2 (by omega) (by omega)
      have hne_0_3 : v0 ≠ v3 := hne_add i₀ 3 (by omega) (by omega)
      have hne_0_m1 : v0 ≠ vm1 := hm10.ne.symm
      have hne_1_2 : v1 ≠ v2 := h12.ne
      have hne_1_3 : v1 ≠ v3 := by
        dsimp only [v1, v3]
        rw [← fin_add_nat i₀ 1 2 (by omega) (by omega) (by omega)]
        exact hne_add _ 2 (by omega) (by omega)
      have hne_2_3 : v2 ≠ v3 := h23.ne
      have hne_m1_1 : vm1 ≠ v1 := by
        dsimp only [vm1, v1]
        rw [← fin_sub_add_nat i₀ 1 1 (by omega) (by omega) (by omega)]
        exact hne_add _ 2 (by omega) (by omega)
      have hne_m1_2 : vm1 ≠ v2 := by
        dsimp only [vm1, v2]
        rw [← fin_sub_add_nat i₀ 1 2 (by omega) (by omega) (by omega)]
        exact hne_add _ 3 (by omega) (by omega)
      have hne_m1_3 : vm1 ≠ v3 := by
        dsimp only [vm1, v3]
        rw [← fin_sub_add_nat i₀ 1 3 (by omega) (by omega) (by omega)]
        exact hne_add _ 4 (by omega) (by omega)
      apply hno
      rcases eq_or_ne r 1 with hr_eq | hne1
      · -- `r = 1`: `C = {v0}, L₁ = {v}, L₂ = {v1}, L₃ = {vm1}`
        have hr_eq' : (⟨r, by omega⟩ : Fin k) = ⟨1, by omega⟩ := by ext; simp [hr_eq]
        have hv1 : ¬ Γ.Adj v v1 := by dsimp only [v1]; rw [← hr_eq']; exact hr_non
        exact hasFusionMinor_tripod_of_finsets {v0} {v} {v1} {vm1}
          (by simp) (by simp) (by simp) (by simp)
          (by simp [Finset.disjoint_left]; exact (hv_ne _).symm)
          (by simp [Finset.disjoint_left]; exact hne_0_1)
          (by simp [Finset.disjoint_left]; exact hne_0_m1)
          (by simp [Finset.disjoint_left]; exact hv_ne _)
          (by simp [Finset.disjoint_left]; exact hv_ne _)
          (by simp [Finset.disjoint_left]; exact hne_m1_1.symm)
          (conn_singleton Γ v0) (conn_singleton Γ v) (conn_singleton Γ v1) (conn_singleton Γ vm1)
          ⟨v0, by simp, v, by simp, h0_adj.symm⟩
          ⟨v0, by simp, v1, by simp, h01⟩
          ⟨v0, by simp, vm1, by simp, hm10.symm⟩
          ⟨v, by simp, v1, by simp, hv1⟩
          ⟨v, by simp, vm1, by simp, hpred_non⟩
          ⟨v1, by simp, vm1, by simp, fun h => hm1_1 h.symm⟩
      · rcases eq_or_ne r 2 with hr_eq | hne2
        · -- `r = 2`: `C = {v0}, L₁ = {v}, L₂ = {vm1}, L₃ = {v1, v2}`
          have hr_eq' : (⟨r, by omega⟩ : Fin k) = ⟨2, by omega⟩ := by ext; simp [hr_eq]
          have hv2 : ¬ Γ.Adj v v2 := by dsimp only [v2]; rw [← hr_eq']; exact hr_non
          exact hasFusionMinor_tripod_of_finsets {v0} {v} {vm1} {v1, v2}
            (by simp) (by simp) (by simp) (by simp)
            (by simp [Finset.disjoint_left]; exact (hv_ne _).symm)
            (by simp [Finset.disjoint_left]; exact hne_0_m1)
            (by simp [Finset.disjoint_left]; exact ⟨hne_0_1, hne_0_2⟩)
            (by simp [Finset.disjoint_left]; exact hv_ne _)
            (by simp [Finset.disjoint_left]; exact ⟨hv_ne _, hv_ne _⟩)
            (by simp [Finset.disjoint_left]; exact ⟨hne_m1_1, hne_m1_2⟩)
            (conn_singleton Γ v0) (conn_singleton Γ v) (conn_singleton Γ vm1) (conn_pair h12)
            ⟨v0, by simp, v, by simp, h0_adj.symm⟩
            ⟨v0, by simp, vm1, by simp, hm10.symm⟩
            ⟨v0, by simp, v1, by simp, h01⟩
            ⟨v, by simp, vm1, by simp, hpred_non⟩
            ⟨v, by simp, v2, by simp, hv2⟩
            ⟨vm1, by simp, v1, by simp, hm1_1⟩
        · rcases eq_or_ne r 3 with hr_eq | hne3
          · -- `r = 3`: `C = {v1}, L₁ = {v}, L₂ = {v0, vm1}, L₃ = {v2, v3}`
            have hv1 : Γ.Adj v v1 := hr_adj 1 (by omega)
            have hr_eq' : (⟨r, by omega⟩ : Fin k) = ⟨3, by omega⟩ := by ext; simp [hr_eq]
            have hv3 : ¬ Γ.Adj v v3 := by dsimp only [v3]; rw [← hr_eq']; exact hr_non
            exact hasFusionMinor_tripod_of_finsets {v1} {v} {v0, vm1} {v2, v3}
              (by simp) (by simp) (by simp) (by simp)
              (by simp [Finset.disjoint_left]; exact (hv_ne _).symm)
              (by simp [Finset.disjoint_left]; exact ⟨hne_0_1.symm, hne_m1_1.symm⟩)
              (by simp [Finset.disjoint_left]; exact ⟨hne_1_2, hne_1_3⟩)
              (by simp [Finset.disjoint_left]; exact ⟨hv_ne _, hv_ne _⟩)
              (by simp [Finset.disjoint_left]; exact ⟨hv_ne _, hv_ne _⟩)
              (by simp [Finset.disjoint_left]; exact ⟨⟨hne_0_2, hne_0_3⟩, ⟨hne_m1_2, hne_m1_3⟩⟩)
              (conn_singleton Γ v1) (conn_singleton Γ v) (conn_pair hm10.symm) (conn_pair h23)
              ⟨v1, by simp, v, by simp, hv1.symm⟩
              ⟨v1, by simp, v0, by simp, h01.symm⟩
              ⟨v1, by simp, v2, by simp, h12⟩
              ⟨v, by simp, vm1, by simp, hpred_non⟩
              ⟨v, by simp, v3, by simp, hv3⟩
              ⟨v0, by simp, v2, by simp, h02⟩
          · -- `4 ≤ r`: `C = {v}, L₁ = {v0}, L₂ = {v1, v2}, L₃ = {v3}`
            have hr4 : 4 ≤ r := by omega
            have hv1 : Γ.Adj v v1 := hr_adj 1 (by omega)
            have hv3 : Γ.Adj v v3 := hr_adj 3 (by omega)
            exact hasFusionMinor_tripod_of_finsets {v} {v0} {v1, v2} {v3}
              (by simp) (by simp) (by simp) (by simp)
              (by simp [Finset.disjoint_left]; exact hv_ne _)
              (by simp [Finset.disjoint_left]; exact ⟨hv_ne _, hv_ne _⟩)
              (by simp [Finset.disjoint_left]; exact hv_ne _)
              (by simp [Finset.disjoint_left]; exact ⟨hne_0_1, hne_0_2⟩)
              (by simp [Finset.disjoint_left]; exact hne_0_3)
              (by simp [Finset.disjoint_left]; exact ⟨hne_1_3, hne_2_3⟩)
              (conn_singleton Γ v) (conn_singleton Γ v0) (conn_pair h12) (conn_singleton Γ v3)
              ⟨v, by simp, v0, by simp, h0_adj⟩
              ⟨v, by simp, v1, by simp, hv1⟩
              ⟨v, by simp, v3, by simp, hv3⟩
              ⟨v0, by simp, v2, by simp, h02⟩
              ⟨v0, by simp, v3, by simp, h03⟩
              ⟨v1, by simp, v3, by simp, h13⟩

end CaseLongCycle
