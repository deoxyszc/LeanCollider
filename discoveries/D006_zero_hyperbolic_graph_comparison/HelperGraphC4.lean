import HelperBase
import HelperGraph
import HelperGraphClass
import Mathlib.Tactic

/-!
# Graph Classification `(4) → (5)` (Part 2: Graphs Containing an Induced `C_4`)
-/

section CaseC4

private lemma c4_adj_iff_ne_add2 (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔ (i = j + 1 ∨ j = i + 1) := by
  fin_cases i <;> fin_cases j <;> simp [cycleGraph] <;> decide

private lemma c4_miss_opp_aux {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (hno : ¬ HasFusionMinor tripodGraph Γ)
    (f : Fin 4 ↪ V) (hf : ∀ i j : Fin 4, Γ.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j)
    {u : V} (hu : u ∉ Set.range f)
    {a i j : Fin 4}
    (hai : (cycleGraph 4).Adj a i) (haj : (cycleGraph 4).Adj a j) (hij : ¬ (cycleGraph 4).Adj i j)
    (hne_ij : i ≠ j)
    (ha : Γ.Adj u (f a)) (hi : ¬ Γ.Adj u (f i)) (hj : ¬ Γ.Adj u (f j)) : False := by
  have hu_ne : ∀ x : Fin 4, u ≠ f x := fun x h => hu ⟨x, h.symm⟩
  apply hno
  exact hasFusionMinor_tripod_of_finsets {f a} {u} {f i} {f j}
    (by simp) (by simp) (by simp) (by simp)
    (by simp [(hu_ne a).symm]) (by simp [f.injective.eq_iff, hai.ne]) (by simp [f.injective.eq_iff, haj.ne])
    (by simp [hu_ne i]) (by simp [hu_ne j]) (by simp [f.injective.eq_iff, hne_ij])
    (conn_singleton Γ _) (conn_singleton Γ u) (conn_singleton Γ _) (conn_singleton Γ _)
    ⟨f a, by simp, u, by simp, ha.symm⟩
    ⟨f a, by simp, f i, by simp, (hf a i).mpr hai⟩
    ⟨f a, by simp, f j, by simp, (hf a j).mpr haj⟩
    ⟨u, by simp, f i, by simp, hi⟩
    ⟨u, by simp, f j, by simp, hj⟩
    ⟨f i, by simp, f j, by simp, fun h => hij ((hf i j).mp h)⟩

private lemma c4_miss_adj_aux {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (hno : ¬ HasFusionMinor tripodGraph Γ)
    (f : Fin 4 ↪ V) (hf : ∀ i j : Fin 4, Γ.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j)
    {u : V} (hu : u ∉ Set.range f)
    {a i j : Fin 4}
    (hai : (cycleGraph 4).Adj a i) (hab : (cycleGraph 4).Adj a (i + 2))
    (hbj : (cycleGraph 4).Adj (i + 2) j) (hbi : ¬ (cycleGraph 4).Adj (i + 2) i)
    (hne_aj : a ≠ j) (hne_bi : i + 2 ≠ i) (hne_ij : i ≠ j)
    (ha : Γ.Adj u (f a)) (hi : ¬ Γ.Adj u (f i)) (hj : ¬ Γ.Adj u (f j)) : False := by
  let b := i + 2
  have hu_ne : ∀ x : Fin 4, u ≠ f x := fun x h => hu ⟨x, h.symm⟩
  apply hno
  by_cases hb : Γ.Adj u (f b)
  · exact hasFusionMinor_tripod_of_finsets {f a} {u} {f i} {f b, f j}
      (by simp) (by simp) (by simp) (by simp)
      (by simp [(hu_ne a).symm]) (by simp [f.injective.eq_iff, hai.ne])
      (by simp [f.injective.eq_iff, show a ≠ b from hab.ne, hne_aj])
      (by simp [hu_ne i]) (by simp [hu_ne b, hu_ne j])
      (by simp [f.injective.eq_iff, show i ≠ b from hne_bi.symm, hne_ij])
      (conn_singleton Γ _) (conn_singleton Γ u) (conn_singleton Γ _) (conn_pair ((hf b j).mpr hbj))
      ⟨f a, by simp, u, by simp, ha.symm⟩
      ⟨f a, by simp, f i, by simp, (hf a i).mpr hai⟩
      ⟨f a, by simp, f b, by simp, (hf a b).mpr hab⟩
      ⟨u, by simp, f i, by simp, hi⟩
      ⟨u, by simp, f j, by simp, hj⟩
      ⟨f i, by simp, f b, by simp, fun h => hbi ((hf b i).mp h.symm)⟩
  · exact hasFusionMinor_tripod_of_finsets {f a} {u} {f b} {f i}
      (by simp) (by simp) (by simp) (by simp)
      (by simp [(hu_ne a).symm]) (by simp [f.injective.eq_iff, show a ≠ b from hab.ne])
      (by simp [f.injective.eq_iff, hai.ne])
      (by simp [hu_ne b]) (by simp [hu_ne i]) (by simp [f.injective.eq_iff, show b ≠ i from hne_bi])
      (conn_singleton Γ _) (conn_singleton Γ u) (conn_singleton Γ _) (conn_singleton Γ _)
      ⟨f a, by simp, u, by simp, ha.symm⟩
      ⟨f a, by simp, f b, by simp, (hf a b).mpr hab⟩
      ⟨f a, by simp, f i, by simp, (hf a i).mpr hai⟩
      ⟨u, by simp, f b, by simp, hb⟩
      ⟨u, by simp, f i, by simp, hi⟩
      ⟨f b, by simp, f i, by simp, fun h => hbi ((hf b i).mp h)⟩

/-- Any vertex `u ∉ C_4` adjacent to at least one vertex of an induced `C_4` misses
at most one vertex of the `C_4`. -/
lemma c4_miss_at_most_one {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (hno : ¬ HasFusionMinor tripodGraph Γ)
    (f : Fin 4 ↪ V) (hf : ∀ i j : Fin 4, Γ.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j)
    {u : V} (hu : u ∉ Set.range f)
    {a : Fin 4} (ha : Γ.Adj u (f a)) :
    ∀ i j : Fin 4, i ≠ j → ¬ Γ.Adj u (f i) → ¬ Γ.Adj u (f j) → False := by
  intro i j hij hi hj
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    try (exact (hij rfl).elim)
  all_goals
    try (exact hi ha)
    try (exact hj ha)
  all_goals
    first
    | exact c4_miss_opp_aux hno f hf hu (by rw [c4_adj_iff_ne_add2]; decide) (by rw [c4_adj_iff_ne_add2]; decide)
        (by rw [c4_adj_iff_ne_add2]; decide) (by decide) ha hi hj
    | exact c4_miss_adj_aux hno f hf hu (by rw [c4_adj_iff_ne_add2]; decide) (by rw [c4_adj_iff_ne_add2]; decide)
        (by rw [c4_adj_iff_ne_add2]; decide) (by rw [c4_adj_iff_ne_add2]; decide) (by decide) (by decide) (by decide) ha hi hj
    | exact c4_miss_adj_aux hno f hf hu (by rw [c4_adj_iff_ne_add2]; decide) (by rw [c4_adj_iff_ne_add2]; decide)
        (by rw [c4_adj_iff_ne_add2]; decide) (by rw [c4_adj_iff_ne_add2]; decide) (by decide) (by decide) (by decide) ha hj hi

/-- Every vertex outside `C_4` is adjacent to at least one vertex of `C_4`. -/
lemma c4_all_adj {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (hno : ¬ HasFusionMinor tripodGraph Γ)
    (f : Fin 4 ↪ V) (hf : ∀ i j : Fin 4, Γ.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j) :
    ∀ x : V, x ∉ Set.range f → ∃ i : Fin 4, Γ.Adj x (f i) := by
  intro x hx
  by_contra hnone
  push Not at hnone
  let S : Set V := {v | v ∈ Set.range f ∨ ∃ i : Fin 4, Γ.Adj v (f i)}
  have hneS : S.Nonempty := ⟨f 0, Or.inl ⟨0, rfl⟩⟩
  have hxS : x ∉ S := by
    rintro (h | h)
    · exact hx h
    · obtain ⟨i, hi⟩ := h; exact hnone i hi
  obtain ⟨u, huS, s, hsS, hus⟩ := exists_adj_outside_of_connected hconn hneS ⟨x, hxS⟩
  have hu_out : u ∉ Set.range f := fun h => huS (Or.inl h)
  have hu_none : ∀ i : Fin 4, ¬ Γ.Adj u (f i) := fun i hi => huS (Or.inr ⟨i, hi⟩)
  have hs_out : s ∉ Set.range f := by
    rintro ⟨i, rfl⟩
    exact hu_none i hus
  have hs_adj : ∃ i : Fin 4, Γ.Adj s (f i) := by
    rcases hsS with h | h
    · exact (hs_out h).elim
    · exact h
  obtain ⟨a, ha⟩ := hs_adj
  have hu_ne_s : u ≠ s := hus.ne
  have hu_ne : ∀ i : Fin 4, u ≠ f i := fun i h => hu_out ⟨i, h.symm⟩
  have hs_ne : ∀ i : Fin 4, s ≠ f i := fun i h => hs_out ⟨i, h.symm⟩
  have hmiss := c4_miss_at_most_one hno f hf hs_out ha
  by_cases h02 : Γ.Adj s (f 0) ∧ Γ.Adj s (f 2)
  · have h02_non : ¬ Γ.Adj (f 0) (f 2) := by rw [hf, c4_adj_iff_ne_add2]; decide
    apply hno
    exact hasFusionMinor_tripod_of_finsets {s} {u} {f 0} {f 2}
      (by simp) (by simp) (by simp) (by simp)
      (by simp [hu_ne_s.symm]) (by simp [hs_ne 0]) (by simp [hs_ne 2])
      (by simp [hu_ne 0]) (by simp [hu_ne 2]) (by simp [f.injective.eq_iff])
      (conn_singleton Γ s) (conn_singleton Γ u) (conn_singleton Γ _) (conn_singleton Γ _)
      ⟨s, by simp, u, by simp, hus.symm⟩
      ⟨s, by simp, f 0, by simp, h02.1⟩
      ⟨s, by simp, f 2, by simp, h02.2⟩
      ⟨u, by simp, f 0, by simp, hu_none 0⟩
      ⟨u, by simp, f 2, by simp, hu_none 2⟩
      ⟨f 0, by simp, f 2, by simp, h02_non⟩
  · have h13 : Γ.Adj s (f 1) ∧ Γ.Adj s (f 3) := by
      by_cases hs0 : Γ.Adj s (f 0)
      · have hs2 : ¬ Γ.Adj s (f 2) := fun h => h02 ⟨hs0, h⟩
        refine ⟨?_, ?_⟩
        · by_contra h1; exact hmiss 1 2 (by decide) h1 hs2
        · by_contra h3; exact hmiss 3 2 (by decide) h3 hs2
      · refine ⟨?_, ?_⟩
        · by_contra h1; exact hmiss 0 1 (by decide) hs0 h1
        · by_contra h3; exact hmiss 0 3 (by decide) hs0 h3
    have h13_non : ¬ Γ.Adj (f 1) (f 3) := by rw [hf, c4_adj_iff_ne_add2]; decide
    apply hno
    exact hasFusionMinor_tripod_of_finsets {s} {u} {f 1} {f 3}
      (by simp) (by simp) (by simp) (by simp)
      (by simp [hu_ne_s.symm]) (by simp [hs_ne 1]) (by simp [hs_ne 3])
      (by simp [hu_ne 1]) (by simp [hu_ne 3]) (by simp [f.injective.eq_iff])
      (conn_singleton Γ s) (conn_singleton Γ u) (conn_singleton Γ _) (conn_singleton Γ _)
      ⟨s, by simp, u, by simp, hus.symm⟩
      ⟨s, by simp, f 1, by simp, h13.1⟩
      ⟨s, by simp, f 3, by simp, h13.2⟩
      ⟨u, by simp, f 1, by simp, hu_none 1⟩
      ⟨u, by simp, f 3, by simp, hu_none 3⟩
      ⟨f 1, by simp, f 3, by simp, h13_non⟩

private lemma o3_miss_one_tripod {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (hno : ¬ HasFusionMinor tripodGraph Γ)
    {a0 a1 b0 b1 c0 c1 z : V}
    (hnd : [a0, a1, b0, b1, c0, c1, z].Nodup)
    (ha01 : ¬ Γ.Adj a0 a1) (hc01 : ¬ Γ.Adj c0 c1)
    (hb0_a0 : Γ.Adj b0 a0) (hb0_c0 : Γ.Adj b0 c0) (hb0_a1 : Γ.Adj b0 a1)
    (ha1_c1 : Γ.Adj a1 c1) (hz_c0 : Γ.Adj z c0) (hz_a0 : ¬ Γ.Adj z a0) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  rcases hnd with ⟨⟨ha0a1, ha0b0, ha0b1, ha0c0, ha0c1, ha0z⟩,
    ⟨ha1b0, ha1b1, ha1c0, ha1c1', ha1z⟩,
    ⟨hb0b1, hb0c0', hb0c1, hb0z⟩,
    ⟨hb1c0, hb1c1, hb1z⟩,
    ⟨hc0c1', hc0z⟩,
    hc1z⟩
  apply hno
  exact hasFusionMinor_tripod_of_finsets {b0} {a0} {z, c0} {a1, c1}
    (by simp) (by simp) (by simp) (by simp)
    (by simp [Ne.symm ha0b0])
    (by simp [hb0z, hb0c0'])
    (by simp [Ne.symm ha1b0, hb0c1])
    (by simp [ha0z, ha0c0])
    (by simp [ha0a1, ha0c1])
    (by
      rw [Finset.disjoint_left]
      rintro x hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ha1z rfl
      · exact hc1z.1 rfl
      · exact ha1c0 rfl
      · exact hc0c1' rfl)
    (conn_singleton Γ b0) (conn_singleton Γ a0) (conn_pair hz_c0) (conn_pair ha1_c1)
    ⟨b0, by simp, a0, by simp, hb0_a0⟩
    ⟨b0, by simp, c0, by simp, hb0_c0⟩
    ⟨b0, by simp, a1, by simp, hb0_a1⟩
    ⟨a0, by simp, z, by simp, fun h => hz_a0 h.symm⟩
    ⟨a0, by simp, a1, by simp, ha01⟩
    ⟨c0, by simp, c1, by simp, hc01⟩

set_option maxHeartbeats 800000 in
/-- Case III: If `Γ` is finite, connected, has no `T_3` minor, and has an induced `C_4`,
then `Γ` is `C_4` (Class B), `K_m ∨ C_4` (Class C), `\overline{K_2 ⊔ K_{1,m}}` (Class D),
or `O_3` (Class E). -/
theorem classify_of_induced_c4 {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (hno : ¬ HasFusionMinor tripodGraph Γ)
    (f : Fin 4 ↪ V) (hf : ∀ i j : Fin 4, Γ.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j) :
    IsCycleGraph Γ ∨ IsKmJoinC4 Γ ∨ IsCompK2DisjK1m Γ ∨ IsOctahedron3 Γ := by
  classical
  have hall_adj := c4_all_adj hconn hno f hf
  let W : Finset V := Finset.univ.filter (fun u => u ∉ Set.range f ∧ ∀ i : Fin 4, Γ.Adj u (f i))
  let A : Fin 4 → Finset V := fun i =>
    Finset.univ.filter (fun u => u ∉ Set.range f ∧ ¬ Γ.Adj u (f i) ∧ ∀ j ≠ i, Γ.Adj u (f j))
  have hpart : ∀ u : V, u ∉ Set.range f → u ∈ W ∨ ∃ i : Fin 4, u ∈ A i := by
    intro u hu
    obtain ⟨a, ha⟩ := hall_adj u hu
    by_cases hW : ∀ i : Fin 4, Γ.Adj u (f i)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hW⟩)
    · push Not at hW
      obtain ⟨i, hi⟩ := hW
      refine Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hi, fun j hj => ?_⟩⟩
      by_contra hj_non
      exact c4_miss_at_most_one hno f hf hu ha i j hj.symm hi hj_non
  by_cases hW_nonclique : ∃ w₁ ∈ W, ∃ w₂ ∈ W, w₁ ≠ w₂ ∧ ¬ Γ.Adj w₁ w₂
  · -- Subcase: `W` has a non-edge `w₁ ≁ w₂` → `Γ ≃g octahedron 3` (Class E)
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne, hw_non⟩ := hW_nonclique
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    rcases hw₁ with ⟨hw₁_out, hw₁_adj⟩
    rcases hw₂ with ⟨hw₂_out, hw₂_adj⟩
    have hw₁_ne : ∀ i : Fin 4, w₁ ≠ f i := fun i h => hw₁_out ⟨i, h.symm⟩
    have hw₂_ne : ∀ i : Fin 4, w₂ ≠ f i := fun i h => hw₂_out ⟨i, h.symm⟩
    have hc4_0123 : ∀ i j : Fin 4, Γ.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := hf
    let g1 : Fin 4 ↪ V :=
      ⟨fun i => match i with | 0 => f 0 | 1 => w₁ | 2 => f 2 | 3 => w₂, by
        intro i j h
        fin_cases i <;> fin_cases j <;> dsimp only at h
        · rfl
        · exact (hw₁_ne 0 h.symm).elim
        · exact congrArg Fin.val (f.injective h) |> fun h' => by simp at h'
        · exact (hw₂_ne 0 h.symm).elim
        · exact (hw₁_ne 0 h).elim
        · rfl
        · exact (hw₁_ne 2 h).elim
        · exact (hw_ne h).elim
        · exact congrArg Fin.val (f.injective h) |> fun h' => by simp at h'
        · exact (hw₁_ne 2 h.symm).elim
        · rfl
        · exact (hw₂_ne 2 h.symm).elim
        · exact (hw₂_ne 0 h).elim
        · exact (hw_ne h.symm).elim
        · exact (hw₂_ne 2 h).elim
        · rfl⟩
    have h02_n' : ¬ Γ.Adj (f 0) (f 2) := by rw [hf, c4_adj_iff_ne_add2]; decide
    have h13_n' : ¬ Γ.Adj (f 1) (f 3) := by rw [hf, c4_adj_iff_ne_add2]; decide
    have hg1 : ∀ i j : Fin 4, Γ.Adj (g1 i) (g1 j) ↔ (cycleGraph 4).Adj i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp only [g1] <;> rw [c4_adj_iff_ne_add2]
      · exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => (hw₁_adj 0).symm⟩
      · exact ⟨fun h => (h02_n' h).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => (hw₂_adj 0).symm⟩
      · exact ⟨fun _ => by simp, fun _ => hw₁_adj 0⟩
      · exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => hw₁_adj 2⟩
      · exact ⟨fun h => (hw_non h).elim, by intro h; simp at h⟩
      · exact ⟨fun h => (h02_n' h.symm).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => (hw₁_adj 2).symm⟩
      · exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => (hw₂_adj 2).symm⟩
      · exact ⟨fun _ => by simp, fun _ => hw₂_adj 0⟩
      · exact ⟨fun h => (hw_non h.symm).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => hw₂_adj 2⟩
      · exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, by intro h; simp at h⟩
    let g2 : Fin 4 ↪ V :=
      ⟨fun i => match i with | 0 => f 1 | 1 => w₁ | 2 => f 3 | 3 => w₂, by
        intro i j h
        fin_cases i <;> fin_cases j <;> dsimp only at h
        · rfl
        · exact (hw₁_ne 1 h.symm).elim
        · exact congrArg Fin.val (f.injective h) |> fun h' => by simp at h'
        · exact (hw₂_ne 1 h.symm).elim
        · exact (hw₁_ne 1 h).elim
        · rfl
        · exact (hw₁_ne 3 h).elim
        · exact (hw_ne h).elim
        · exact congrArg Fin.val (f.injective h) |> fun h' => by simp at h'
        · exact (hw₁_ne 3 h.symm).elim
        · rfl
        · exact (hw₂_ne 3 h.symm).elim
        · exact (hw₂_ne 1 h).elim
        · exact (hw_ne h.symm).elim
        · exact (hw₂_ne 3 h).elim
        · rfl⟩
    have hg2 : ∀ i j : Fin 4, Γ.Adj (g2 i) (g2 j) ↔ (cycleGraph 4).Adj i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp only [g2] <;> rw [c4_adj_iff_ne_add2]
      · exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => (hw₁_adj 1).symm⟩
      · exact ⟨fun h => (h13_n' h).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => (hw₂_adj 1).symm⟩
      · exact ⟨fun _ => by simp, fun _ => hw₁_adj 1⟩
      · exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => hw₁_adj 3⟩
      · exact ⟨fun h => (hw_non h).elim, by intro h; simp at h⟩
      · exact ⟨fun h => (h13_n' h.symm).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => (hw₁_adj 3).symm⟩
      · exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => (hw₂_adj 3).symm⟩
      · exact ⟨fun _ => by simp, fun _ => hw₂_adj 1⟩
      · exact ⟨fun h => (hw_non h.symm).elim, by intro h; simp at h⟩
      · exact ⟨fun _ => by simp, fun _ => hw₂_adj 3⟩
      · exact ⟨fun h => (Γ.loopless.irrefl _ h).elim, by intro h; simp at h⟩
    have hno_7th : ∀ z : V, z ∉ ({f 0, f 1, f 2, f 3, w₁, w₂} : Finset V) → False := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases hz with ⟨hz0, hz1, hz2, hz3, hzw1, hzw2⟩
      have hz_out : z ∉ Set.range f := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hz0 hi.symm
        · exact hz1 hi.symm
        · exact hz2 hi.symm
        · exact hz3 hi.symm
      have hz_g1 : z ∉ Set.range g1 := by
        rintro ⟨i, hi⟩
        fin_cases i <;> dsimp only [g1] at hi
        · exact hz0 hi.symm
        · exact hzw1 hi.symm
        · exact hz2 hi.symm
        · exact hzw2 hi.symm
      have hz_g2 : z ∉ Set.range g2 := by
        rintro ⟨i, hi⟩
        fin_cases i <;> dsimp only [g2] at hi
        · exact hz1 hi.symm
        · exact hzw1 hi.symm
        · exact hz3 hi.symm
        · exact hzw2 hi.symm
      obtain ⟨a, ha⟩ := hall_adj z hz_out
      have hmiss0 := c4_miss_at_most_one hno f hf hz_out ha
      have ha_g1 : ∃ i : Fin 4, Γ.Adj z (g1 i) := by
        by_cases h0 : Γ.Adj z (f 0)
        · exact ⟨0, h0⟩
        · have h2 : Γ.Adj z (f 2) := by by_contra h2; exact hmiss0 0 2 (by decide) h0 h2
          exact ⟨2, h2⟩
      obtain ⟨a1, ha1⟩ := ha_g1
      have hmiss1 := c4_miss_at_most_one hno g1 hg1 hz_g1 ha1
      have ha_g2 : ∃ i : Fin 4, Γ.Adj z (g2 i) := by
        by_cases h1 : Γ.Adj z (f 1)
        · exact ⟨0, h1⟩
        · have h3 : Γ.Adj z (f 3) := by by_contra h3; exact hmiss0 1 3 (by decide) h1 h3
          exact ⟨2, h3⟩
      obtain ⟨a2, ha2⟩ := ha_g2
      have hmiss2 := c4_miss_at_most_one hno g2 hg2 hz_g2 ha2
      have h01 : Γ.Adj (f 0) (f 1) := (hf 0 1).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h12 : Γ.Adj (f 1) (f 2) := (hf 1 2).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h23 : Γ.Adj (f 2) (f 3) := (hf 2 3).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h30 : Γ.Adj (f 3) (f 0) := (hf 3 0).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h02_n : ¬ Γ.Adj (f 0) (f 2) := by rw [hf, c4_adj_iff_ne_add2]; decide
      have h13_n : ¬ Γ.Adj (f 1) (f 3) := by rw [hf, c4_adj_iff_ne_add2]; decide
      by_cases hz_f0 : Γ.Adj z (f 0)
      · by_cases hz_f1 : Γ.Adj z (f 1)
        · by_cases hz_f2 : Γ.Adj z (f 2)
          · by_cases hz_f3 : Γ.Adj z (f 3)
            · by_cases hz_w1 : Γ.Adj z w₁
              · by_cases hz_w2 : Γ.Adj z w₂
                · -- misses 0: `C = {z}, L₁ = {f 0, f 1}, L₂ = {f 2, w₁}, L₃ = {f 3, w₂}`
                  exact hno (hasFusionMinor_tripod_of_finsets {z} {f 0, f 1} {f 2, w₁} {f 3, w₂}
                    (by simp) (by simp) (by simp) (by simp)
                    (by simp [hz0, hz1]) (by simp [hz2, hzw1]) (by simp [hz3, hzw2])
                    (by simp [f.injective.eq_iff, hw₁_ne 0, hw₁_ne 1])
                    (by simp [f.injective.eq_iff, hw₂_ne 0, hw₂_ne 1])
                    (by simp [f.injective.eq_iff, Ne.symm (hw₁_ne 3), hw₂_ne 2, Ne.symm hw_ne])
                    (conn_singleton Γ z) (conn_pair h01) (conn_pair (hw₁_adj 2).symm) (conn_pair (hw₂_adj 3).symm)
                    ⟨z, by simp, f 0, by simp, hz_f0⟩
                    ⟨z, by simp, f 2, by simp, hz_f2⟩
                    ⟨z, by simp, f 3, by simp, hz_f3⟩
                    ⟨f 0, by simp, f 2, by simp, h02_n⟩
                    ⟨f 1, by simp, f 3, by simp, h13_n⟩
                    ⟨w₁, by simp, w₂, by simp, hw_non⟩)
                · -- misses w₂
                  exact o3_miss_one_tripod hno (a0 := w₂) (a1 := w₁) (b0 := f 0) (b1 := f 2) (c0 := f 1) (c1 := f 3)
                    (by simp [f.injective.eq_iff, hw₁_ne, hw₂_ne, Ne.symm (hw₁_ne _), Ne.symm (hw₂_ne _), hw_ne, Ne.symm hw_ne,
                      Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, Ne.symm hz3, Ne.symm hzw1, Ne.symm hzw2])
                    (fun h => hw_non h.symm) h13_n (hw₂_adj 0).symm h01 (hw₁_adj 0).symm
                    (hw₁_adj 3) hz_f1 hz_w2
              · -- `¬ Γ.Adj z w₁`: must be adj to `w₂` by `hmiss1`
                have hz_w2 : Γ.Adj z w₂ := by by_contra h; exact hmiss1 1 3 (by decide) hz_w1 h
                exact o3_miss_one_tripod hno (a0 := w₁) (a1 := w₂) (b0 := f 0) (b1 := f 2) (c0 := f 1) (c1 := f 3)
                  (by simp [f.injective.eq_iff, hw₁_ne, hw₂_ne, Ne.symm (hw₁_ne _), Ne.symm (hw₂_ne _), hw_ne, Ne.symm hw_ne,
                    Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, Ne.symm hz3, Ne.symm hzw1, Ne.symm hzw2])
                  hw_non h13_n (hw₁_adj 0).symm h01 (hw₂_adj 0).symm
                  (hw₂_adj 3) hz_f1 hz_w1
            · -- `¬ Γ.Adj z (f 3)`: adj to `w₁` by `hmiss2`
              have hz_w1 : Γ.Adj z w₁ := by by_contra h; exact hmiss2 2 1 (by decide) hz_f3 h
              exact o3_miss_one_tripod hno (a0 := f 3) (a1 := f 1) (b0 := f 0) (b1 := f 2) (c0 := w₁) (c1 := w₂)
                (by simp [f.injective.eq_iff, hw₁_ne, hw₂_ne, Ne.symm (hw₁_ne _), Ne.symm (hw₂_ne _), hw_ne, Ne.symm hw_ne,
                  Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, Ne.symm hz3, Ne.symm hzw1, Ne.symm hzw2])
                (fun h => h13_n h.symm) hw_non h30.symm (hw₁_adj 0).symm h01
                (hw₂_adj 1).symm hz_w1 hz_f3
          · -- `¬ Γ.Adj z (f 2)`: adj to `f 3` by `hmiss0`, adj to `w₁` by `hmiss1`
            have hz_f3 : Γ.Adj z (f 3) := by by_contra h; exact hmiss0 2 3 (by decide) hz_f2 h
            have hz_w1 : Γ.Adj z w₁ := by by_contra h; exact hmiss1 2 1 (by decide) hz_f2 h
            exact o3_miss_one_tripod hno (a0 := f 2) (a1 := f 0) (b0 := f 1) (b1 := f 3) (c0 := w₁) (c1 := w₂)
              (by simp [f.injective.eq_iff, hw₁_ne, hw₂_ne, Ne.symm (hw₁_ne _), Ne.symm (hw₂_ne _), hw_ne, Ne.symm hw_ne,
                Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, Ne.symm hz3, Ne.symm hzw1, Ne.symm hzw2])
              (fun h => h02_n h.symm) hw_non h12 (hw₁_adj 1).symm h01.symm
              (hw₂_adj 0).symm hz_w1 hz_f2
        · -- `¬ Γ.Adj z (f 1)`: adj to `f 2` by `hmiss0`, adj to `w₁` by `hmiss2`
          have hz_f2 : Γ.Adj z (f 2) := by by_contra h; exact hmiss0 1 2 (by decide) hz_f1 h
          have hz_w1 : Γ.Adj z w₁ := by by_contra h; exact hmiss2 0 1 (by decide) hz_f1 h
          exact o3_miss_one_tripod hno (a0 := f 1) (a1 := f 3) (b0 := f 0) (b1 := f 2) (c0 := w₁) (c1 := w₂)
            (by simp [f.injective.eq_iff, hw₁_ne, hw₂_ne, Ne.symm (hw₁_ne _), Ne.symm (hw₂_ne _), hw_ne, Ne.symm hw_ne,
              Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, Ne.symm hz3, Ne.symm hzw1, Ne.symm hzw2])
            h13_n hw_non h01 (hw₁_adj 0).symm h30.symm
            (hw₂_adj 3).symm hz_w1 hz_f1
      · -- `¬ Γ.Adj z (f 0)`: adj to `f 1` by `hmiss0`, adj to `w₁` by `hmiss1`
        have hz_f1 : Γ.Adj z (f 1) := by by_contra h; exact hmiss0 0 1 (by decide) hz_f0 h
        have hz_w1 : Γ.Adj z w₁ := by by_contra h; exact hmiss1 0 1 (by decide) hz_f0 h
        exact o3_miss_one_tripod hno (a0 := f 0) (a1 := f 2) (b0 := f 1) (b1 := f 3) (c0 := w₁) (c1 := w₂)
          (by simp [f.injective.eq_iff, hw₁_ne, hw₂_ne, Ne.symm (hw₁_ne _), Ne.symm (hw₂_ne _), hw_ne, Ne.symm hw_ne,
            Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, Ne.symm hz3, Ne.symm hzw1, Ne.symm hzw2])
          h02_n hw_non h01.symm (hw₁_adj 1).symm h12
          (hw₂_adj 2).symm hz_w1 hz_f0
    -- Construct `Γ ≃g octahedron 3`
    let g : Fin 3 × Fin 2 → V := fun p => match p with
      | (0, 0) => f 0 | (0, 1) => f 2
      | (1, 0) => f 1 | (1, 1) => f 3
      | (2, 0) => w₁  | (2, 1) => w₂
    have hg_inj : Function.Injective g := by
      intro p q h
      rcases p with ⟨i, r⟩; rcases q with ⟨j, s⟩
      fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;> dsimp only [g] at h <;>
        first
        | rfl
        | exact absurd h (by simp [f.injective.eq_iff])
        | exact absurd h (Ne.symm (hw₁_ne _))
        | exact absurd h (Ne.symm (hw₂_ne _))
        | exact absurd h (hw₁_ne _)
        | exact absurd h (hw₂_ne _)
        | exact absurd h hw_ne
        | exact absurd h (Ne.symm hw_ne)
    have hg_surj : Function.Surjective g := by
      intro z
      by_contra hz
      apply hno_7th z
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hz ⟨(0, 0), h.symm⟩, fun h => hz ⟨(1, 0), h.symm⟩,
        fun h => hz ⟨(0, 1), h.symm⟩, fun h => hz ⟨(1, 1), h.symm⟩,
        fun h => hz ⟨(2, 0), h.symm⟩, fun h => hz ⟨(2, 1), h.symm⟩⟩
    refine Or.inr (Or.inr (Or.inr ⟨{
      toEquiv := (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm
      map_rel_iff' := by
        intro u v
        obtain ⟨p, rfl⟩ := hg_surj u
        obtain ⟨q, rfl⟩ := hg_surj v
        have hp : (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm (g p) = p :=
          (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm_apply_apply p
        have hq : (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm (g q) = q :=
          (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm_apply_apply q
        change (octahedron 3).Adj ((Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm (g p))
          ((Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm (g q)) ↔ Γ.Adj (g p) (g q)
        rw [hp, hq]
        rcases p with ⟨i, r⟩; rcases q with ⟨j, s⟩
        fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;>
          dsimp only [g, octahedron] <;>
          first
          | exact ⟨by intro h; simp at h, fun h => (Γ.loopless.irrefl _ h).elim⟩
          | exact ⟨by intro h; simp at h, fun h => (h02_n' h).elim⟩
          | exact ⟨by intro h; simp at h, fun h => (h02_n' h.symm).elim⟩
          | exact ⟨by intro h; simp at h, fun h => (h13_n' h).elim⟩
          | exact ⟨by intro h; simp at h, fun h => (h13_n' h.symm).elim⟩
          | exact ⟨by intro h; simp at h, fun h => (hw_non h).elim⟩
          | exact ⟨by intro h; simp at h, fun h => (hw_non h.symm).elim⟩
          | exact ⟨fun _ => (hf _ _).mpr (by rw [c4_adj_iff_ne_add2]; decide), by intro _; simp⟩
          | exact ⟨fun _ => hw₁_adj _, by intro _; simp⟩
          | exact ⟨fun _ => (hw₁_adj _).symm, by intro _; simp⟩
          | exact ⟨fun _ => hw₂_adj _, by intro _; simp⟩
          | exact ⟨fun _ => (hw₂_adj _).symm, by intro _; simp⟩ }⟩))
  · -- Subcase: `W` is a clique
    push Not at hW_nonclique
    have hW_clique : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Γ.Adj w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂ hne
      exact hW_nonclique w₁ hw₁ w₂ hw₂ hne
    have hW_A : ∀ w ∈ W, ∀ i : Fin 4, ∀ u ∈ A i, False := by
      intro w hw i u hu
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hw with ⟨hw_out, hw_adj⟩
      rcases hu with ⟨hu_out, hu_miss, hu_adj⟩
      have hw_ne : ∀ k : Fin 4, w ≠ f k := fun k h => hw_out ⟨k, h.symm⟩
      have hu_ne : ∀ k : Fin 4, u ≠ f k := fun k h => hu_out ⟨k, h.symm⟩
      have hwu_ne : w ≠ u := by
        intro h; subst h; exact hu_miss (hw_adj i)
      let fi : Fin 4 → V := fun k => f (i + k)
      have hfi_eq : ∀ k, fi k = f (i + k) := fun _ => rfl
      have hfi_inj : Function.Injective fi := fun a b h => by
        have := f.injective h; exact add_left_cancel this
      have hfi_adj : ∀ a b : Fin 4, Γ.Adj (fi a) (fi b) ↔ (cycleGraph 4).Adj a b := by
        intro a b; rw [hf, c4_adj_iff_ne_add2, c4_adj_iff_ne_add2]
        constructor <;> rintro (h | h)
        · left; exact add_left_cancel (by rw [← add_assoc]; exact h)
        · right; exact add_left_cancel (by rw [← add_assoc]; exact h)
        · left; rw [h]; abel
        · right; rw [h]; abel
      have h12 : Γ.Adj (fi 1) (fi 2) := (hfi_adj 1 2).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h23 : Γ.Adj (fi 2) (fi 3) := (hfi_adj 2 3).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h01 : Γ.Adj (fi 0) (fi 1) := (hfi_adj 0 1).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h02_n : ¬ Γ.Adj (fi 0) (fi 2) := by rw [hfi_adj, c4_adj_iff_ne_add2]; decide
      have h13_n : ¬ Γ.Adj (fi 1) (fi 3) := by rw [hfi_adj, c4_adj_iff_ne_add2]; decide
      have hu1 : Γ.Adj u (fi 1) := hu_adj (i + 1) (by intro h; have h' := congrArg (· - i) h; simp at h')
      have hu2 : Γ.Adj u (fi 2) := hu_adj (i + 2) (by intro h; have h' := congrArg (· - i) h; simp at h')
      have hu3 : Γ.Adj u (fi 3) := hu_adj (i + 3) (by intro h; have h' := congrArg (· - i) h; simp at h')
      have hu0 : ¬ Γ.Adj u (fi 0) := by simpa [fi] using hu_miss
      apply hno
      by_cases hwu : Γ.Adj w u
      · exact hasFusionMinor_tripod_of_finsets {w} {fi 0} {u, fi 1} {fi 2, fi 3}
          (by simp) (by simp) (by simp) (by simp)
          (by simp [hfi_eq, hw_ne i]) (by simp [hfi_eq, hwu_ne, hw_ne (i + 1)]) (by simp [hfi_eq, hw_ne (i + 2), hw_ne (i + 3)])
          (by simp [hfi_eq, Ne.symm (hu_ne i), f.injective.eq_iff]) (by simp [hfi_eq, f.injective.eq_iff])
          (by simp [hfi_eq, Ne.symm (hu_ne (i + 2)), Ne.symm (hu_ne (i + 3)), f.injective.eq_iff])
          (conn_singleton Γ w) (conn_singleton Γ _) (conn_pair hu1) (conn_pair h23)
          ⟨w, by simp, fi 0, by simp, hw_adj _⟩
          ⟨w, by simp, u, by simp, hwu⟩
          ⟨w, by simp, fi 2, by simp, hw_adj _⟩
          ⟨fi 0, by simp, u, by simp, fun h => hu0 h.symm⟩
          ⟨fi 0, by simp, fi 2, by simp, h02_n⟩
          ⟨fi 1, by simp, fi 3, by simp, h13_n⟩
      · exact hasFusionMinor_tripod_of_finsets {fi 2} {u} {fi 0, fi 1} {fi 3, w}
          (by simp) (by simp) (by simp) (by simp)
          (by simp [hfi_eq, Ne.symm (hu_ne (i + 2))]) (by simp [hfi_eq, f.injective.eq_iff])
          (by simp [hfi_eq, f.injective.eq_iff, Ne.symm (hw_ne (i + 2))])
          (by simp [hfi_eq, hu_ne i, hu_ne (i + 1)]) (by simp [hfi_eq, hu_ne (i + 3), Ne.symm hwu_ne])
          (by simp [hfi_eq, f.injective.eq_iff, hw_ne i, hw_ne (i + 1)])
          (conn_singleton Γ _) (conn_singleton Γ u) (conn_pair h01) (conn_pair (hw_adj _).symm)
          ⟨fi 2, by simp, u, by simp, hu2.symm⟩
          ⟨fi 2, by simp, fi 1, by simp, h12.symm⟩
          ⟨fi 2, by simp, fi 3, by simp, h23⟩
          ⟨u, by simp, fi 0, by simp, hu0⟩
          ⟨u, by simp, w, by simp, fun h => hwu h.symm⟩
          ⟨fi 1, by simp, fi 3, by simp, h13_n⟩
    have hA_clique : ∀ i : Fin 4, ∀ u ∈ A i, ∀ v ∈ A i, u ≠ v → Γ.Adj u v := by
      intro i u hu v hv huv
      by_contra hunv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rcases hu with ⟨hu_out, hu_miss, hu_adj⟩
      rcases hv with ⟨hv_out, hv_miss, hv_adj⟩
      have hu_ne : ∀ k : Fin 4, u ≠ f k := fun k h => hu_out ⟨k, h.symm⟩
      have hv_ne : ∀ k : Fin 4, v ≠ f k := fun k h => hv_out ⟨k, h.symm⟩
      let fi : Fin 4 → V := fun k => f (i + k)
      have hfi_eq : ∀ k, fi k = f (i + k) := fun _ => rfl
      have hfi_inj : Function.Injective fi := fun a b h => add_left_cancel (f.injective h)
      have hfi_adj : ∀ a b : Fin 4, Γ.Adj (fi a) (fi b) ↔ (cycleGraph 4).Adj a b := by
        intro a b; rw [hf, c4_adj_iff_ne_add2, c4_adj_iff_ne_add2]
        constructor <;> rintro (h | h)
        · left; exact add_left_cancel (by rw [← add_assoc]; exact h)
        · right; exact add_left_cancel (by rw [← add_assoc]; exact h)
        · left; rw [h]; abel
        · right; rw [h]; abel
      have h01 : Γ.Adj (fi 0) (fi 1) := (hfi_adj 0 1).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h12 : Γ.Adj (fi 1) (fi 2) := (hfi_adj 1 2).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have hu2 : Γ.Adj u (fi 2) := hu_adj (i + 2) (by intro h; have h' := congrArg (· - i) h; simp at h')
      have hv2 : Γ.Adj v (fi 2) := hv_adj (i + 2) (by intro h; have h' := congrArg (· - i) h; simp at h')
      have hu0 : ¬ Γ.Adj u (fi 0) := by simpa [fi] using hu_miss
      have hv0 : ¬ Γ.Adj v (fi 0) := by simpa [fi] using hv_miss
      apply hno
      exact hasFusionMinor_tripod_of_finsets {fi 2} {u} {v} {fi 0, fi 1}
        (by simp) (by simp) (by simp) (by simp)
        (by simp [hfi_eq, Ne.symm (hu_ne (i + 2))]) (by simp [hfi_eq, Ne.symm (hv_ne (i + 2))]) (by simp [hfi_eq, f.injective.eq_iff])
        (by simp [huv]) (by simp [hfi_eq, hu_ne i, hu_ne (i + 1)]) (by simp [hfi_eq, hv_ne i, hv_ne (i + 1)])
        (conn_singleton Γ _) (conn_singleton Γ u) (conn_singleton Γ v) (conn_pair h01)
        ⟨fi 2, by simp, u, by simp, hu2.symm⟩
        ⟨fi 2, by simp, v, by simp, hv2.symm⟩
        ⟨fi 2, by simp, fi 1, by simp, h12.symm⟩
        ⟨u, by simp, v, by simp, hunv⟩
        ⟨u, by simp, fi 0, by simp, hu0⟩
        ⟨v, by simp, fi 0, by simp, hv0⟩
    have hA_disj : ∀ i j : Fin 4, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, False := by
      intro i j hij u hu v hv
      -- Rotate by `i` so `i = 0`, `d = j - i ∈ {1, 2, 3}`
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rcases hu with ⟨hu_out, hu_miss, hu_adj⟩
      rcases hv with ⟨hv_out, hv_miss, hv_adj⟩
      have hu_ne : ∀ k : Fin 4, u ≠ f k := fun k h => hu_out ⟨k, h.symm⟩
      have hv_ne : ∀ k : Fin 4, v ≠ f k := fun k h => hv_out ⟨k, h.symm⟩
      let fi : Fin 4 → V := fun k => f (i + k)
      have hfi_eq : ∀ k, fi k = f (i + k) := fun _ => rfl
      have hfi_inj : Function.Injective fi := fun a b h => add_left_cancel (f.injective h)
      have hfi_adj : ∀ a b : Fin 4, Γ.Adj (fi a) (fi b) ↔ (cycleGraph 4).Adj a b := by
        intro a b; rw [hf, c4_adj_iff_ne_add2, c4_adj_iff_ne_add2]
        constructor <;> rintro (h | h)
        · left; exact add_left_cancel (by rw [← add_assoc]; exact h)
        · right; exact add_left_cancel (by rw [← add_assoc]; exact h)
        · left; rw [h]; abel
        · right; rw [h]; abel
      have h01 : Γ.Adj (fi 0) (fi 1) := (hfi_adj 0 1).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h12 : Γ.Adj (fi 1) (fi 2) := (hfi_adj 1 2).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h23 : Γ.Adj (fi 2) (fi 3) := (hfi_adj 2 3).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h30 : Γ.Adj (fi 3) (fi 0) := (hfi_adj 3 0).mpr (by rw [c4_adj_iff_ne_add2]; decide)
      have h02_n : ¬ Γ.Adj (fi 0) (fi 2) := by rw [hfi_adj, c4_adj_iff_ne_add2]; decide
      have h13_n : ¬ Γ.Adj (fi 1) (fi 3) := by rw [hfi_adj, c4_adj_iff_ne_add2]; decide
      have hu0 : ¬ Γ.Adj u (fi 0) := by simpa [fi] using hu_miss
      have hu1 : Γ.Adj u (fi 1) := hu_adj (i + 1) (by intro h; have h' := congrArg (· - i) h; simp at h')
      have hu2 : Γ.Adj u (fi 2) := hu_adj (i + 2) (by intro h; have h' := congrArg (· - i) h; simp at h')
      have hu3 : Γ.Adj u (fi 3) := hu_adj (i + 3) (by intro h; have h' := congrArg (· - i) h; simp at h')
      have huv_ne : u ≠ v := by intro h; subst h; exact hij (by
        by_contra h'; exact hu_miss (hv_adj i h'))
      set d : Fin 4 := j - i
      have hd0 : d ≠ 0 := sub_ne_zero.mpr hij.symm
      have hj_eq : i + d = j := by simp [d]
      have hv_d : ¬ Γ.Adj v (fi d) := by dsimp only [fi]; rw [hj_eq]; exact hv_miss
      have hv_other : ∀ k : Fin 4, k ≠ d → Γ.Adj v (fi k) := fun k hk =>
        hv_adj (i + k) (by intro h; apply hk; have := congrArg (· - i) h; simpa [d] using this)
      apply hno
      have hd123 : d = 1 ∨ d = 2 ∨ d = 3 := by revert hd0; generalize d = d'; intro hd0; fin_cases d' <;> simp_all
      rcases hd123 with hd1 | hd2 | hd3
      · -- `d = 1`: `C = {fi 3}, L₁ = {fi 0}, L₂ = {u, fi 1}, L₃ = {fi 2, v}`
        have hv1 : ¬ Γ.Adj v (fi 1) := by rwa [hd1] at hv_d
        have hv2 : Γ.Adj v (fi 2) := hv_other 2 (by rw [hd1]; decide)
        exact hasFusionMinor_tripod_of_finsets {fi 3} {fi 0} {u, fi 1} {fi 2, v}
          (by simp) (by simp) (by simp) (by simp)
          (by simp [hfi_eq, f.injective.eq_iff]) (by simp [hfi_eq, Ne.symm (hu_ne (i + 3)), f.injective.eq_iff])
          (by simp [hfi_eq, f.injective.eq_iff, Ne.symm (hv_ne (i + 3))])
          (by simp [hfi_eq, Ne.symm (hu_ne i), f.injective.eq_iff]) (by simp [hfi_eq, f.injective.eq_iff, Ne.symm (hv_ne i)])
          (by simp [hfi_eq, Ne.symm (hu_ne (i + 2)), Ne.symm huv_ne, f.injective.eq_iff, hv_ne (i + 1)])
          (conn_singleton Γ _) (conn_singleton Γ _) (conn_pair hu1) (conn_pair hv2.symm)
          ⟨fi 3, by simp, fi 0, by simp, h30⟩
          ⟨fi 3, by simp, u, by simp, hu3.symm⟩
          ⟨fi 3, by simp, fi 2, by simp, h23.symm⟩
          ⟨fi 0, by simp, u, by simp, fun h => hu0 h.symm⟩
          ⟨fi 0, by simp, fi 2, by simp, h02_n⟩
          ⟨fi 1, by simp, v, by simp, fun h => hv1 h.symm⟩
      · -- `d = 2`
        have hv0 : Γ.Adj v (fi 0) := hv_other 0 (by rw [hd2]; decide)
        have hv2 : ¬ Γ.Adj v (fi 2) := by rwa [hd2] at hv_d
        have hv3 : Γ.Adj v (fi 3) := hv_other 3 (by rw [hd2]; decide)
        by_cases huv : Γ.Adj u v
        · -- `C = {u}, L₁ = {fi 2}, L₂ = {fi 0, fi 1}, L₃ = {fi 3, v}`
          exact hasFusionMinor_tripod_of_finsets {u} {fi 2} {fi 0, fi 1} {fi 3, v}
            (by simp) (by simp) (by simp) (by simp)
            (by simp [hfi_eq, hu_ne (i + 2)]) (by simp [hfi_eq, hu_ne i, hu_ne (i + 1)])
            (by simp [hfi_eq, hu_ne (i + 3), huv_ne])
            (by simp [hfi_eq, f.injective.eq_iff]) (by simp [hfi_eq, f.injective.eq_iff, Ne.symm (hv_ne (i + 2))])
            (by simp [hfi_eq, f.injective.eq_iff, hv_ne i, hv_ne (i + 1)])
            (conn_singleton Γ u) (conn_singleton Γ _) (conn_pair h01) (conn_pair hv3.symm)
            ⟨u, by simp, fi 2, by simp, hu2⟩
            ⟨u, by simp, fi 1, by simp, hu1⟩
            ⟨u, by simp, v, by simp, huv⟩
            ⟨fi 2, by simp, fi 0, by simp, fun h => h02_n h.symm⟩
            ⟨fi 2, by simp, v, by simp, fun h => hv2 h.symm⟩
            ⟨fi 1, by simp, fi 3, by simp, h13_n⟩
        · -- `C = {fi 0}, L₁ = {v}, L₂ = {fi 1, u}, L₃ = {fi 3, fi 2}`
          exact hasFusionMinor_tripod_of_finsets {fi 0} {v} {fi 1, u} {fi 3, fi 2}
            (by simp) (by simp) (by simp) (by simp)
            (by simp [hfi_eq, Ne.symm (hv_ne i)]) (by simp [hfi_eq, f.injective.eq_iff, Ne.symm (hu_ne i)]) (by simp [hfi_eq, f.injective.eq_iff])
            (by simp [hfi_eq, hv_ne (i + 1), Ne.symm huv_ne]) (by simp [hfi_eq, hv_ne (i + 3), hv_ne (i + 2)])
            (by simp [hfi_eq, f.injective.eq_iff, Ne.symm (hu_ne (i + 3)), Ne.symm (hu_ne (i + 2))])
            (conn_singleton Γ _) (conn_singleton Γ v) (conn_pair hu1.symm) (conn_pair h23.symm)
            ⟨fi 0, by simp, v, by simp, hv0.symm⟩
            ⟨fi 0, by simp, fi 1, by simp, h01⟩
            ⟨fi 0, by simp, fi 3, by simp, h30.symm⟩
            ⟨v, by simp, u, by simp, fun h => huv h.symm⟩
            ⟨v, by simp, fi 2, by simp, hv2⟩
            ⟨fi 1, by simp, fi 3, by simp, h13_n⟩
      · -- `d = 3`: symmetric to `d = 1` (`C = {fi 1}, L₁ = {fi 0}, L₂ = {u, fi 3}, L₃ = {fi 2, v}`)
        have hv2 : Γ.Adj v (fi 2) := hv_other 2 (by rw [hd3]; decide)
        have hv3 : ¬ Γ.Adj v (fi 3) := by rwa [hd3] at hv_d
        exact hasFusionMinor_tripod_of_finsets {fi 1} {fi 0} {u, fi 3} {fi 2, v}
          (by simp) (by simp) (by simp) (by simp)
          (by simp [hfi_eq, f.injective.eq_iff]) (by simp [hfi_eq, Ne.symm (hu_ne (i + 1)), f.injective.eq_iff])
          (by simp [hfi_eq, f.injective.eq_iff, Ne.symm (hv_ne (i + 1))])
          (by simp [hfi_eq, Ne.symm (hu_ne i), f.injective.eq_iff]) (by simp [hfi_eq, f.injective.eq_iff, Ne.symm (hv_ne i)])
          (by simp [hfi_eq, Ne.symm (hu_ne (i + 2)), Ne.symm huv_ne, f.injective.eq_iff, hv_ne (i + 3)])
          (conn_singleton Γ _) (conn_singleton Γ _) (conn_pair hu3) (conn_pair hv2.symm)
          ⟨fi 1, by simp, fi 0, by simp, h01.symm⟩
          ⟨fi 1, by simp, u, by simp, hu1.symm⟩
          ⟨fi 1, by simp, fi 2, by simp, h12⟩
          ⟨fi 0, by simp, u, by simp, fun h => hu0 h.symm⟩
          ⟨fi 0, by simp, fi 2, by simp, h02_n⟩
          ⟨fi 3, by simp, v, by simp, fun h => hv3 h.symm⟩
    -- Now classify into C_4, K_m ∨ C_4, or \overline{K_2 ⊔ K_{1,m}}
    by_cases hW_ne : W.Nonempty
    · -- Class (C): `K_m ∨ C_4` with `m = W.card ≥ 1`
      have hm1 : 1 ≤ W.card := Finset.card_pos.mpr hW_ne
      let eW := Fintype.equivFinOfCardEq (Fintype.card_coe W)
      have hV_W : ∀ z : V, z ∉ Set.range f → z ∈ W := by
        intro z hz
        rcases hpart z hz with h | ⟨i, hi⟩
        · exact h
        · obtain ⟨w, hw⟩ := hW_ne; exact (hW_A w hw i z hi).elim
      let φ : Fin 4 ⊕ Fin W.card → V := fun x => match x with
        | .inl i => f i
        | .inr k => (eW.symm k).1
      have hφ_inj : Function.Injective φ := by
        intro x y h
        rcases x with i | k <;> rcases y with j | l
        · exact congrArg Sum.inl (f.injective h)
        · exfalso; have := (Finset.mem_filter.mp (eW.symm l).2).2.1; exact this ⟨i, h⟩
        · exfalso; have := (Finset.mem_filter.mp (eW.symm k).2).2.1; exact this ⟨j, h.symm⟩
        · exact congrArg Sum.inr (eW.symm.injective (Subtype.ext h))
      have hφ_surj : Function.Surjective φ := by
        intro z
        by_cases hz : z ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hz; exact ⟨.inl i, rfl⟩
        · have hzW := hV_W z hz
          refine ⟨.inr (eW ⟨z, hzW⟩), ?_⟩
          simp [φ]
      refine Or.inr (Or.inl ⟨W.card, hm1, ⟨{
        toEquiv := (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
        map_rel_iff' := by
          intro u v
          obtain ⟨x, rfl⟩ := hφ_surj u
          obtain ⟨y, rfl⟩ := hφ_surj v
          have hx : (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm (φ x) = x :=
            (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm_apply_apply x
          have hy : (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm (φ y) = y :=
            (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm_apply_apply y
          change (kmJoinC4 W.card).Adj ((Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm (φ x))
            ((Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm (φ y)) ↔ Γ.Adj (φ x) (φ y)
          rw [hx, hy]
          rcases x with i | k <;> rcases y with j | l
          · exact (hf i j).symm
          · have hl := (Finset.mem_filter.mp (eW.symm l).2).2.2 i
            simpa [φ, kmJoinC4] using hl.symm
          · have hk := (Finset.mem_filter.mp (eW.symm k).2).2.2 j
            simpa [φ, kmJoinC4] using hk
          · constructor
            · intro hkl
              have hne : (eW.symm k).1 ≠ (eW.symm l).1 := fun h =>
                hkl (eW.symm.injective (Subtype.ext h))
              exact hW_clique _ (eW.symm k).2 _ (eW.symm l).2 hne
            · intro hadj hkl
              subst hkl; exact Γ.loopless.irrefl _ hadj }⟩⟩)
    · -- `W = ∅`
      have hW_empty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW_ne
      by_cases hA_ne : ∃ i : Fin 4, (A i).Nonempty
      · -- Class (D): `\overline{K_2 ⊔ K_{1,m}}` with `m = (A i).card + 1 ≥ 2`
        obtain ⟨i, hi_ne⟩ := hA_ne
        let m := (A i).card + 1
        have hm2 : 2 ≤ m := by have := Finset.card_pos.mpr hi_ne; omega
        let eA := Fintype.equivFinOfCardEq (Fintype.card_coe (A i))
        have hV_A : ∀ z : V, z ∉ Set.range f → z ∈ A i := by
          intro z hz
          rcases hpart z hz with h | ⟨j, hj⟩
          · rw [hW_empty] at h; simp at h
          · by_cases hij : i = j
            · subst hij; exact hj
            · exact (hA_disj i j hij (Classical.choose hi_ne) (Classical.choose_spec hi_ne) z hj).elim
        let fi : Fin 4 → V := fun k => f (i + k)
        have hfi_inj : Function.Injective fi := fun a b h => add_left_cancel (f.injective h)
        have hfi_adj : ∀ a b : Fin 4, Γ.Adj (fi a) (fi b) ↔ (cycleGraph 4).Adj a b := by
          intro a b; rw [hf, c4_adj_iff_ne_add2, c4_adj_iff_ne_add2]
          constructor <;> rintro (h | h)
          · left; exact add_left_cancel (by rw [← add_assoc]; exact h)
          · right; exact add_left_cancel (by rw [← add_assoc]; exact h)
          · left; rw [h]; abel
          · right; rw [h]; abel
        let ψ : Fin 2 ⊕ Fin (m + 1) → V := fun x => match x with
          | .inl 0 => fi 1
          | .inl 1 => fi 3
          | .inr ⟨0, _⟩ => fi 0
          | .inr ⟨1, _⟩ => fi 2
          | .inr ⟨k + 2, hk⟩ => (eA.symm ⟨k, by omega⟩).1
        have hψ_inj : Function.Injective ψ := by
          intro x y h
          rcases x with a | ⟨kx, hkx⟩ <;> rcases y with b | ⟨ky, hky⟩
          · fin_cases a <;> fin_cases b <;> simp [ψ] at h ⊢
            · exact absurd (hfi_inj h) (by decide)
            · exact absurd (hfi_inj h) (by decide)
          · exfalso
            rcases ky with _ | _ | k
            · fin_cases a <;> simp [ψ] at h <;> exact absurd (hfi_inj h) (by decide)
            · fin_cases a <;> simp [ψ] at h <;> exact absurd (hfi_inj h) (by decide)
            · have := (Finset.mem_filter.mp (eA.symm ⟨k, by omega⟩).2).2.1
              fin_cases a <;> simp only [ψ, fi] at h
              · exact this ⟨i + 1, h⟩
              · exact this ⟨i + 3, h⟩
          · exfalso
            rcases kx with _ | _ | k
            · fin_cases b <;> simp [ψ] at h <;> exact absurd (hfi_inj h) (by decide)
            · fin_cases b <;> simp [ψ] at h <;> exact absurd (hfi_inj h) (by decide)
            · have := (Finset.mem_filter.mp (eA.symm ⟨k, by omega⟩).2).2.1
              fin_cases b <;> simp only [ψ, fi] at h
              · exact this ⟨i + 1, h.symm⟩
              · exact this ⟨i + 3, h.symm⟩
          · rcases kx with _ | _ | kx <;> rcases ky with _ | _ | ky
            · rfl
            · simp [ψ] at h; exact absurd (hfi_inj h) (by decide)
            · exfalso; exact (Finset.mem_filter.mp (eA.symm ⟨ky, by omega⟩).2).2.1 ⟨_, h⟩
            · simp [ψ] at h; exact absurd (hfi_inj h) (by decide)
            · rfl
            · exfalso; exact (Finset.mem_filter.mp (eA.symm ⟨ky, by omega⟩).2).2.1 ⟨_, h⟩
            · exfalso; exact (Finset.mem_filter.mp (eA.symm ⟨kx, by omega⟩).2).2.1 ⟨_, h.symm⟩
            · exfalso; exact (Finset.mem_filter.mp (eA.symm ⟨kx, by omega⟩).2).2.1 ⟨_, h.symm⟩
            · have hsub : (⟨kx, by omega⟩ : Fin (A i).card) = ⟨ky, by omega⟩ :=
                eA.symm.injective (Subtype.ext h)
              have hk_eq : kx = ky := congrArg Fin.val hsub
              subst hk_eq; rfl
        have hψ_surj : Function.Surjective ψ := by
          intro z
          by_cases hz : z ∈ Set.range f
          · obtain ⟨k, rfl⟩ := hz
            have hk_eq : k = i + (k - i) := by abel
            rw [hk_eq]
            have hd : k - i = 0 ∨ k - i = 1 ∨ k - i = 2 ∨ k - i = 3 := by
              generalize k - i = d; fin_cases d <;> simp
            rcases hd with hd | hd | hd | hd <;> rw [hd]
            · exact ⟨.inr ⟨0, by omega⟩, rfl⟩
            · exact ⟨.inl 0, rfl⟩
            · exact ⟨.inr ⟨1, by omega⟩, rfl⟩
            · exact ⟨.inl 1, rfl⟩
          · have hzA := hV_A z hz
            let idx := eA ⟨z, hzA⟩
            refine ⟨.inr ⟨idx.val + 2, by omega⟩, ?_⟩
            simp [ψ, idx]
        refine Or.inr (Or.inr (Or.inl ⟨m, hm2, ⟨{
          toEquiv := (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm
          map_rel_iff' := by
            intro u v
            obtain ⟨x, rfl⟩ := hψ_surj u
            obtain ⟨y, rfl⟩ := hψ_surj v
            have hx : (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm (ψ x) = x :=
              (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm_apply_apply x
            have hy : (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm (ψ y) = y :=
              (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm_apply_apply y
            change (compK2DisjK1m m).Adj ((Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm (ψ x))
              ((Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm (ψ y)) ↔ Γ.Adj (ψ x) (ψ y)
            rw [hx, hy]
            -- Verify adjacency equivalence by cases on `x, y`
            have h01 : Γ.Adj (fi 0) (fi 1) := (hfi_adj 0 1).mpr (by rw [c4_adj_iff_ne_add2]; decide)
            have h12 : Γ.Adj (fi 1) (fi 2) := (hfi_adj 1 2).mpr (by rw [c4_adj_iff_ne_add2]; decide)
            have h23 : Γ.Adj (fi 2) (fi 3) := (hfi_adj 2 3).mpr (by rw [c4_adj_iff_ne_add2]; decide)
            have h30 : Γ.Adj (fi 3) (fi 0) := (hfi_adj 3 0).mpr (by rw [c4_adj_iff_ne_add2]; decide)
            have h02_n : ¬ Γ.Adj (fi 0) (fi 2) := by rw [hfi_adj, c4_adj_iff_ne_add2]; decide
            have h13_n : ¬ Γ.Adj (fi 1) (fi 3) := by rw [hfi_adj, c4_adj_iff_ne_add2]; decide
            rcases x with a | ⟨kx, hkx⟩ <;> rcases y with b | ⟨ky, hky⟩
            · fin_cases a <;> fin_cases b
              · simp [ψ, compK2DisjK1m, Γ.loopless.irrefl]
              · exact ⟨fun h => (h.2 (Or.inl ⟨rfl, rfl⟩)).elim, fun h => (h13_n h).elim⟩
              · exact ⟨fun h => (h.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim, fun h => (h13_n h.symm).elim⟩
              · simp [ψ, compK2DisjK1m, Γ.loopless.irrefl]
            · rcases ky with _ | _ | k <;> fin_cases a
              · exact ⟨fun _ => h01.symm, fun _ => ⟨by simp, by simp⟩⟩
              · exact ⟨fun _ => h30, fun _ => ⟨by simp, by simp⟩⟩
              · exact ⟨fun _ => h12, fun _ => ⟨by simp, by simp⟩⟩
              · exact ⟨fun _ => h23.symm, fun _ => ⟨by simp, by simp⟩⟩
              · have hadj := (Finset.mem_filter.mp (eA.symm ⟨k, by omega⟩).2).2.2.2 (i + 1)
                  (by intro h; have h' := congrArg (· - i) h; simp at h')
                exact ⟨fun _ => hadj.symm, fun _ => ⟨by simp, by simp⟩⟩
              · have hadj := (Finset.mem_filter.mp (eA.symm ⟨k, by omega⟩).2).2.2.2 (i + 3)
                  (by intro h; have h' := congrArg (· - i) h; simp at h')
                exact ⟨fun _ => hadj.symm, fun _ => ⟨by simp, by simp⟩⟩
            · rcases kx with _ | _ | k <;> fin_cases b
              · exact ⟨fun _ => h01, fun _ => ⟨by simp, by simp⟩⟩
              · exact ⟨fun _ => h30.symm, fun _ => ⟨by simp, by simp⟩⟩
              · exact ⟨fun _ => h12.symm, fun _ => ⟨by simp, by simp⟩⟩
              · exact ⟨fun _ => h23, fun _ => ⟨by simp, by simp⟩⟩
              · have hadj := (Finset.mem_filter.mp (eA.symm ⟨k, by omega⟩).2).2.2.2 (i + 1)
                  (by intro h; have h' := congrArg (· - i) h; simp at h')
                exact ⟨fun _ => hadj, fun _ => ⟨by simp, by simp⟩⟩
              · have hadj := (Finset.mem_filter.mp (eA.symm ⟨k, by omega⟩).2).2.2.2 (i + 3)
                  (by intro h; have h' := congrArg (· - i) h; simp at h')
                exact ⟨fun _ => hadj, fun _ => ⟨by simp, by simp⟩⟩
            · rcases kx with _ | _ | kx <;> rcases ky with _ | _ | ky
              · simp [ψ, compK2DisjK1m, Γ.loopless.irrefl]
              · exact ⟨fun h => (h.2 (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨1,
                    by intro h1; have := congrArg Fin.val h1; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at this,
                    rfl⟩⟩)))).elim,
                  fun h => (h02_n h).elim⟩
              · have hmiss := (Finset.mem_filter.mp (eA.symm ⟨ky, by omega⟩).2).2.2.1
                exact ⟨fun h => (h.2 (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨⟨ky + 2, by omega⟩,
                    by intro h1; have := congrArg Fin.val h1; simp at this, rfl⟩⟩)))).elim,
                  fun h => (hmiss (by dsimp only [ψ, fi] at h; rw [add_zero] at h; exact h.symm)).elim⟩
              · exact ⟨fun h => (h.2 (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨1,
                    by intro h1; have := congrArg Fin.val h1; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at this,
                    rfl⟩⟩)))).elim,
                  fun h => (h02_n h.symm).elim⟩
              · simp [ψ, compK2DisjK1m, Γ.loopless.irrefl]
              · have hadj := (Finset.mem_filter.mp (eA.symm ⟨ky, by omega⟩).2).2.2.2 (i + 2)
                  (by intro h; have h' := congrArg (· - i) h; simp at h')
                exact ⟨fun _ => hadj.symm, fun _ => ⟨by
                    intro h; injection h with h'; have := congrArg Fin.val h'
                    simp at this,
                  by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
                    [injection h; injection h;
                     (injection h with h'; have := congrArg Fin.val h'; simp at this);
                     (injection h with h'; have := congrArg Fin.val h'; simp at this)]⟩⟩
              · have hmiss := (Finset.mem_filter.mp (eA.symm ⟨kx, by omega⟩).2).2.2.1
                exact ⟨fun h => (h.2 (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨⟨kx + 2, by omega⟩,
                    by intro h1; have := congrArg Fin.val h1; simp at this, rfl⟩⟩)))).elim,
                  fun h => (hmiss (by dsimp only [ψ, fi] at h; rw [add_zero] at h; exact h)).elim⟩
              · have hadj := (Finset.mem_filter.mp (eA.symm ⟨kx, by omega⟩).2).2.2.2 (i + 2)
                  (by intro h; have h' := congrArg (· - i) h; simp at h')
                exact ⟨fun _ => hadj, fun _ => ⟨by
                    intro h; injection h with h'; have := congrArg Fin.val h'
                    simp at this,
                  by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
                    [injection h; injection h;
                     (injection h with h'; have := congrArg Fin.val h'; simp at this);
                     (injection h with h'; have := congrArg Fin.val h'; simp at this)]⟩⟩
              · constructor
                · intro ⟨hne, _⟩
                  have hne' : (eA.symm ⟨kx, by omega⟩).1 ≠ (eA.symm ⟨ky, by omega⟩).1 := fun h =>
                    hne (by
                      have hsub : (⟨kx, by omega⟩ : Fin (A i).card) = ⟨ky, by omega⟩ :=
                        eA.symm.injective (Subtype.ext h)
                      have hk_eq := congrArg Fin.val hsub
                      simp at hk_eq; simp [hk_eq])
                  exact hA_clique i _ (eA.symm ⟨kx, by omega⟩).2 _ (eA.symm ⟨ky, by omega⟩).2 hne'
                · intro hadj
                  refine ⟨fun h => Γ.loopless.irrefl _ (by rw [h] at hadj; exact hadj), ?_⟩
                  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                  · injection h
                  · injection h
                  · injection h with h'; have := congrArg Fin.val h'; simp at this
                  · injection h with h'; have := congrArg Fin.val h'; simp at this }⟩⟩))
      · -- Class (B): `Γ ≃g cycleGraph 4`
        have hsurj : Function.Surjective f := by
          intro z
          by_contra hz
          rcases hpart z hz with h | ⟨i, hi⟩
          · rw [hW_empty] at h; simp at h
          · exact hA_ne ⟨i, ⟨z, hi⟩⟩
        refine Or.inl ⟨4, le_rfl, ⟨{
          toEquiv := (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm
          map_rel_iff' := by
            intro u v
            obtain ⟨i, rfl⟩ := hsurj u
            obtain ⟨j, rfl⟩ := hsurj v
            have hi : (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm (f i) = i :=
              (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm_apply_apply i
            have hj : (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm (f j) = j :=
              (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm_apply_apply j
            change (cycleGraph 4).Adj ((Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm (f i))
              ((Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm (f j)) ↔ Γ.Adj (f i) (f j)
            rw [hi, hj]
            exact (hf i j).symm }⟩⟩

end CaseC4
