import PaperLib.Topology.Constructions.Sym.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Ring.Real

open Topology Filter
open _root_.Sym

namespace SymClosedMapDiscovery

section Reflection

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {n : ℕ}

/-- All-degree reflection of closed maps: if `Sym.map f` is closed in positive degree `n + 1`,
then `f` is closed. -/
theorem isClosedMap_of_isClosedMap_symMap_succ {f : α → β}
    (hf : IsClosedMap (Sym.map f : Sym α (n + 1) → Sym β (n + 1))) : IsClosedMap f := by
  intro C hC
  let W : Set (Sym α (n + 1)) := {s | ∀ a ∈ s, a ∈ C}
  have hW : IsClosed W := by
    rw [← isQuotientMap_ofFn.isCoinducing.isClosed_preimage]
    have hpre : (ofFn : (Fin (n + 1) → α) → Sym α (n + 1)) ⁻¹' W =
        Set.pi Set.univ (fun _ : Fin (n + 1) ↦ C) := by
      ext g
      simp only [W, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hg i
        exact hg (g i) (mem_ofFn.mpr ⟨i, rfl⟩)
      · intro hg a ha
        obtain ⟨i, rfl⟩ := mem_ofFn.mp ha
        exact hg i
    rw [hpre]
    exact isClosed_set_pi fun _ _ ↦ hC
  have hpre_img : (Sym.replicate (n + 1) : β → Sym β (n + 1)) ⁻¹' (Sym.map f '' W) = f '' C := by
    ext b
    simp only [W, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, hfb⟩
      obtain ⟨a, ha⟩ := Sym.exists_mem s
      have hfa : f a ∈ Sym.replicate (n + 1) b := hfb ▸ Sym.mem_map.mpr ⟨a, ha, rfl⟩
      exact ⟨a, hs a ha, (Sym.mem_replicate.mp hfa).2⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Sym.replicate (n + 1) a,
        fun x hx ↦ (Sym.mem_replicate.mp hx).2 ▸ ha, PaperLib.Sym.map_replicate f (n + 1) a⟩
  rw [← hpre_img]
  exact (hf W hW).preimage PaperLib.Sym.continuous_replicate

/-- All-degree reflection of quotient maps: if `Sym.map f` is a quotient map in positive degree
`n + 1`, then `f` is a quotient map. -/
theorem isQuotientMap_of_isQuotientMap_symMap_succ {f : α → β}
    (hf : Topology.IsQuotientMap (Sym.map f : Sym α (n + 1) → Sym β (n + 1))) :
    Topology.IsQuotientMap f := by
  refine ⟨?_, ?_⟩
  · rw [Topology.isCoinducing_iff]
    intro U
    constructor
    · intro hU
      let V : Set (Sym β (n + 1)) := {t | ∀ b ∈ t, b ∈ U}
      have hpreV : (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ⁻¹' V =
          {s | ∀ a ∈ s, a ∈ f ⁻¹' U} := by
        ext s
        simp [V]
      have hV_open : IsOpen V := by
        rw [← hf.isOpen_preimage, hpreV]
        exact isOpen_setOf_forall_mem hU
      have hrepV : (Sym.replicate (n + 1) : β → Sym β (n + 1)) ⁻¹' V = U := by
        ext b
        simp [V]
      rw [← hrepV]
      exact hV_open.preimage PaperLib.Sym.continuous_replicate
    · intro hU
      exact hU.preimage (PaperLib.Sym.continuous_map_succ_iff.mp hf.continuous)
  · intro b
    obtain ⟨s, hs⟩ := hf.surjective (Sym.replicate (n + 1) b)
    obtain ⟨a, ha⟩ := Sym.exists_mem s
    have hfa : f a ∈ Sym.replicate (n + 1) b := hs ▸ Sym.mem_map.mpr ⟨a, ha, rfl⟩
    exact ⟨a, (Sym.mem_replicate.mp hfa).2⟩

end Reflection

section DiscreteRange

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- If `f` is a closed map with discrete range, then `Sym.map f` is a closed map in every degree
`m : ℕ`. -/
theorem isClosedMap_symMap_of_discreteTopology_range {f : α → β}
    (hf_closed : IsClosedMap f) (_hdisc : DiscreteTopology (Set.range f)) (m : ℕ) :
    IsClosedMap (Sym.map f : Sym α m → Sym β m) := by
  let ι : Set.range f → β := Subtype.val
  have hι_emb : Topology.IsClosedEmbedding ι := by
    refine ⟨Topology.IsEmbedding.subtypeVal, ?_⟩
    have hrg : Set.range ι = f '' Set.univ := by
      ext y
      simp [ι]
    rw [hrg]
    exact hf_closed Set.univ isClosed_univ
  have hι_sym : IsClosedMap (Sym.map ι : Sym (Set.range f) m → Sym β m) :=
    (PaperLib.Sym.isClosedEmbedding_map hι_emb).isClosedMap
  have hdisc_sym : DiscreteTopology (Sym (Set.range f) m) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro s
    rw [← isQuotientMap_ofFn.isOpen_preimage]
    exact isOpen_discrete _
  have hcomp : (Sym.map f : Sym α m → Sym β m) =
      Sym.map ι ∘ Sym.map (Set.rangeFactorization f) := by
    funext s
    rw [Function.comp_apply, Sym.map_map]
    rfl
  rw [hcomp]
  intro C _
  rw [Set.image_comp]
  exact hι_sym _ (isClosed_discrete _)

end DiscreteRange

section CollapseLemma

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- General fiber countable-compactness obstruction (without `LindelofSpace` or first-countability):
If `Sym.map f` is closed in degree `n + 2`, `X` and `Y` are `T₁`, and `f (a k) → y₀` with
`f (a k) ≠ y₀`, then **no** fiber `f ⁻¹' {y_star}` (even over an isolated point `y_star ≠ y₀`)
can contain an infinite closed discrete sequence `x`. -/
theorem not_isClosedMap_symMap_succ_succ_of_infinite_closed_discrete_fiber
    [T1Space X] [T1Space Y] {f : X → Y} {n : ℕ}
    (hf_closed : IsClosedMap (Sym.map f : Sym X (n + 2) → Sym Y (n + 2)))
    {y₀ : Y} {a : ℕ → X} (ha_tend : Tendsto (fun k ↦ f (a k)) atTop (𝓝 y₀))
    (ha_ne : ∀ k, f (a k) ≠ y₀)
    {y_star : Y} {x : ℕ → X} (hx_inj : Function.Injective x)
    (hx_fib : ∀ k, f (x k) = y_star)
    (hx_closed : IsClosed (Set.range x))
    (hx_disc : DiscreteTopology (Set.range x)) : False := by
  have h_ev : ∀ᶠ k in atTop, f (a k) ≠ y_star := by
    by_cases h_eq : y_star = y₀
    · exact Filter.Eventually.of_forall (h_eq ▸ ha_ne)
    · exact ha_tend (isOpen_compl_singleton.mem_nhds (Ne.symm h_eq))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h_ev
  let a' : ℕ → X := fun k ↦ a (k + K)
  have ha'_tend : Tendsto (fun k ↦ f (a' k)) atTop (𝓝 y₀) :=
    ha_tend.comp (tendsto_add_atTop_nat K)
  have ha'_ne_y₀ : ∀ k, f (a' k) ≠ y₀ := fun k ↦ ha_ne (k + K)
  have ha'_ne_star : ∀ k, f (a' k) ≠ y_star := fun k ↦ hK (k + K) (Nat.le_add_left K k)
  let p : ℕ → Sym X (n + 2) := fun k ↦ Sym.cons (x k) (Sym.replicate (n + 1) (a' k))
  let F : Set (Sym X (n + 2)) := Set.range p
  have hF_closed : IsClosed F := by
    rw [← isQuotientMap_ofFn.isCoinducing.isClosed_preimage]
    let A : Fin (n + 2) → Set (Fin (n + 2) → X) :=
      fun i ↦ {g | ∃ k : ℕ, g i = x k ∧ ∀ j ≠ i, g j = a' k}
    have hpre : (ofFn : (Fin (n + 2) → X) → Sym X (n + 2)) ⁻¹' F = ⋃ i : Fin (n + 2), A i := by
      ext g
      simp only [F, p, Set.mem_preimage, Set.mem_range, Set.mem_iUnion, A, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk⟩
        have hcons : ofFn g = ofFn (Fin.cons (x k) (fun _ : Fin (n + 1) ↦ a' k)) := by
          rw [← hk, ofFn_cons, PaperLib.Sym.replicate_eq_ofFn]
        obtain ⟨σ, hσ⟩ := ofFn_eq_ofFn_iff.mp hcons
        refine ⟨σ 0, k, ?_, fun j hj ↦ ?_⟩
        · have h0 := congrArg (fun φ : Fin (n + 2) → X ↦ φ 0) hσ
          simpa [Function.comp_apply] using h0
        · have hj0 : σ.symm j ≠ 0 := fun h ↦ hj (by simpa using congrArg σ h)
          have hval := congrArg (fun φ : Fin (n + 2) → X ↦ φ (σ.symm j)) hσ
          obtain ⟨m, hm⟩ := Fin.eq_succ_of_ne_zero hj0
          have hcons_ne : (Fin.cons (x k) (fun _ : Fin (n + 1) ↦ a' k) : Fin (n + 2) → X) (σ.symm j) =
              a' k := by
            rw [hm, Fin.cons_succ]
          simpa [Function.comp_apply, hcons_ne] using hval
      · rintro ⟨i, k, hi, hj⟩
        refine ⟨k, ?_⟩
        rw [PaperLib.Sym.replicate_eq_ofFn, ← ofFn_cons]
        apply ofFn_eq_ofFn_iff.mpr
        refine ⟨Equiv.swap i 0, ?_⟩
        funext j
        simp only [Function.comp_apply]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · have hsw : Equiv.swap i 0 j ≠ 0 := by
            intro h0
            exact hji (by simpa using congrArg (Equiv.swap i 0) h0)
          obtain ⟨m, hm⟩ := Fin.eq_succ_of_ne_zero hsw
          rw [hm, Fin.cons_succ, hj j hji]
    rw [hpre]
    refine isClosed_iUnion_of_finite fun i ↦ isOpen_compl_iff.mp ?_
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    by_cases hgi : g i ∈ Set.range x
    · obtain ⟨k₀, hk₀⟩ := hgi
      have hnot : ¬ ∀ j ≠ i, g j = a' k₀ := fun h ↦ hg ⟨k₀, hk₀.symm, h⟩
      push Not at hnot
      obtain ⟨j₀, hj₀_ne, hj₀_val⟩ := hnot
      have hopen_pt : IsOpen ({(⟨x k₀, ⟨k₀, rfl⟩⟩ : Set.range x)} : Set (Set.range x)) :=
        isOpen_discrete _
      rw [isOpen_induced_iff] at hopen_pt
      obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := hopen_pt
      have hgi_U₀ : g i ∈ U₀ := by
        have hmem : (⟨x k₀, ⟨k₀, rfl⟩⟩ : Set.range x) ∈ Subtype.val ⁻¹' U₀ := by
          rw [hU₀_eq]
          rfl
        simpa [hk₀] using hmem
      refine ⟨{h : Fin (n + 2) → X | h i ∈ U₀ ∧ h j₀ ∈ ({a' k₀}ᶜ : Set X)}, ?_, ?_, hgi_U₀, hj₀_val⟩
      · intro h ⟨hh_i, hh_j⟩ ⟨k, hk_i, hk_j⟩
        have hmem : (⟨x k, ⟨k, rfl⟩⟩ : Set.range x) ∈ Subtype.val ⁻¹' U₀ := by
          simpa [← hk_i] using hh_i
        rw [hU₀_eq] at hmem
        simp only [Set.mem_singleton_iff] at hmem
        have hk_eq : k = k₀ := hx_inj (congrArg Subtype.val hmem)
        exact hh_j (hk_eq ▸ hk_j j₀ hj₀_ne)
      · exact (hU₀_open.preimage (continuous_apply i)).inter
          (isOpen_compl_singleton.preimage (continuous_apply j₀))
    · refine ⟨{h : Fin (n + 2) → X | h i ∈ (Set.range x)ᶜ}, ?_, ?_, hgi⟩
      · intro h hh ⟨k, hk, _⟩
        exact hh ⟨k, hk.symm⟩
      · exact hx_closed.isOpen_compl.preimage (continuous_apply i)
  have hImg_closed : IsClosed (Sym.map f '' F) := hf_closed F hF_closed
  let target : Sym Y (n + 2) := Sym.cons y_star (Sym.replicate (n + 1) y₀)
  have htarget_mem : target ∈ Sym.map f '' F := by
    have h_tend : Tendsto (fun k ↦ Sym.map f (p k)) atTop (𝓝 target) := by
      have hmap_p : (fun k ↦ Sym.map f (p k)) =
          fun k ↦ Sym.cons y_star (Sym.replicate (n + 1) (f (a' k))) := by
        funext k
        simp [p, Sym.map_cons, PaperLib.Sym.map_replicate, hx_fib k]
      rw [hmap_p]
      have hcons_cont : Continuous (Sym.cons y_star : Sym Y (n + 1) → Sym Y (n + 2)) :=
        (isClosedEmbedding_cons y_star).continuous
      exact (hcons_cont.tendsto _).comp ((PaperLib.Sym.continuous_replicate.tendsto y₀).comp ha'_tend)
    exact hImg_closed.mem_of_tendsto h_tend
      (Filter.Eventually.of_forall fun k ↦ ⟨p k, ⟨k, rfl⟩, rfl⟩)
  obtain ⟨_, ⟨k, rfl⟩, hk_eq⟩ := htarget_mem
  have hmap_k : Sym.map f (p k) = Sym.cons y_star (Sym.replicate (n + 1) (f (a' k))) := by
    simp [p, Sym.map_cons, PaperLib.Sym.map_replicate, hx_fib k]
  rw [hmap_k] at hk_eq
  by_cases h_eq : y_star = y₀
  · have hmem : f (a' k) ∈ target :=
      hk_eq ▸ Sym.mem_cons_of_mem (Sym.mem_replicate.mpr ⟨n.succ_ne_zero, rfl⟩)
    rcases Sym.mem_cons.mp hmem with h1 | h2
    · exact ha'_ne_star k h1
    · exact ha'_ne_y₀ k (Sym.mem_replicate.mp h2).2
  · have hmem : y₀ ∈ Sym.cons y_star (Sym.replicate (n + 1) (f (a' k))) :=
      hk_eq.symm ▸ Sym.mem_cons_of_mem (Sym.mem_replicate.mpr ⟨n.succ_ne_zero, rfl⟩)
    rcases Sym.mem_cons.mp hmem with h1 | h2
    · exact h_eq h1.symm
    · exact ha'_ne_y₀ k (Sym.mem_replicate.mp h2).2.symm

end CollapseLemma

section MainCharacterization

/-- In a first-countable space that is not discrete, there exists a point `z₀` and a sequence
`z k → z₀` with `z k ≠ z₀` for all `k`. -/
private theorem exists_seq_tendsto_ne_of_not_discreteTopology {Z : Type*} [TopologicalSpace Z]
    [FirstCountableTopology Z] (hnd : ¬ DiscreteTopology Z) :
    ∃ (z₀ : Z) (z : ℕ → Z), Tendsto z atTop (𝓝 z₀) ∧ ∀ k, z k ≠ z₀ := by
  have h_not_open : ∃ z₀ : Z, ¬ IsOpen ({z₀} : Set Z) := by
    by_contra! h
    exact hnd (discreteTopology_iff_isOpen_singleton.mpr h)
  obtain ⟨z₀, hz₀⟩ := h_not_open
  have h_acc : z₀ ∈ closure ({z₀}ᶜ : Set Z) := by
    rw [mem_closure_iff]
    intro U hU hzU
    by_contra! h_disj
    have hU_eq : U = {z₀} := by
      ext x
      constructor
      · intro hx
        by_contra hx_ne
        have : x ∈ (∅ : Set Z) := h_disj ▸ ⟨hx, hx_ne⟩
        exact this
      · rintro rfl
        exact hzU
    exact hz₀ (hU_eq ▸ hU)
  have : (𝓝[{z₀}ᶜ] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h_acc
  obtain ⟨z, hz_tend⟩ := exists_seq_tendsto (𝓝[{z₀}ᶜ] z₀)
  obtain ⟨hz_1, hz_2⟩ := tendsto_nhdsWithin_iff.mp hz_tend
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hz_2
  refine ⟨z₀, fun k ↦ z (k + K), hz_1.comp (tendsto_add_atTop_nat K),
    fun k ↦ hK (k + K) (Nat.le_add_left K k)⟩

/-- In a Lindelöf `T₁` space, a closed subset with no infinite closed discrete sequence is
compact. -/
private theorem isCompact_of_isClosed_of_no_infinite_closed_discrete {X : Type*} [TopologicalSpace X]
    [LindelofSpace X] [T1Space X] {K : Set X} (hK_closed : IsClosed K)
    (hK_no_disc : ∀ x : ℕ → X, Function.Injective x → (∀ k, x k ∈ K) →
      IsClosed (Set.range x) → ¬ DiscreteTopology (Set.range x)) : IsCompact K := by
  classical
  by_contra hK_nc
  rw [isCompact_iff_finite_subcover] at hK_nc
  push Not at hK_nc
  obtain ⟨ι, U, hU_open, hK_cov, hno_fin⟩ := hK_nc
  obtain ⟨t, ht_count, ht_cov⟩ := hK_closed.isLindelof.elim_countable_subcover U hU_open hK_cov
  have ht_ne : t.Nonempty := by
    by_contra ht_e
    rw [Set.not_nonempty_iff_eq_empty] at ht_e
    subst ht_e
    exact hno_fin ∅ (by simpa using ht_cov)
  obtain ⟨e, he⟩ := ht_count.exists_eq_range ht_ne
  let V : ℕ → Set X := fun n ↦ U (e n)
  have hV_open : ∀ n, IsOpen (V n) := fun n ↦ hU_open (e n)
  have hV_cov : K ⊆ ⋃ n, V n := by
    intro x hx
    obtain ⟨i, hi_t, hi_U⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    rw [he] at hi_t
    obtain ⟨n, rfl⟩ := hi_t
    exact Set.mem_iUnion.mpr ⟨n, hi_U⟩
  have h_not_fin : ∀ n : ℕ, ∃ x ∈ K, x ∉ ⋃ i ≤ n, V i := by
    intro n
    by_contra! h_cov_n
    let s : Finset ι := (Finset.range (n + 1)).image e
    refine hno_fin s fun x hx ↦ ?_
    obtain ⟨i, hi_le, hi_V⟩ := Set.mem_iUnion₂.mp (h_cov_n x hx)
    refine Set.mem_iUnion₂.mpr ⟨e i, ?_, hi_V⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le), rfl⟩)
  choose x hxK hx_not using h_not_fin
  have hx_inf : (Set.range x).Infinite := by
    intro hfin
    have hsub : Set.range x ⊆ ⋃ n, V n := (Set.range_subset_iff.mpr hxK).trans hV_cov
    obtain ⟨M, hM⟩ : ∃ M : ℕ, Set.range x ⊆ ⋃ i ≤ M, V i := by
      have h_cov_fin : ∀ y ∈ Set.range x, ∃ n, y ∈ V n := fun y hy ↦ Set.mem_iUnion.mp (hsub hy)
      choose idx hidx using fun y : Set.range x ↦ h_cov_fin y.1 y.2
      let M := hfin.toFinset.sup (fun y ↦ if h : y ∈ Set.range x then idx ⟨y, h⟩ else 0)
      refine ⟨M, fun y hy ↦ ?_⟩
      have h_le : idx ⟨y, hy⟩ ≤ M := by
        have hmem_fs : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr hy
        have hle := Finset.le_sup (f := fun z ↦ if h : z ∈ Set.range x then idx ⟨z, h⟩ else 0) hmem_fs
        change (if h : y ∈ Set.range x then idx ⟨y, h⟩ else 0) ≤ M at hle
        simpa [hy] using hle
      exact Set.mem_iUnion₂.mpr ⟨idx ⟨y, hy⟩, h_le, hidx ⟨y, hy⟩⟩
    exact hx_not M (hM ⟨M, rfl⟩)
  let emb := hx_inf.natEmbedding
  let y : ℕ → X := fun k ↦ (emb k).1
  have hy_inj : Function.Injective y := Subtype.coe_injective.comp emb.injective
  have hy_mem : ∀ k, y k ∈ Set.range x := fun k ↦ (emb k).2
  have hy_closed_and_disc : IsClosed (Set.range y) ∧ DiscreteTopology (Set.range y) := by
    have h_nbhd : ∀ z : X, ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ W ∩ Set.range y ⊆ {z} := by
      intro z
      by_cases hzK : z ∈ K
      · obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (hV_cov hzK)
        let B : Set X := ((Finset.range N).image x : Set X) \ {z}
        have hB_closed : IsClosed B := ((Finset.finite_toSet _).subset Set.sdiff_subset).isClosed
        refine ⟨V N \ B, (hV_open N).sdiff hB_closed, ⟨hN, fun h ↦ h.2 rfl⟩, fun w ⟨⟨hw_V, hw_nB⟩, k, hk⟩ ↦ ?_⟩
        by_contra hw_ne
        have hwk_mem : y k ∈ Set.range x := hy_mem k
        obtain ⟨m, hm⟩ := hwk_mem
        have hm_lt : m < N := by
          by_contra! hNm
          exact hx_not m (Set.mem_iUnion₂.mpr ⟨N, hNm, hm.symm ▸ hk ▸ hw_V⟩)
        apply hw_nB
        refine ⟨?_, hw_ne⟩
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨m, Finset.mem_range.mpr hm_lt, hm.trans hk⟩
      · refine ⟨Kᶜ, hK_closed.isOpen_compl, hzK, fun w ⟨hw_nK, k, hk⟩ ↦ ?_⟩
        obtain ⟨m, hm⟩ := hy_mem k
        exact (hw_nK (hk ▸ hm ▸ hxK m)).elim
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro z hz
      obtain ⟨W, hW_open, hzW, hW_sub⟩ := h_nbhd z
      refine ⟨W, fun w hw ⟨k, hk⟩ ↦ ?_, hW_open, hzW⟩
      have hw_eq : w = z := hW_sub ⟨hw, k, hk⟩
      exact hz (hw_eq ▸ ⟨k, hk⟩)
    · rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨z, hz⟩
      obtain ⟨W, hW_open, hzW, hW_sub⟩ := h_nbhd z
      rw [isOpen_induced_iff]
      refine ⟨W, hW_open, ?_⟩
      ext ⟨w, hw⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · intro hwW
        exact hW_sub ⟨hwW, hw⟩
      · rintro rfl
        exact hzW
  exact hK_no_disc y hy_inj (fun k ↦ by obtain ⟨m, hm⟩ := hy_mem k; exact hm ▸ hxK m)
    hy_closed_and_disc.1 hy_closed_and_disc.2

/-- **Main Characterization Theorem**:
For a (not necessarily surjective) continuous map `f : X → Y` from a Lindelöf `T₁` space `X` to a
first-countable `T₂` space `Y`, and any `n : ℕ` (so degree `n + 2 ≥ 2`):
`IsClosedMap (Sym.map f : Sym X (n + 2) → Sym Y (n + 2))` holds if and only if
`IsClosedMap f ∧ (DiscreteTopology (Set.range f) ∨ IsProperMap f)`. -/
theorem isClosedMap_symMap_succ_succ_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LindelofSpace X] [T1Space X] [FirstCountableTopology Y] [T2Space Y]
    {f : X → Y} (hf_cont : Continuous f) (n : ℕ) :
    IsClosedMap (Sym.map f : Sym X (n + 2) → Sym Y (n + 2)) ↔
      IsClosedMap f ∧ (DiscreteTopology (Set.range f) ∨ IsProperMap f) := by
  constructor
  · intro hf_sym
    refine ⟨isClosedMap_of_isClosedMap_symMap_succ hf_sym, ?_⟩
    by_cases hdisc : DiscreteTopology (Set.range f)
    · exact Or.inl hdisc
    · right
      refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
        ⟨hf_cont, isClosedMap_of_isClosedMap_symMap_succ hf_sym, fun y_star ↦ ?_⟩
      obtain ⟨⟨y₀, hy₀⟩, z, hz_tend, hz_ne⟩ :=
        exists_seq_tendsto_ne_of_not_discreteTopology (Z := Set.range f) hdisc
      let a : ℕ → X := fun k ↦ (z k).2.choose
      have ha_eq : ∀ k, f (a k) = (z k).1 := fun k ↦ (z k).2.choose_spec
      have ha_tend : Tendsto (fun k ↦ f (a k)) atTop (𝓝 y₀) := by
        have hcomp : (fun k ↦ f (a k)) = Subtype.val ∘ z := funext ha_eq
        rw [hcomp]
        exact (continuous_subtype_val.tendsto ⟨y₀, hy₀⟩).comp hz_tend
      have ha_ne : ∀ k, f (a k) ≠ y₀ := fun k h ↦ hz_ne k (Subtype.ext (ha_eq k ▸ h))
      refine isCompact_of_isClosed_of_no_infinite_closed_discrete
        (isClosed_singleton.preimage hf_cont) fun x hx_inj hx_mem hx_closed hx_disc ↦ ?_
      exact not_isClosedMap_symMap_succ_succ_of_infinite_closed_discrete_fiber
        hf_sym ha_tend ha_ne hx_inj (fun k ↦ hx_mem k) hx_closed hx_disc
  · rintro ⟨hf_closed, hdisc | hprop⟩
    · exact isClosedMap_symMap_of_discreteTopology_range hf_closed hdisc (n + 2)
    · exact (PaperLib.Sym.isProperMap_map hprop).isClosedMap

/-- Equivalence with closedness in **all** degrees `m : ℕ`. -/
theorem isClosedMap_symMap_succ_succ_iff_forall {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LindelofSpace X] [T1Space X] [FirstCountableTopology Y] [T2Space Y]
    {f : X → Y} (hf_cont : Continuous f) (n : ℕ) :
    IsClosedMap (Sym.map f : Sym X (n + 2) → Sym Y (n + 2)) ↔
      ∀ m : ℕ, IsClosedMap (Sym.map f : Sym X m → Sym Y m) := by
  constructor
  · intro h m
    rcases (isClosedMap_symMap_succ_succ_iff hf_cont n).mp h with ⟨hf_closed, hdisc | hprop⟩
    · exact isClosedMap_symMap_of_discreteTopology_range hf_closed hdisc m
    · exact (PaperLib.Sym.isProperMap_map hprop).isClosedMap
  · intro h
    exact h (n + 2)

end MainCharacterization

section Counterexamples

/-- **Counterexample 1 (same hypotheses as the main theorem: `Sym¹` vs `Sym²` and isolated-point
fiber obstruction)**:
`ℕ ⊕ ℝ` is Lindelöf `T₁` and `Unit ⊕ ℝ` is first-countable `T₂`. The map
`f := Sum.map (fun _ ↦ ()) id : ℕ ⊕ ℝ → Unit ⊕ ℝ` collapsing `ℕ` to the isolated point
`Sum.inl ()` and acting as the identity on `ℝ` is continuous and closed, has non-discrete range,
is not proper (its sole non-compact fiber lies over the isolated point `Sum.inl ()`), induces a
closed map on `Sym¹`, yet fails to induce a closed map on `Sym²`. -/
theorem counterexample_sum_nat_real_one_vs_two :
    let f : ℕ ⊕ ℝ → Unit ⊕ ℝ := Sum.map (fun _ ↦ ()) id
    Continuous f ∧
    IsClosedMap f ∧
    IsOpen ({Sum.inl ()} : Set (Unit ⊕ ℝ)) ∧
    ¬ DiscreteTopology (Set.range f) ∧
    ¬ IsProperMap f ∧
    IsClosedMap (Sym.map f : Sym (ℕ ⊕ ℝ) 1 → Sym (Unit ⊕ ℝ) 1) ∧
    ¬ IsClosedMap (Sym.map f : Sym (ℕ ⊕ ℝ) 2 → Sym (Unit ⊕ ℝ) 2) := by
  intro f
  have hf_cont : Continuous f := continuous_const.sumMap continuous_id
  have hf_closed : IsClosedMap f := by
    intro C hC
    rw [isClosed_sum_iff]
    refine ⟨isClosed_discrete _, ?_⟩
    have hpre : Sum.inr ⁻¹' (f '' C) = Sum.inr ⁻¹' C := by
      ext r
      simp only [Set.mem_preimage, Set.mem_image, f]
      constructor
      · rintro ⟨a, ha, hfa⟩
        cases a with
        | inl _ => simp at hfa
        | inr r' =>
          simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hfa
          exact hfa ▸ ha
      · intro hr
        exact ⟨Sum.inr r, hr, rfl⟩
    rw [hpre]
    exact hC.preimage continuous_inr
  have hisol : IsOpen ({Sum.inl ()} : Set (Unit ⊕ ℝ)) := by
    rw [isOpen_sum_iff]
    refine ⟨isOpen_discrete _, ?_⟩
    have hpre : Sum.inr ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ ℝ)) = ∅ := by
      ext r
      simp
    rw [hpre]
    exact isOpen_empty
  have h_not_disc : ¬ DiscreteTopology (Set.range f) := by
    intro hdisc
    have hopen : IsOpen ({(⟨Sum.inr 0, ⟨Sum.inr 0, rfl⟩⟩ : Set.range f)} : Set (Set.range f)) :=
      isOpen_discrete _
    let j : ℝ → Set.range f := fun r ↦ ⟨Sum.inr r, ⟨Sum.inr r, rfl⟩⟩
    have hj_cont : Continuous j := continuous_inr.subtype_mk _
    have hpre_open : IsOpen (j ⁻¹' ({(⟨Sum.inr 0, ⟨Sum.inr 0, rfl⟩⟩ : Set.range f)} :
        Set (Set.range f))) := hopen.preimage hj_cont
    have hpre_eq : j ⁻¹' ({(⟨Sum.inr 0, ⟨Sum.inr 0, rfl⟩⟩ : Set.range f)} :
        Set (Set.range f)) = {0} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, j]
      exact ⟨fun h ↦ Sum.inr.inj (congrArg Subtype.val h), fun h ↦ by subst h; rfl⟩
    rw [hpre_eq] at hpre_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_singleton_iff.mp hpre_open
    have hmem : dist (ε / 2 : ℝ) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have h0' := hball (ε / 2) hmem
    linarith
  have h_not_prop : ¬ IsProperMap f := by
    intro hprop
    have hcomp : IsCompact (f ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ ℝ))) :=
      hprop.isCompact_preimage isCompact_singleton
    let g : ℕ ⊕ ℝ → ℕ := Sum.elim id (fun _ ↦ 0)
    have hg_cont : Continuous g := continuous_id.sumElim continuous_const
    have hg_img : g '' (f ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ ℝ))) = Set.univ := by
      ext k
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact ⟨Sum.inl k, rfl, rfl⟩
    have huniv : IsCompact (Set.univ : Set ℕ) := hg_img ▸ hcomp.image hg_cont
    exact Set.infinite_univ (isCompact_iff_finite.mp huniv)
  have h1 : IsClosedMap (Sym.map f : Sym (ℕ ⊕ ℝ) 1 → Sym (Unit ⊕ ℝ) 1) := by
    have hcomp : (Sym.map f : Sym (ℕ ⊕ ℝ) 1 → Sym (Unit ⊕ ℝ) 1) =
        (PaperLib.Sym.oneHomeomorph (Unit ⊕ ℝ)) ∘ f ∘
          (PaperLib.Sym.oneHomeomorph (ℕ ⊕ ℝ)).symm := by
      funext s
      obtain ⟨a, rfl⟩ := (PaperLib.Sym.oneHomeomorph (ℕ ⊕ ℝ)).surjective s
      rfl
    rw [hcomp]
    exact ((PaperLib.Sym.oneHomeomorph (Unit ⊕ ℝ)).isClosedMap).comp
      (hf_closed.comp (PaperLib.Sym.oneHomeomorph (ℕ ⊕ ℝ)).symm.isClosedMap)
  refine ⟨hf_cont, hf_closed, hisol, h_not_disc, h_not_prop, h1, ?_⟩
  intro hclosed2
  rcases ((isClosedMap_symMap_succ_succ_iff hf_cont 0).mp hclosed2).2 with hdisc | hprop
  · exact h_not_disc hdisc
  · exact h_not_prop hprop

/-- **Counterexample 2 (`Set.range f` discrete vs `Y` discrete)**:
The constant map `f : ℕ → ℝ := fun _ ↦ 0` is continuous and closed, `ℝ` is not discrete,
`f` is not proper, yet `Sym.map f` is a closed map in every degree `m : ℕ`. -/
theorem counterexample_const_nat_real :
    let f : ℕ → ℝ := fun _ ↦ 0
    Continuous f ∧ IsClosedMap f ∧ ¬ DiscreteTopology ℝ ∧ ¬ IsProperMap f ∧
      ∀ m : ℕ, IsClosedMap (Sym.map f : Sym ℕ m → Sym ℝ m) := by
  intro f
  have hf_closed : IsClosedMap f := by
    intro C _
    rcases C.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp
    · have himg : f '' C = {0} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff, f]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨k, hk, h.symm⟩⟩
      rw [himg]
      exact isClosed_singleton
  have hdisc_range : DiscreteTopology (Set.range f) := by
    have hsub : Subsingleton (Set.range f) := ⟨by
      rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩
      rfl⟩
    exact Subsingleton.discreteTopology
  refine ⟨continuous_const, hf_closed, ?_, ?_,
    isClosedMap_symMap_of_discreteTopology_range hf_closed hdisc_range⟩
  · intro h_disc
    have h0 : IsOpen ({(0 : ℝ)} : Set ℝ) := isOpen_discrete _
    rw [Metric.isOpen_singleton_iff] at h0
    obtain ⟨ε, hε, hball⟩ := h0
    have hmem : dist (ε / 2 : ℝ) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have h0' := hball (ε / 2) hmem
    linarith
  · intro h_prop
    have hcomp : IsCompact (f ⁻¹' ({0} : Set ℝ)) := h_prop.isCompact_preimage isCompact_singleton
    have huniv : (Set.univ : Set ℕ) = f ⁻¹' ({0} : Set ℝ) := by
      ext k
      simp [f]
    rw [← huniv] at hcomp
    exact Set.infinite_univ (isCompact_iff_finite.mp hcomp)

end Counterexamples

section Examples

/-- Concrete non-degenerate example 1: collapsing `ℕ` to `Unit` while fixing `ℝ` induces a closed
map on `Sym¹` but not on `Sym²`. -/
example :
    IsClosedMap (Sym.map (Sum.map (fun _ : ℕ ↦ ()) (id : ℝ → ℝ)) :
      Sym (ℕ ⊕ ℝ) 1 → Sym (Unit ⊕ ℝ) 1) ∧
    ¬ IsClosedMap (Sym.map (Sum.map (fun _ : ℕ ↦ ()) (id : ℝ → ℝ)) :
      Sym (ℕ ⊕ ℝ) 2 → Sym (Unit ⊕ ℝ) 2) :=
  ⟨counterexample_sum_nat_real_one_vs_two.2.2.2.2.2.1,
    counterexample_sum_nat_real_one_vs_two.2.2.2.2.2.2⟩

/-- Concrete non-degenerate example 2: `Sym.map (fun _ : ℕ ↦ (0 : ℝ))` is a closed map in degree `3`
even though `ℕ → ℝ` is not proper and `ℝ` is not discrete. -/
example : IsClosedMap (Sym.map (fun _ : ℕ ↦ (0 : ℝ)) : Sym ℕ 3 → Sym ℝ 3) :=
  counterexample_const_nat_real.2.2.2.2 3

/-- Concrete non-degenerate example 3: `Sym.map (fun x : ℝ ↦ x + 1)` is a closed map in
degree `2` via the main characterization theorem. -/
example : IsClosedMap (Sym.map (fun x : ℝ ↦ x + 1) : Sym ℝ 2 → Sym ℝ 2) := by
  have hprop : IsProperMap (fun x : ℝ ↦ x + 1) := (Homeomorph.addRight (1 : ℝ)).isProperMap
  exact (isClosedMap_symMap_succ_succ_iff hprop.continuous 0).mpr
    ⟨hprop.isClosedMap, Or.inr hprop⟩

end Examples

end SymClosedMapDiscovery
