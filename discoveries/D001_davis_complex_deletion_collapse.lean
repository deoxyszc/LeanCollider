import PaperLib.Combinatorics.SimpleGraph.ForestIndependenceComplex
import PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionCollapse
import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisComplex
import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCollapse
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Polynomial Criterion for Vertex-Puncturing Collapses of Davis Complexes over Pseudoforests

Let `G` be a finite simple graph on `V` that is a **pseudoforest**: every induced subgraph on a
subset `S ⊆ V` has at most `|S|` edges (equivalently, every connected component has at most one
cycle — strictly generalizing forests to genuinely cyclic graphs such as unicyclic graphs and
cycles with trees attached).

By bridging three domains and eliminating all intermediate topological scaffolding (`Collapsible`,
`barycentricSubdivision`, `cliqueComplex`, `ContractibleSpace`, `eulerChar`):
1. **Combinatorics** (`PaperLib.Combinatorics.SimpleGraph.ForestIndependenceComplex`):
   independence polynomial `I(G; x)`, deletion-contraction, and a new pseudoforest collapsibility
   theorem proved via dominated-vertex leaf reduction plus a non-vanishing proof for 2-regular
   graphs (`I(C_n; -1) = I(P_{n-1}; -1) - I(P_{n-3}; -1) ≠ 0`);
2. **Algebraic Topology** (`PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionCollapse`,
   `TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph`):
   relative cone-collapse characterization (`collapsesTo_sup_coneOn_iff`), Kozlov's barycentric
   subdivision collapse theorem (`Collapsible.barycentricSubdivision`), and the realization
   homeomorphism `|sd(K)| ≃ₜ |K|`;
3. **Geometric Group Theory** (`PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisComplex`,
   `DavisCollapse`):
   the Davis complex `D_{Gᶜ} = orderPrecomplex Gᶜ.davisCubes` of the Right-Angled Coxeter Group
   `W_{Gᶜ}` and its vertex-link isomorphism `Gᶜ.davisVertexLinkOrderIso w`;

we prove:
- **Main Theorem (`davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero`)**:
  For every finite pseudoforest `G` and every group element `w : Gᶜ.RightAngledCoxeterGroup`,
  the Davis complex `D_{Gᶜ}` simplicially collapses onto the vertex-punctured Davis complex
  `deletion D_{Gᶜ} {{w}}` if and only if `I(G; -1) = 0`.
- **Sharpness (Bowtie Graph Counterexample)**:
  Relaxing the pseudoforest bound `|E(G[S])| ≤ |S|` by a single edge fails: for the bowtie graph
  `B` (two triangles sharing a vertex, `|V| = 5`, `|E| = 6`), we have `I(B; -1) = 1 - 5 + 4 = 0`,
  yet `D_{Bᶜ}` does NOT collapse onto `deletion D_{Bᶜ} {{w}}` for any `w` because the vertex link
  is disconnected (`Ind(B) ≅ C₄ ⊔ {0}`).
-/

namespace Discovery

open SimpleGraph PreAbstractSimplicialComplex

/-! ### 1. Pseudoforests and non-vanishing of `I(G; -1)` on 2-regular graphs -/

/-- A simple graph `G` is a **pseudoforest** if every finite induced subgraph has at most as many
edges as vertices (equivalently, every connected component contains at most one cycle). -/
def IsPseudoforest {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ S.card

theorem IsPseudoforest.induce {V : Type*} {G : SimpleGraph V} (hG : IsPseudoforest G) (U : Set V) :
    IsPseudoforest (G.induce U) := by
  intro S
  classical
  let T : Finset V := S.image Subtype.val
  have hcard : T.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
  have hiso : (G.induce U).induce (S : Set U) ≃g G.induce (T : Set V) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ x.2)⟩
      invFun := fun y =>
        let h := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        exact (Finset.mem_image.mp (Finset.mem_coe.mp
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val x.2)))).choose_spec.2
      right_inv := fun y => by
        apply Subtype.ext
        exact (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose_spec.2
      map_rel_iff' := fun {a b} => Iff.rfl }
  have hncard : ((G.induce U).induce (S : Set U)).edgeSet.ncard =
      (G.induce (T : Set V)).edgeSet.ncard := by
    let e : ((G.induce U).induce (S : Set U)).edgeSet ≃ (G.induce (T : Set V)).edgeSet :=
      { toFun := fun x => ⟨Sym2.map hiso x.1, by
          rcases x with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            exact hiso.map_rel_iff.mpr he⟩
        invFun := fun y => ⟨Sym2.map hiso.symm y.1, by
          rcases y with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            exact hiso.symm.map_rel_iff.mpr he⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext (by
          induction e using Sym2.ind with
          | _ a b =>
            exact congrArg₂ (fun x y => s(x, y))
              (hiso.symm_apply_apply a) (hiso.symm_apply_apply b))
        right_inv := fun ⟨e, _⟩ => Subtype.ext (by
          induction e using Sym2.ind with
          | _ a b =>
            exact congrArg₂ (fun x y => s(x, y))
              (hiso.apply_symm_apply a) (hiso.apply_symm_apply b)) }
    rw [Set.ncard_def, Set.ncard_def]
    congr 1
    exact ENat.card_congr e
  rw [hncard, ← hcard]
  exact hG T

private lemma card_edgeFinset_le_card_of_isPseudoforest {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsPseudoforest G) :
    G.edgeFinset.card ≤ Fintype.card V := by
  have h := hG Finset.univ
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hncard : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
    let e : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet ≃ G.edgeSet :=
      { toFun := fun ⟨x, hx⟩ => ⟨Sym2.map hiso x, by
          induction x using Sym2.ind with
          | _ a b =>
            exact hiso.map_rel_iff.mpr hx⟩
        invFun := fun ⟨y, hy⟩ => ⟨Sym2.map hiso.symm y, by
          induction y using Sym2.ind with
          | _ a b =>
            exact hiso.symm.map_rel_iff.mpr hy⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by
          induction x using Sym2.ind with
          | _ a b =>
            change s(hiso.symm (hiso a), hiso.symm (hiso b)) = s(a, b)
            simp)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (by
          induction y using Sym2.ind with
          | _ a b =>
            change s(hiso (hiso.symm a), hiso (hiso.symm b)) = s(a, b)
            simp) }
    rw [Set.ncard_def, Set.ncard_def]
    congr 1
    exact ENat.card_congr e
  rw [hncard, ← G.coe_edgeFinset, Set.ncard_coe_finset] at h
  simpa using h

private lemma degree_eq_two_of_isPseudoforest_of_two_le_degree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsPseudoforest G) (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∀ v : V, G.degree v = 2 := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hedge : G.edgeFinset.card ≤ Fintype.card V := card_edgeFinset_le_card_of_isPseudoforest hG
  have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, (2 : ℕ) := by
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_right 2 hedge
  intro v
  have hge := hdeg v
  by_contra hne
  have hlt : 2 < G.degree v := lt_of_le_of_ne hge (Ne.symm hne)
  have hstrict : ∑ _u : V, (2 : ℕ) < ∑ u : V, G.degree u :=
    Finset.sum_lt_sum (fun u _ => hdeg u) ⟨v, Finset.mem_univ v, hlt⟩
  omega

/-- Every vertex in a 2-regular graph has a unique neighbor other than a given neighbor. -/
private lemma exists_unique_other_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : ∀ v : V, G.degree v = 2)
    {u v : V} (huv : G.Adj u v) :
    ∃! w : V, G.Adj v w ∧ w ≠ u := by
  have hcard : (G.neighborFinset v).card = 2 := h2 v
  have hu : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv.symm
  have herase : ((G.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
  refine ⟨w, ?_, fun z hz => ?_⟩
  · have hwm : w ∈ (G.neighborFinset v).erase u := by rw [hw]; exact Finset.mem_singleton_self w
    rcases Finset.mem_erase.mp hwm with ⟨hne, hmem⟩
    exact ⟨(mem_neighborFinset G v w).mp hmem, hne⟩
  · have hzm : z ∈ (G.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨hz.2, (mem_neighborFinset G v z).mpr hz.1⟩
    rw [hw, Finset.mem_singleton] at hzm
    exact hzm

/-- Extracting a chordless cycle component from a finite nonempty 2-regular graph. -/
private lemma exists_cycle_component_of_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : ∀ v : V, G.degree v = 2) :
    ∃ (n : ℕ) (f : Fin n → V),
      3 ≤ n ∧
      Function.Injective f ∧
      (∀ i j : Fin n, G.Adj (f i) (f j) ↔
        (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) ∧
      (∀ i : Fin n, ∀ u : V, G.Adj (f i) u → u ∈ Set.range f) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv₀_ne : (G.neighborFinset v₀).Nonempty :=
    Finset.card_pos.mp (by rw [← SimpleGraph.degree, h2 v₀]; omega)
  obtain ⟨v₁, hv₁_mem⟩ := hv₀_ne
  have hv₀₁ : G.Adj v₀ v₁ := (mem_neighborFinset G v₀ v₁).mp hv₁_mem
  -- Define the non-backtracking walk `seq : ℕ → V` starting at `v₀, v₁`.
  let step : ∀ (p : {p : V × V // G.Adj p.1 p.2}), {q : V × V // G.Adj q.1 q.2} := fun p =>
    let w := (exists_unique_other_neighbor h2 p.2).choose
    have hw := (exists_unique_other_neighbor h2 p.2).choose_spec
    ⟨(p.1.2, w), hw.1.1⟩
  let pair : ℕ → {p : V × V // G.Adj p.1 p.2} := fun k => step^[k] ⟨(v₀, v₁), hv₀₁⟩
  let seq : ℕ → V := fun k => (pair k).1.1
  have hpair_succ : ∀ k, pair (k + 1) = step (pair k) := fun k => Function.iterate_succ_apply' step k _
  have hseq_snd : ∀ k, (pair k).1.2 = seq (k + 1) := fun k => by
    dsimp only [seq]
    rw [hpair_succ k]
  have hseq_adj : ∀ k, G.Adj (seq k) (seq (k + 1)) := fun k => by
    rw [← hseq_snd k]
    exact (pair k).2
  have hseq_ne_prev : ∀ k, seq (k + 2) ≠ seq k := fun k => by
    have hspec := (exists_unique_other_neighbor h2 (pair k).2).choose_spec
    have h2eq : seq (k + 2) = (exists_unique_other_neighbor h2 (pair k).2).choose := by
      rw [← hseq_snd (k + 1), hpair_succ k]
    rw [h2eq]
    exact hspec.1.2
  have hseq_other : ∀ k u, G.Adj (seq (k + 1)) u → u = seq k ∨ u = seq (k + 2) := fun k u hu => by
    by_cases hku : u = seq k
    · exact Or.inl hku
    · right
      have hspec := (exists_unique_other_neighbor h2 (pair k).2).choose_spec
      have h2eq : seq (k + 2) = (exists_unique_other_neighbor h2 (pair k).2).choose := by
        rw [← hseq_snd (k + 1), hpair_succ k]
      rw [h2eq]
      exact hspec.2 u ⟨by simpa [hseq_snd k] using hu, hku⟩
  -- Since `V` is finite, `seq` repeats; take the smallest `j` with `∃ i < j, seq i = seq j`.
  have hrep : ∃ j : ℕ, ∃ i < j, seq i = seq j := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective seq := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (hno b a hlt hab)
      · rfl
      · exact False.elim (hno a b hgt hab.symm)
    exact not_injective_infinite_finite seq hinj
  let n := Nat.find hrep
  have hn_spec : ∃ i < n, seq i = seq n := Nat.find_spec hrep
  have hn_min : ∀ j < n, ∀ i < j, seq i ≠ seq j := fun j hj i hi => by
    have h := Nat.find_min hrep hj
    push Not at h
    exact h i hi
  -- Show the first repeat hits `i = 0`, i.e. `seq 0 = seq n`.
  have hi0 : seq 0 = seq n := by
    obtain ⟨i, hin, heq⟩ := hn_spec
    by_cases hi : i = 0
    · rwa [← hi]
    · exfalso
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hjn : 1 ≤ n := by omega
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hadj : G.Adj (seq (i' + 1)) (seq n') := by
        rw [heq, hn']
        exact (hseq_adj n').symm
      rcases hseq_other i' (seq n') hadj with h1 | h2'
      · exact hn_min n' (by omega) i' (by omega) h1.symm
      · rcases lt_trichotomy (i' + 2) n' with hlt | hEq | hgt
        · exact hn_min n' (by omega) (i' + 2) hlt h2'.symm
        · exact hseq_ne_prev (i' + 1) (by rw [show i' + 1 + 2 = n by omega, ← heq])
        · have heq' : n' = i' + 1 := by omega
          exact (hseq_adj n').ne (by rw [show n' + 1 = n by omega, ← heq, heq'])
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hle : n ≤ 2 := by omega
    interval_cases n
    · obtain ⟨i, hi, _⟩ := hn_spec; omega
    · exact (hseq_adj 0).ne hi0
    · exact hseq_ne_prev 0 hi0.symm
  -- Also `seq (n - 1)` and `seq 1` are the two distinct neighbors of `seq 0 = seq n`.
  have hwrap : G.Adj (seq (n - 1)) (seq 0) := by
    rw [hi0]
    have h := hseq_adj (n - 1)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have h1_ne_last : seq 1 ≠ seq (n - 1) :=
    hn_min (n - 1) (by omega) 1 (by omega)
  have h0_other : ∀ u, G.Adj (seq 0) u → u = seq 1 ∨ u = seq (n - 1) := by
    intro u hu
    have hsub : ({seq 1, seq (n - 1)} : Finset V) ⊆ G.neighborFinset (seq 0) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr (hseq_adj 0)
      · exact (mem_neighborFinset G _ _).mpr hwrap.symm
    have hcard_eq : ({seq 1, seq (n - 1)} : Finset V).card = (G.neighborFinset (seq 0)).card := by
      rw [Finset.card_pair h1_ne_last, ← SimpleGraph.degree, h2 (seq 0)]
    have heq_set := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hum : u ∈ ({seq 1, seq (n - 1)} : Finset V) := by
      rw [heq_set]
      exact (mem_neighborFinset G _ _).mpr hu
    simpa using hum
  let f : Fin n → V := fun i => seq i.val
  have hfinj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with hlt | hEq | hgt
    · exact False.elim (hn_min b.val b.isLt a.val hlt hab)
    · exact Fin.ext hEq
    · exact False.elim (hn_min a.val a.isLt b.val hgt hab.symm)
  have hneighbors : ∀ (i : Fin n) (u : V), G.Adj (f i) u →
      u = f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∨
      u = f ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro i u hu
    by_cases hi0' : i.val = 0
    · dsimp only [f] at hu ⊢
      rw [hi0'] at hu ⊢
      have h1m : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      have h2m : (0 + n - 1) % n = n - 1 := by
        rw [zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1m, h2m]
      exact h0_other u hu
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0'
      have hk_lt : k + 1 < n := by have := i.isLt; omega
      dsimp only [f] at hu ⊢
      rw [hk] at hu ⊢
      rcases hseq_other k u hu with rfl | rfl
      · right
        have hm : (k + 1 + n - 1) % n = k := by
          have : k + 1 + n - 1 = k + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]
      · left
        by_cases hkn : k + 2 = n
        · have hm : (k + 1 + 1) % n = 0 := by rw [show k + 1 + 1 = n by omega, Nat.mod_self]
          rw [hm, hkn, hi0]
        · have hm : (k + 1 + 1) % n = k + 2 := Nat.mod_eq_of_lt (by omega)
          rw [hm]
  refine ⟨n, f, hn3, hfinj, ?_, ?_⟩
  · intro i j
    constructor
    · intro hadj
      rcases hneighbors i (f j) hadj with h1 | h2'
      · left
        have := congrArg Fin.val (hfinj h1)
        exact this.symm
      · right
        have hjval := congrArg Fin.val (hfinj h2')
        dsimp only at hjval
        have hi_lt : i.val < n := i.isLt
        have hcalc : ((i.val + n - 1) % n + 1) % n = i.val := by
          by_cases hi0' : i.val = 0
          · rw [hi0', show 0 + n - 1 = n - 1 by omega,
              Nat.mod_eq_of_lt (by omega : n - 1 < n),
              Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
          · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.val - 1 < n),
              Nat.sub_add_cancel (by omega : 1 ≤ i.val),
              Nat.mod_eq_of_lt hi_lt]
        rw [hjval]
        exact hcalc
    · rintro (h | h)
      · have hseq1 : G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
          dsimp only [f]
          by_cases hi_last : i.val + 1 = n
          · rw [hi_last, Nat.mod_self, show i.val = n - 1 by omega]
            exact hwrap
          · rw [Nat.mod_eq_of_lt (by omega)]
            exact hseq_adj i.val
        have hj : j = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
        rwa [hj]
      · have hseq1 : G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
          dsimp only [f]
          by_cases hj_last : j.val + 1 = n
          · rw [hj_last, Nat.mod_self, show j.val = n - 1 by omega]
            exact hwrap
          · rw [Nat.mod_eq_of_lt (by omega)]
            exact hseq_adj j.val
        have hi : i = ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
        rw [← hi] at hseq1
        exact hseq1.symm
  · intro i u hu
    rcases hneighbors i u hu with rfl | rfl <;> exact Set.mem_range_self _

/-- For every `n ≥ 3`, the value `I(P_{n-1}; -1) - I(P_{n-3}; -1)` is nonzero. -/
private lemma eval_neg_one_pathGraph_sub_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph (n - 1)).independencePolynomial.eval (-1) -
      (pathGraph (n - 3)).independencePolynomial.eval (-1) ≠ 0 := by
  rw [eval_neg_one_independencePolynomial_pathGraph, eval_neg_one_independencePolynomial_pathGraph]
  have hlt : (n - 3) % 6 < 6 := Nat.mod_lt _ (by omega)
  have h1 : (n - 1) % 6 = ((n - 3) % 6 + 2) % 6 := by
    rw [show n - 1 = (n - 3) + 2 by omega, Nat.add_mod]
  rw [h1]
  generalize (n - 3) % 6 = r at hlt
  interval_cases r <;> norm_num

private lemma eval_neg_one_independencePolynomial_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.independencePolynomial.eval (-1) = 1 := by
  classical
  rw [SimpleGraph.independencePolynomial_def, Polynomial.eval_finsetSum]
  have hind : G.indepFinsets = {∅} := by
    ext I
    simp only [SimpleGraph.mem_indepFinsets, Finset.mem_singleton]
    constructor
    · intro _; exact Finset.eq_empty_of_isEmpty I
    · rintro rfl; simp [SimpleGraph.IsIndepSet]
  rw [hind, Finset.sum_singleton]
  simp

/-- Every finite 2-regular simple graph has `I(G; -1) ≠ 0`. -/
private lemma eval_neg_one_independencePolynomial_ne_zero_of_two_regular_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V ≤ m → (∀ v : V, G.degree v = 2) →
        G.independencePolynomial.eval (-1) ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ G _ hcard h2
    by_cases hemp : IsEmpty V
    · rw [eval_neg_one_independencePolynomial_isEmpty]; decide
    · have : Nonempty V := not_isEmpty_iff.mp hemp
      obtain ⟨n, f, hn3, hfinj, hfadj, hfclosed⟩ := exists_cycle_component_of_two_regular h2
      let A : Set V := Set.range f
      have hnoedge : ∀ a ∈ A, ∀ b ∈ Aᶜ, ¬ G.Adj a b := by
        rintro a ⟨i, rfl⟩ b hb hadj
        exact hb (hfclosed i b hadj)
      have hfac := independencePolynomial_induce_union_of_disjoint G
        (A := A) (B := Aᶜ) disjoint_compl_right (Set.union_compl_self A) hnoedge
      rw [hfac, Polynomial.eval_mul]
      refine mul_ne_zero ?_ ?_
      · -- Show `I(G.induce A; -1) = I(P_{n-1}; -1) - I(P_{n-3}; -1) ≠ 0`.
        classical
        let v₀ : A := ⟨f ⟨0, by omega⟩, Set.mem_range_self _⟩
        rw [eval_neg_one_independencePolynomial_eq_sub (G.induce A) v₀]
        -- Isomorphism `(G.induce A) - v₀ ≃g pathGraph (n - 1)`.
        have hiso1 : (G.induce A).induce ({v₀}ᶜ : Set A) ≃g pathGraph (n - 1) :=
          { toFun := fun x =>
              let i := x.1.2.choose
              have hi : f i = x.1.1 := x.1.2.choose_spec
              have hi0 : i.val ≠ 0 := fun h0 => x.2 (by
                apply Subtype.ext
                change x.1.1 = f ⟨0, by omega⟩
                rw [← hi]; congr 1; exact Fin.ext h0)
              ⟨i.val - 1, by omega⟩
            invFun := fun k =>
              ⟨⟨f ⟨k.val + 1, by omega⟩, Set.mem_range_self _⟩, fun h => by
                have heq : f ⟨k.val + 1, by omega⟩ = f ⟨0, by omega⟩ := congrArg Subtype.val h
                have := congrArg Fin.val (hfinj heq)
                simp at this⟩
            left_inv := fun x => by
              apply Subtype.ext
              apply Subtype.ext
              have hi : f x.1.2.choose = x.1.1 := x.1.2.choose_spec
              have hi0 : x.1.2.choose.val ≠ 0 := fun h0 => x.2 (by
                apply Subtype.ext
                change x.1.1 = f ⟨0, by omega⟩
                rw [← hi]; congr 1; exact Fin.ext h0)
              change f ⟨x.1.2.choose.val - 1 + 1, _⟩ = x.1.1
              trans f x.1.2.choose
              · congr 1; apply Fin.ext; dsimp; omega
              · exact hi
            right_inv := fun k => by
              apply Fin.ext
              dsimp only
              have hspec := (Set.mem_range_self (f := f) ⟨k.val + 1, by omega⟩).choose_spec
              have := congrArg Fin.val (hfinj hspec)
              dsimp only at this
              omega
            map_rel_iff' := fun {a b} => by
              change (pathGraph (n - 1)).Adj _ _ ↔ G.Adj a.1.1 b.1.1
              have ha := a.1.2.choose_spec
              have hb := b.1.2.choose_spec
              have ha0 : a.1.2.choose.val ≠ 0 := fun h0 => a.2 (by
                apply Subtype.ext; change a.1.1 = f ⟨0, by omega⟩
                rw [← ha]; congr 1; exact Fin.ext h0)
              have hb0 : b.1.2.choose.val ≠ 0 := fun h0 => b.2 (by
                apply Subtype.ext; change b.1.1 = f ⟨0, by omega⟩
                rw [← hb]; congr 1; exact Fin.ext h0)
              rw [← ha, ← hb, hfadj, pathGraph_adj]
              simp only [Equiv.coe_fn_mk]
              set i := a.1.2.choose.val
              set j := b.1.2.choose.val
              have hi_lt : i < n := a.1.2.choose.isLt
              have hj_lt : j < n := b.1.2.choose.isLt
              constructor
              · rintro (h | h)
                · left
                  have : i + 1 = j := by omega
                  rw [this, Nat.mod_eq_of_lt hj_lt]
                · right
                  have : j + 1 = i := by omega
                  rw [this, Nat.mod_eq_of_lt hi_lt]
              · rintro (h | h)
                · by_cases hi_last : i + 1 = n
                  · rw [hi_last, Nat.mod_self] at h; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at h; left; omega
                · by_cases hj_last : j + 1 = n
                  · rw [hj_last, Nat.mod_self] at h; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at h; right; omega }
        -- Isomorphism `(G.induce A) - N[v₀] ≃g pathGraph (n - 3)`.
        have hmem_N : ∀ i : Fin n,
            (⟨f i, Set.mem_range_self _⟩ : A) ∈ (G.induce A).setClosedNeighborhood {v₀} ↔
              i.val = 0 ∨ i.val = 1 ∨ i.val = n - 1 := by
          intro i
          rw [mem_setClosedNeighborhood_singleton_iff]
          change (⟨f i, Set.mem_range_self _⟩ : A) = v₀ ∨ G.Adj (f ⟨0, by omega⟩) (f i) ↔ _
          rw [Subtype.ext_iff, hfadj]
          dsimp only [v₀]
          constructor
          · rintro (heq | h1 | h2')
            · left; exact congrArg Fin.val (hfinj heq)
            · right; left; rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
            · right; right
              by_cases hil : i.val + 1 = n
              · omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h2'; omega
          · rintro (h0 | h1 | hlast)
            · left; congr 1; exact Fin.ext h0
            · right; left; rw [Nat.mod_eq_of_lt (by omega)]; exact h1.symm
            · right; right; rw [show i.val + 1 = n by omega, Nat.mod_self]
        have hiso2 :
            (G.induce A).induce ((G.induce A).setClosedNeighborhood {v₀})ᶜ ≃g pathGraph (n - 3) :=
          { toFun := fun x =>
              let i := x.1.2.choose
              have hi : f i = x.1.1 := x.1.2.choose_spec
              have hnot : ¬ (i.val = 0 ∨ i.val = 1 ∨ i.val = n - 1) := by
                intro hbad
                apply x.2
                have hx : x.1 = ⟨f i, Set.mem_range_self _⟩ := Subtype.ext hi.symm
                rw [hx]
                exact (hmem_N i).mpr hbad
              ⟨i.val - 2, by omega⟩
            invFun := fun k =>
              ⟨⟨f ⟨k.val + 2, by omega⟩, Set.mem_range_self _⟩, by
                rw [Set.mem_compl_iff, hmem_N]
                dsimp only
                omega⟩
            left_inv := fun x => by
              apply Subtype.ext
              apply Subtype.ext
              have hi : f x.1.2.choose = x.1.1 := x.1.2.choose_spec
              have hnot : ¬ (x.1.2.choose.val = 0 ∨ x.1.2.choose.val = 1 ∨
                  x.1.2.choose.val = n - 1) := by
                intro hbad
                apply x.2
                have hx : x.1 = ⟨f x.1.2.choose, Set.mem_range_self _⟩ := Subtype.ext hi.symm
                rw [hx]
                exact (hmem_N _).mpr hbad
              change f ⟨x.1.2.choose.val - 2 + 2, _⟩ = x.1.1
              trans f x.1.2.choose
              · congr 1; apply Fin.ext; dsimp; omega
              · exact hi
            right_inv := fun k => by
              apply Fin.ext
              dsimp only
              have hspec := (Set.mem_range_self (f := f) ⟨k.val + 2, by omega⟩).choose_spec
              have := congrArg Fin.val (hfinj hspec)
              dsimp only at this
              omega
            map_rel_iff' := fun {a b} => by
              change (pathGraph (n - 3)).Adj _ _ ↔ G.Adj a.1.1 b.1.1
              have ha := a.1.2.choose_spec
              have hb := b.1.2.choose_spec
              have ha_not : ¬ (a.1.2.choose.val = 0 ∨ a.1.2.choose.val = 1 ∨
                  a.1.2.choose.val = n - 1) := by
                intro hbad; apply a.2
                have hx : a.1 = ⟨f a.1.2.choose, Set.mem_range_self _⟩ := Subtype.ext ha.symm
                rw [hx]; exact (hmem_N _).mpr hbad
              have hb_not : ¬ (b.1.2.choose.val = 0 ∨ b.1.2.choose.val = 1 ∨
                  b.1.2.choose.val = n - 1) := by
                intro hbad; apply b.2
                have hx : b.1 = ⟨f b.1.2.choose, Set.mem_range_self _⟩ := Subtype.ext hb.symm
                rw [hx]; exact (hmem_N _).mpr hbad
              rw [← ha, ← hb, hfadj, pathGraph_adj]
              simp only [Equiv.coe_fn_mk]
              set i := a.1.2.choose.val
              set j := b.1.2.choose.val
              have hi_lt : i < n := a.1.2.choose.isLt
              have hj_lt : j < n := b.1.2.choose.isLt
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              omega }
        rw [hiso1.independencePolynomial_eq, hiso2.independencePolynomial_eq]
        exact eval_neg_one_pathGraph_sub_ne_zero hn3
      · -- Apply IH to `G.induce Aᶜ`, which is 2-regular with strictly fewer vertices.
        have hlt : Fintype.card ↑Aᶜ < Fintype.card V :=
          Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (b := f ⟨0, by omega⟩) fun ⟨z, hz⟩ => z.2 (hz ▸ Set.mem_range_self _)
        have h2' : ∀ x : ↑Aᶜ, (G.induce Aᶜ).degree x = 2 := by
          intro x
          have hbij : (G.induce Aᶜ).neighborFinset x =
              (G.neighborFinset x.1).preimage Subtype.val Subtype.val_injective.injOn := by
            ext y
            simp only [mem_neighborFinset, Finset.mem_preimage]
            rfl
          have hsub : (G.neighborFinset x.1 : Set V) ⊆ Aᶜ := by
            intro y hy
            have hadj : G.Adj x.1 y := (mem_neighborFinset G x.1 y).mp hy
            intro hyA
            exact hnoedge y hyA x.1 x.2 hadj.symm
          rw [SimpleGraph.degree, hbij,
            Finset.card_preimage _ _ Subtype.val_injective.injOn]
          have hfilt : (G.neighborFinset x.1).filter (fun y => y ∈ Set.range (Subtype.val : ↑Aᶜ → V)) =
              G.neighborFinset x.1 :=
            Finset.filter_true_of_mem fun y hy => ⟨⟨y, hsub hy⟩, rfl⟩
          rw [hfilt]
          exact h2 x.1
        exact ih (Fintype.card ↑Aᶜ) (by omega) le_rfl h2'

/-! ### 2. Pseudoforest Independence Complex Collapsibility -/

private lemma mem_map_subtype_rIndepComplex_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Set V) (σ : Finset V) :
    σ ∈ ((G.induce U).rIndepComplex 1).map Subtype.val ↔
      σ.Nonempty ∧ G.IsIndepSet (σ : Set V) ∧ (σ : Set V) ⊆ U := by
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [rIndepComplex_one_eq_indepComplex] at hτ
    refine ⟨hτ.1.image _, fun x hx y hy hxy hadj => ?_, ?_⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      exact hτ.2 hx' hy' (fun h => hxy (congrArg Subtype.val h)) hadj
    · rw [Finset.coe_image]
      exact Set.image_subset_iff.mpr fun x _ => x.2
  · rintro ⟨hne, hind, hsub⟩
    let τ : Finset U := σ.preimage Subtype.val Subtype.val_injective.injOn
    have himg : τ.image Subtype.val = σ := by
      ext v
      simp only [τ, Finset.mem_image, Finset.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨hsub hv, hv⟩⟩
    refine ⟨τ, rIndepComplex_one_eq_indepComplex.mpr
      ⟨Finset.image_nonempty.mp (himg.symm ▸ hne), fun x hx y hy hxy hadj => ?_⟩, himg⟩
    exact hind (by simpa [τ] using hx) (by simpa [τ] using hy)
      (fun h => hxy (Subtype.ext h)) hadj

private lemma collapsesTo_delete_neighbors_of_leaf {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) {y w : V} (huniq : ∀ u : V, G.Adj y u → u = w) :
    ∀ F : Finset V, (∀ x ∈ F, G.Adj w x ∧ x ≠ y) →
      CollapsesTo (G.rIndepComplex 1)
        (((G.induce ((F : Set V)ᶜ)).rIndepComplex 1).map Subtype.val) := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    have heq : (((G.induce (((∅ : Finset V) : Set V)ᶜ)).rIndepComplex 1).map Subtype.val) =
        G.rIndepComplex 1 := by
      refine SetLike.ext fun σ => ?_
      rw [mem_map_subtype_rIndepComplex_one, rIndepComplex_one_eq_indepComplex]
      simp
    rw [heq]
  | @insert x F hxF ih =>
    intro hF
    have hx := hF x (Finset.mem_insert_self x F)
    have hF' : ∀ z ∈ F, G.Adj w z ∧ z ≠ y := fun z hz => hF z (Finset.mem_insert_of_mem hz)
    let K := ((G.induce ((F : Set V)ᶜ)).rIndepComplex 1).map Subtype.val
    have hdom : ∀ σ ∈ K, x ∈ σ → insert y σ ∈ K := by
      intro σ hσ hxσ
      rw [mem_map_subtype_rIndepComplex_one] at hσ ⊢
      rcases hσ with ⟨_, hind, hsub⟩
      refine ⟨Finset.insert_nonempty y σ, fun a ha b hb hab hadj => ?_, fun z hz => ?_⟩
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hab rfl
        · have hbw : b = w := huniq b hadj; subst hbw
          exact hind hb hxσ hx.1.ne hx.1
        · have haw : a = w := huniq a hadj.symm; subst haw
          exact hind ha hxσ hx.1.ne hx.1
        · exact hind ha hb hab hadj
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
        rcases hz with rfl | hz
        · exact fun hzF => (hF' z hzF).2 rfl
        · exact hsub hz
    have hstep := collapsesTo_deletion_vertex_of_dominated hx.2.symm (Set.toFinite _) hdom
    have hdel : deletion K {x} =
        ((G.induce (((insert x F : Finset V) : Set V)ᶜ)).rIndepComplex 1).map Subtype.val := by
      refine SetLike.ext fun σ => ?_
      rw [mem_deletion, mem_map_subtype_rIndepComplex_one, mem_map_subtype_rIndepComplex_one]
      simp only [Finset.singleton_subset_iff, Finset.coe_insert,
        Set.subset_compl_iff_disjoint_right, Set.disjoint_insert_right, Finset.mem_coe]
      tauto
    rw [← hdel]
    exact (ih hF').trans hstep

private noncomputable def induceLeafSplitIso {V : Type*} (G : SimpleGraph V) {y w : V}
    (hyw : G.Adj y w) (huniq : ∀ u : V, G.Adj y u → u = w) :
    G.induce (({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ) ≃g
      pathGraph 2 ⊕g G.induce (G.setClosedNeighborhood {w})ᶜ := by
  classical
  have hy_mem : y ∈ ({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ := Or.inl (Or.inl rfl)
  have hw_mem : w ∈ ({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ := Or.inl (Or.inr rfl)
  have hyN : y ∈ G.setClosedNeighborhood {w} :=
    mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr hyw.symm)
  have hwN : w ∈ G.setClosedNeighborhood {w} :=
    mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl rfl)
  have hcompl : ∀ z : ↑(({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ),
      z.1 ≠ y → z.1 ≠ w → z.1 ∈ (G.setClosedNeighborhood {w})ᶜ := fun z hzy hzw =>
    z.2.resolve_left fun h => h.elim hzy hzw
  refine
    { toFun := fun x =>
        if hxy : x.1 = y then Sum.inl 0
        else if hxw : x.1 = w then Sum.inl 1
        else Sum.inr ⟨x.1, hcompl x hxy hxw⟩
      invFun := fun
        | Sum.inl i => if i = 0 then ⟨y, hy_mem⟩ else ⟨w, hw_mem⟩
        | Sum.inr z => ⟨z.1, Or.inr z.2⟩
      left_inv := fun x => by
        by_cases hxy : x.1 = y
        · simp [hxy, Subtype.ext_iff]
        · by_cases hxw : x.1 = w
          · simp [hxw, hyw.ne', Subtype.ext_iff]
          · simp [hxy, hxw]
      right_inv := fun x => by
        rcases x with i | z
        · fin_cases i <;> simp [hyw.ne']
        · have hzy : z.1 ≠ y := fun h => z.2 (by rw [h]; exact hyN)
          have hzw : z.1 ≠ w := fun h => z.2 (by rw [h]; exact hwN)
          simp [hzy, hzw]
      map_rel_iff' := fun {a b} => by
        simp only [Equiv.coe_fn_mk]
        by_cases hay : a.1 = y
        · by_cases hby : b.1 = y
          · simp [hay, hby]
          · by_cases hbw : b.1 = w
            · simp [hay, hbw, hyw.ne', pathGraph_adj, hyw]
            · simp only [hay, hby, hbw, ↓reduceDIte]
              exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h), fun hadj => by
                change G.Adj a.1 b.1 at hadj; rw [hay] at hadj
                exact False.elim (hbw (huniq b.1 hadj))⟩
        · by_cases haw : a.1 = w
          · by_cases hby : b.1 = y
            · simp [haw, hby, hyw.ne', pathGraph_adj, hyw.symm]
            · by_cases hbw : b.1 = w
              · simp [haw, hbw, hyw.ne']
              · simp only [haw, hyw.ne', hby, hbw, ↓reduceDIte]
                exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h), fun hadj => by
                  change G.Adj a.1 b.1 at hadj; rw [haw] at hadj
                  exact False.elim
                    (hcompl b hby hbw (mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr hadj)))⟩
          · by_cases hby : b.1 = y
            · simp only [hay, haw, hby, ↓reduceDIte]
              exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h.symm), fun hadj => by
                change G.Adj a.1 b.1 at hadj; rw [hby] at hadj
                exact False.elim (haw (huniq a.1 hadj.symm))⟩
            · by_cases hbw : b.1 = w
              · simp only [hay, haw, hbw, hyw.ne', ↓reduceDIte]
                exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h.symm), fun hadj => by
                  change G.Adj a.1 b.1 at hadj; rw [hbw] at hadj
                  exact False.elim (hcompl a hay haw
                    (mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr hadj.symm)))⟩
              · simp [hay, haw, hby, hbw] }

private lemma collapsible_rIndepComplex_one_of_isPseudoforest_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V ≤ n → IsPseudoforest G → G.independencePolynomial.eval (-1) = 0 →
        Collapsible (G.rIndepComplex 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro V _ G hcard hG h0
    by_cases hemp : IsEmpty V
    · rw [eval_neg_one_independencePolynomial_isEmpty] at h0; omega
    · have : Nonempty V := not_isEmpty_iff.mp hemp
      by_cases hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w
      · obtain ⟨v, hv⟩ := hiso
        have hcone : IsCone (G.rIndepComplex 1) v := by
          refine ⟨rIndepComplex_one_eq_indepComplex.mpr
            ⟨Finset.singleton_nonempty v, by simp [IsIndepSet]⟩, fun σ hσ => ?_⟩
          rw [rIndepComplex_one_eq_indepComplex] at hσ ⊢
          refine ⟨Finset.insert_nonempty v σ, fun a ha b hb hab hadj => ?_⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hab rfl
          · exact hv b hadj
          · exact hv a hadj.symm
          · exact hσ.2 ha hb hab hadj
        exact hcone.collapsible (Set.toFinite _)
      · by_cases hleaf : ∃ y w : V, G.Adj y w ∧ ∀ u : V, G.Adj y u → u = w
        · obtain ⟨y, w, hyw, huniq⟩ := hleaf
          have hy_iso : ∀ u : ({w}ᶜ : Set V), ¬ (G.induce ({w}ᶜ : Set V)).Adj ⟨y, hyw.ne⟩ u :=
            fun u hadj => u.2 (huniq u.1 hadj)
          have hdel0 := eval_neg_one_independencePolynomial_eq_zero_of_isolated _ hy_iso
          have hsub := eval_neg_one_independencePolynomial_eq_sub G w
          rw [h0, hdel0, zero_sub] at hsub
          have hH0 :
              (G.induce (G.setClosedNeighborhood {w})ᶜ).independencePolynomial.eval (-1) = 0 := by
            omega
          have hcard_lt : Fintype.card ↑(G.setClosedNeighborhood {w})ᶜ < Fintype.card V :=
            Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := w)
              fun ⟨z, hz⟩ => z.2 (by rw [hz]; exact mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl rfl))
          have hHcol := ih (Fintype.card ↑(G.setClosedNeighborhood {w})ᶜ) (by omega) le_rfl
            (hG.induce _) hH0
          let F : Finset V := Finset.univ.filter fun x => G.Adj w x ∧ x ≠ y
          have hcol1 := collapsesTo_delete_neighbors_of_leaf G huniq F
            (fun x hx => (Finset.mem_filter.mp hx).2)
          have hFcompl : ((F : Set V)ᶜ) = ({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ := by
            ext v
            simp only [F, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
              mem_setClosedNeighborhood_singleton_iff, not_and, not_or]
            constructor
            · intro hv
              by_cases hvy : v = y
              · exact Or.inl (Or.inl hvy)
              · by_cases hvw : v = w
                · exact Or.inl (Or.inr hvw)
                · exact Or.inr ⟨hvw, fun hadj => hv hadj hvy⟩
            · rintro ((rfl | rfl) | ⟨_, hnad⟩) hadj hne
              · exact hne rfl
              · exact G.loopless.irrefl v hadj
              · exact hnad hadj
          have hjoin_col : Collapsible
              ((G.induce (({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ)).rIndepComplex 1) := by
            let e := induceLeafSplitIso G hyw huniq
            rw [← Collapsible.map_equiv_iff e.toEquiv]
            change Collapsible
              (((G.induce (({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ)).rIndepComplex 1).map e)
            rw [rIndepComplex_map_of_iso 1 e, rIndepComplex_sum]
            exact collapsible_join_right (Set.toFinite _) hHcol
          have hmap_col : Collapsible
              (((G.induce ((F : Set V)ᶜ)).rIndepComplex 1).map Subtype.val) := by
            rw [hFcompl]
            exact hjoin_col.map Subtype.val Subtype.val_injective
          obtain ⟨v, hv⟩ := collapsible_iff.mp hmap_col
          exact collapsible_iff.mpr ⟨v, hcol1.trans hv⟩
        · -- No isolated vertex and no leaf: every vertex has degree ≥ 2, so `G` is 2-regular.
          exfalso
          have hdeg2 : ∀ v : V, 2 ≤ G.degree v := by
            intro v
            by_contra hlt
            have hle : G.degree v ≤ 1 := by omega
            interval_cases hd : G.degree v
            · apply hiso
              refine ⟨v, fun w hadj => ?_⟩
              have hmem : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hadj
              have hcard0 : (G.neighborFinset v).card = 0 := hd
              rw [Finset.card_eq_zero] at hcard0
              rw [hcard0] at hmem
              exact Finset.notMem_empty w hmem
            · apply hleaf
              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd
              refine ⟨v, w, (mem_neighborFinset G v w).mp (by rw [hw]; simp), fun u hu => ?_⟩
              have hmem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hu
              rw [hw, Finset.mem_singleton] at hmem
              exact hmem
          have h2reg := degree_eq_two_of_isPseudoforest_of_two_le_degree hG hdeg2
          exact eval_neg_one_independencePolynomial_ne_zero_of_two_regular_aux
            (Fintype.card V) le_rfl h2reg h0

/-- For every finite pseudoforest `G`, vanishing of `I(G; -1)` implies simplicial collapsibility
of the independence complex `Ind_1(G)`. -/
theorem IsPseudoforest.collapsible_rIndepComplex_one_of_eval_neg_one_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPseudoforest G) (h0 : G.independencePolynomial.eval (-1) = 0) :
    Collapsible (G.rIndepComplex 1) :=
  collapsible_rIndepComplex_one_of_isPseudoforest_aux (Fintype.card V) le_rfl hG h0

/-! ### 3. Davis Complex Vertex-Puncturing Collapse Criterion -/

private lemma davisComplex_eq_deletion_sup_coneOn_link
    {V : Type*} {G : SimpleGraph V} [DecidableEq Gᶜ.RightAngledCoxeterGroup]
    (w : Gᶜ.RightAngledCoxeterGroup) :
    orderPrecomplex Gᶜ.davisCubes =
      deletion (orderPrecomplex Gᶜ.davisCubes) {{w}} ⊔
        coneOn (orderPrecomplex {σ | σ ∈ Gᶜ.davisCubes ∧ {w} ⊂ σ}) {w} := by
  classical
  refine SetLike.ext fun C => ?_
  change C ∈ orderPrecomplex Gᶜ.davisCubes ↔
    C ∈ deletion (orderPrecomplex Gᶜ.davisCubes) {{w}} ∨
      C ∈ coneOn (orderPrecomplex {σ | σ ∈ Gᶜ.davisCubes ∧ {w} ⊂ σ}) {w}
  simp only [mem_deletion, mem_coneOn_iff, mem_orderPrecomplex_iff, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨hCne, hCch, hCcubes⟩
    by_cases hwC : {w} ∈ C
    · right
      by_cases hCeq : C = {{w}}
      · exact Or.inr (Or.inl hCeq)
      · right; right
        refine ⟨C.erase {w}, ⟨?_, hCch.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)),
            fun σ hσ => ?_⟩, (Finset.insert_erase hwC).symm⟩
        · obtain ⟨σ, hσ⟩ := hCne
          by_cases hσw : σ = {w}
          · subst hσw
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty] at hem
            apply hCeq
            ext τ
            simp only [Finset.mem_singleton]
            refine ⟨fun hτ => ?_, fun hτ => hτ ▸ hwC⟩
            by_contra hne
            have : τ ∈ C.erase {w} := Finset.mem_erase.mpr ⟨hne, hτ⟩
            rw [hem] at this; exact Finset.notMem_empty _ this
          · exact ⟨σ, Finset.mem_erase.mpr ⟨hσw, hσ⟩⟩
        · have hσC : σ ∈ C := Finset.mem_of_mem_erase hσ
          have hσne : σ ≠ {w} := (Finset.mem_erase.mp hσ).1
          refine ⟨hCcubes σ hσC, Finset.ssubset_iff_subset_ne.mpr ⟨?_, hσne.symm⟩⟩
          rcases hCch.total (Finset.mem_coe.mpr hwC) (Finset.mem_coe.mpr hσC) with hsub | hsub
          · exact hsub
          · exfalso
            have hne := Gᶜ.nonempty_of_mem_davisCubes (hCcubes σ hσC)
            exact hσne (hne.subset_singleton_iff.mp hsub)
    · exact Or.inl ⟨⟨hCne, hCch, hCcubes⟩, hwC⟩
  · rintro (⟨h, _⟩ | ⟨hCne, hCch, hClink⟩ | rfl | ⟨D, ⟨hDne, hDch, hDlink⟩, rfl⟩)
    · exact h
    · exact ⟨hCne, hCch, fun σ hσ => (hClink σ hσ).1⟩
    · exact ⟨Finset.singleton_nonempty _, by simp, fun σ hσ => by
        rw [Finset.mem_singleton.mp hσ]; exact Gᶜ.singleton_mem_davisCubes w⟩
    · refine ⟨Finset.insert_nonempty _ _, ?_, fun σ hσ => ?_⟩
      · intro a ha b hb _
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact Or.inl le_rfl
        · exact Or.inl (hDlink b hb).2.subset
        · exact Or.inr (hDlink a ha).2.subset
        · exact hDch.total ha hb
      · rcases Finset.mem_insert.mp hσ with rfl | hσD
        · exact Gᶜ.singleton_mem_davisCubes w
        · exact (hDlink σ hσD).1

/-- Face-poset equivalence between `G.rIndepComplex 1` and `Gᶜ.cliqueComplex`. -/
private def rIndepFaceEquivCliqueFace {V : Type*} (G : SimpleGraph V) :
    TauCeti.SetLike.Face (G.rIndepComplex 1) ≃o {S : Finset V // S ∈ Gᶜ.cliqueComplex} where
  toFun σ := ⟨σ.1, SimpleGraph.mem_cliqueComplex_iff.mpr (by
    have hσ := rIndepComplex_one_eq_indepComplex.mp σ.2
    refine ⟨hσ.1, fun a ha b hb hab => ?_⟩
    exact ⟨hab, hσ.2 ha hb hab⟩)⟩
  invFun S := ⟨S.1, rIndepComplex_one_eq_indepComplex.mpr (by
    have hS := SimpleGraph.mem_cliqueComplex_iff.mp S.2
    refine ⟨hS.1, fun a ha b hb hab hadj => (hS.2 ha hb hab).2 hadj⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The vertex link `orderPrecomplex {σ | σ ∈ Gᶜ.davisCubes ∧ {w} ⊂ σ}` in the Davis complex
`D_{Gᶜ}` is an injective image of the first barycentric subdivision of `Ind_1(G)`. -/
private lemma davisVertexLink_eq_map_barycentricSubdivision
    {V : Type*} (G : SimpleGraph V) [DecidableEq Gᶜ.RightAngledCoxeterGroup]
    (w : Gᶜ.RightAngledCoxeterGroup) :
    ∃ (f : TauCeti.SetLike.Face (G.rIndepComplex 1) → Finset Gᶜ.RightAngledCoxeterGroup),
      Function.Injective f ∧
      ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (G.rIndepComplex 1)).toPreAbstractSimplicialComplex).map f =
        orderPrecomplex {σ | σ ∈ Gᶜ.davisCubes ∧ {w} ⊂ σ} := by
  classical
  let e := (rIndepFaceEquivCliqueFace G).trans (Gᶜ.davisVertexLinkOrderIso w).symm
  let f : TauCeti.SetLike.Face (G.rIndepComplex 1) → Finset Gᶜ.RightAngledCoxeterGroup :=
    fun σ => (e σ).1
  have hfinj : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨f, hfinj, SetLike.ext fun C => ?_⟩
  rw [mem_map_iff, mem_orderPrecomplex_iff]
  constructor
  · rintro ⟨D, hD, rfl⟩
    change D ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (G.rIndepComplex 1) at hD
    rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hD
    refine ⟨hD.1.image _, fun x hx y hy _ => ?_, fun σ hσ => ?_⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      rcases hD.2.total ha hb with hab | hba
      · exact Or.inl (e.map_rel_iff.mpr hab)
      · exact Or.inr (e.map_rel_iff.mpr hba)
    · rcases Finset.mem_image.mp hσ with ⟨a, _, rfl⟩
      exact (e a).2
  · rintro ⟨hCne, hCch, hClink⟩
    let D : Finset (TauCeti.SetLike.Face (G.rIndepComplex 1)) :=
      C.attach.image (fun σ => e.symm ⟨σ.1, hClink σ.1 σ.2⟩)
    refine ⟨D, ?_, ?_⟩
    · change D ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (G.rIndepComplex 1)
      rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
      refine ⟨?_, fun x hx y hy _ => ?_⟩
      · rcases hCne with ⟨σ, hσ⟩
        exact ⟨e.symm ⟨σ, hClink σ hσ⟩,
          Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩⟩
      · simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
          true_and, Subtype.exists] at hx hy
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        rcases hCch.total (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) with hab | hba
        · exact Or.inl (e.symm.map_rel_iff.mpr hab)
        · exact Or.inr (e.symm.map_rel_iff.mpr hba)
    · ext σ
      simp only [D, f, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨τ, hτ⟩, rfl⟩, rfl⟩
        simpa using hτ
      · intro hσ
        exact ⟨e.symm ⟨σ, hClink σ hσ⟩, ⟨⟨σ, hσ⟩, rfl⟩, by simp⟩

/-- Collapsing the Davis complex `D_{Gᶜ}` onto its vertex-puncturing `deletion D_{Gᶜ} {{w}}`
always forces the geometric realization `|Ind_1(G)|` to be contractible (for ANY finite graph `G`). -/
theorem contractibleSpace_realization_of_davisComplex_collapsesTo_deletion
    {V : Type*} [Fintype V] {G : SimpleGraph V} (w : Gᶜ.RightAngledCoxeterGroup)
    (hcol : CollapsesTo (orderPrecomplex Gᶜ.davisCubes)
      (deletion (orderPrecomplex Gᶜ.davisCubes) {{w}})) :
    ContractibleSpace
      (AbstractSimplicialComplex.Realization (G.rIndepAbstractComplex (le_refl 1))) := by
  classical
  let D := orderPrecomplex Gᶜ.davisCubes
  let X := deletion D {{w}}
  let L := orderPrecomplex {σ | σ ∈ Gᶜ.davisCubes ∧ {w} ⊂ σ}
  have hLX : L ≤ X := fun C hC =>
    mem_deletion.mpr ⟨⟨hC.1, hC.2.1, fun σ hσ => (hC.2.2 σ hσ).1⟩,
      fun hsub => (hC.2.2 {w} (Finset.singleton_subset_iff.mp hsub)).2.ne rfl⟩
  have hwX : ({{w}} : Finset (Finset Gᶜ.RightAngledCoxeterGroup)) ∉ X :=
    fun h => (mem_deletion.mp h).2 Finset.Subset.rfl
  have hD : D = X ⊔ coneOn L {w} := davisComplex_eq_deletion_sup_coneOn_link w
  change D.CollapsesTo X at hcol
  rw [hD] at hcol
  have hcolL : Collapsible L := (collapsesTo_sup_coneOn_iff hLX hwX).mp hcol
  obtain ⟨f, hfinj, hfmap⟩ := davisVertexLink_eq_map_barycentricSubdivision G w
  dsimp only [L] at hcolL
  rw [← hfmap] at hcolL
  have hcolSd : Collapsible
      ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (G.rIndepComplex 1)).toPreAbstractSimplicialComplex) :=
    (Collapsible.map_iff_of_injective _ hfinj).mp hcolL
  have hcontrSd : ContractibleSpace
      (AbstractSimplicialComplex.Realization
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          (G.rIndepAbstractComplex (le_refl 1)).toPreAbstractSimplicialComplex)) :=
    hcolSd.contractibleSpace_realization
  let e := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
    (G.rIndepAbstractComplex (le_refl 1))
  exact e.contractibleSpace_iff.mp hcontrSd

/-- **Main Theorem (Polynomial Criterion for Vertex-Puncturing Collapses of Davis Complexes over
Pseudoforests)**:
Let `G` be a finite pseudoforest (every induced subgraph on `S` has at most `|S|` edges, i.e.,
every connected component has at most one cycle), and let `D_{Gᶜ} = orderPrecomplex Gᶜ.davisCubes`
be the Davis complex of the Right-Angled Coxeter Group `W_{Gᶜ}`.
Then for every group element `w : Gᶜ.RightAngledCoxeterGroup`, `D_{Gᶜ}` simplicially collapses
onto the vertex-punctured Davis complex `deletion D_{Gᶜ} {{w}}` if and only if the independence
polynomial of `G` vanishes at `-1`. -/
theorem davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsPseudoforest G)
    (w : Gᶜ.RightAngledCoxeterGroup) :
    CollapsesTo (orderPrecomplex Gᶜ.davisCubes)
      (deletion (orderPrecomplex Gᶜ.davisCubes) {{w}}) ↔
      G.independencePolynomial.eval (-1) = 0 := by
  classical
  constructor
  · intro hcol
    have : ContractibleSpace
        (AbstractSimplicialComplex.Realization (G.rIndepAbstractComplex (le_refl 1))) :=
      contractibleSpace_realization_of_davisComplex_collapsesTo_deletion w hcol
    exact G.eval_neg_one_independencePolynomial_eq_zero_of_contractibleSpace
  · intro h0
    have hcolG : Collapsible (G.rIndepComplex 1) :=
      hG.collapsible_rIndepComplex_one_of_eval_neg_one_eq_zero h0
    have hcolSd : Collapsible
        ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          (G.rIndepComplex 1)).toPreAbstractSimplicialComplex) :=
      hcolG.barycentricSubdivision
    obtain ⟨f, hfinj, hfmap⟩ := davisVertexLink_eq_map_barycentricSubdivision G w
    have hcolL : Collapsible (orderPrecomplex {σ | σ ∈ Gᶜ.davisCubes ∧ {w} ⊂ σ}) := by
      rw [← hfmap]
      exact hcolSd.map f hfinj
    let X := deletion (orderPrecomplex Gᶜ.davisCubes) {{w}}
    let L := orderPrecomplex {σ | σ ∈ Gᶜ.davisCubes ∧ {w} ⊂ σ}
    have hLX : L ≤ X := fun C hC =>
      mem_deletion.mpr ⟨⟨hC.1, hC.2.1, fun σ hσ => (hC.2.2 σ hσ).1⟩,
        fun hsub => (hC.2.2 {w} (Finset.singleton_subset_iff.mp hsub)).2.ne rfl⟩
    have hwX : ({{w}} : Finset (Finset Gᶜ.RightAngledCoxeterGroup)) ∉ X :=
      fun h => (mem_deletion.mp h).2 Finset.Subset.rfl
    change (orderPrecomplex Gᶜ.davisCubes).CollapsesTo X
    rw [davisComplex_eq_deletion_sup_coneOn_link w]
    exact (collapsesTo_sup_coneOn_iff hLX hwX).mpr hcolL

/-! ### 4. Concrete Witnesses and Boundary Counterexample -/

/-- A genuinely cyclic pseudoforest on 5 vertices: triangle `0-1-2` with pendant edges `0-3` and
`1-4` (`|V| = 5`, `|E| = 5`, unicyclic, `I(G; x) = 1 + 5x + 5x² + x³`, `I(G; -1) = 0`). -/
def cyclicWitness : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b =>
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4)

instance : DecidableRel cyclicWitness.Adj := by
  unfold cyclicWitness SimpleGraph.fromRel
  infer_instance

private lemma not_isAcyclic_cyclicWitness : ¬ cyclicWitness.IsAcyclic := by
  intro hacyc
  have h01 : cyclicWitness.Adj 0 1 := by decide
  have h12 : cyclicWitness.Adj 1 2 := by decide
  have h20 : cyclicWitness.Adj 2 0 := by decide
  let c : cyclicWitness.Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  exact hacyc c (by
    refine Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk ?_) ?_) ?_
    · simp [c]
    · simp [c]
    · simp [c])

private lemma isPseudoforest_cyclicWitness : IsPseudoforest cyclicWitness := by
  intro S
  have hcard : (cyclicWitness.induce (S : Set (Fin 5))).edgeSet.ncard =
      (cyclicWitness.induce (S : Set (Fin 5))).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcard]
  clear hcard
  revert S
  decide

private lemma eval_neg_one_cyclicWitness :
    cyclicWitness.independencePolynomial.eval (-1) = 0 := by
  rw [SimpleGraph.independencePolynomial_def, Polynomial.eval_finsetSum]
  have h : (∑ I ∈ cyclicWitness.indepFinsets,
      Polynomial.eval (-1 : ℤ) (Polynomial.X ^ I.card)) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin 5) =>
        ∀ a ∈ I, ∀ b ∈ I, ¬ cyclicWitness.Adj a b), (-1 : ℤ) ^ I.card := by
    refine Finset.sum_congr ?_ (fun I _ => by simp)
    ext I
    rw [SimpleGraph.mem_indepFinsets, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe]
    constructor
    · intro h a ha b hb hadj
      exact h ha hb hadj.ne hadj
    · intro h a ha b hb _ hadj
      exact h a ha b hb hadj
  rw [h]
  decide

/-- **Positive genuinely cyclic witness**: `cyclicWitness` contains a triangle (not a forest!),
is a pseudoforest, and has `I(G; -1) = 0`, so the infinite Davis complex `D_{Gᶜ}` collapses onto
`deletion D_{Gᶜ} {{1}}`. -/
example :
    ¬ cyclicWitness.IsAcyclic ∧
    CollapsesTo (orderPrecomplex cyclicWitnessᶜ.davisCubes)
      (deletion (orderPrecomplex cyclicWitnessᶜ.davisCubes) {{(1 : cyclicWitnessᶜ.RightAngledCoxeterGroup)}}) :=
  ⟨not_isAcyclic_cyclicWitness,
    (davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero isPseudoforest_cyclicWitness 1).mpr
      eval_neg_one_cyclicWitness⟩

/-- **Negative pseudoforest witness**: `K₃ = C₃` (`⊤ : SimpleGraph (Fin 3)`) is a pseudoforest
with `I(C₃; -1) = -2 ≠ 0`, so `D_{C₃ᶜ}` does NOT collapse onto `deletion D_{C₃ᶜ} {{1}}`. -/
example :
    ¬ CollapsesTo (orderPrecomplex (⊤ : SimpleGraph (Fin 3))ᶜ.davisCubes)
      (deletion (orderPrecomplex (⊤ : SimpleGraph (Fin 3))ᶜ.davisCubes)
        {{(1 : (⊤ : SimpleGraph (Fin 3))ᶜ.RightAngledCoxeterGroup)}}) := by
  have hpf : IsPseudoforest (⊤ : SimpleGraph (Fin 3)) := by
    intro S
    have hcard : ((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))).edgeSet.ncard =
        ((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hcard]
    clear hcard
    revert S
    decide
  rw [davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero hpf 1]
  rw [SimpleGraph.independencePolynomial_def, Polynomial.eval_finsetSum]
  have h : (∑ I ∈ (⊤ : SimpleGraph (Fin 3)).indepFinsets,
      Polynomial.eval (-1 : ℤ) (Polynomial.X ^ I.card)) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin 3) =>
        ∀ a ∈ I, ∀ b ∈ I, ¬ (⊤ : SimpleGraph (Fin 3)).Adj a b), (-1 : ℤ) ^ I.card := by
    refine Finset.sum_congr ?_ (fun I _ => by simp)
    ext I
    rw [SimpleGraph.mem_indepFinsets, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe]
    constructor
    · intro h a ha b hb hadj; exact h ha hb hadj.ne hadj
    · intro h a ha b hb _ hadj; exact h a ha b hb hadj
  rw [h]
  decide

/-- The **bowtie graph** on 5 vertices: two triangles `{0, 1, 2}` and `{0, 3, 4}` sharing vertex
`0` (`|V| = 5`, `|E| = 6 = |V| + 1`). -/
def bowtieGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b =>
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
    (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨ (a = 3 ∧ b = 4)

instance : DecidableRel bowtieGraph.Adj := by
  unfold bowtieGraph SimpleGraph.fromRel
  infer_instance

private lemma not_isPseudoforest_bowtieGraph : ¬ IsPseudoforest bowtieGraph := by
  intro hpf
  have h := hpf Finset.univ
  have hcard : (bowtieGraph.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).edgeSet.ncard =
      (bowtieGraph.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcard] at h
  exact absurd h (by decide)

private lemma eval_neg_one_bowtieGraph :
    bowtieGraph.independencePolynomial.eval (-1) = 0 := by
  rw [SimpleGraph.independencePolynomial_def, Polynomial.eval_finsetSum]
  have h : (∑ I ∈ bowtieGraph.indepFinsets,
      Polynomial.eval (-1 : ℤ) (Polynomial.X ^ I.card)) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin 5) =>
        ∀ a ∈ I, ∀ b ∈ I, ¬ bowtieGraph.Adj a b), (-1 : ℤ) ^ I.card := by
    refine Finset.sum_congr ?_ (fun I _ => by simp)
    ext I
    rw [SimpleGraph.mem_indepFinsets, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe]
    constructor
    · intro h a ha b hb hadj; exact h ha hb hadj.ne hadj
    · intro h a ha b hb _ hadj; exact h a ha b hb hadj
  rw [h]
  decide

/-- **Sharpness / Boundary Counterexample (Bowtie Graph)**:
The bowtie graph violates the pseudoforest bound by just 1 edge (`|V| = 5`, `|E| = 6`) and
satisfies `I(bowtie; -1) = 1 - 5 + 4 = 0`, yet its Davis complex `D_{bowtieᶜ}` does NOT collapse
onto `deletion D_{bowtieᶜ} {{w}}` for any `w`, because vertex `0` is universal in `bowtieGraph`
and therefore isolated in `Ind_1(bowtieGraph)`, making `|Ind_1(bowtieGraph)|` disconnected. -/
theorem bowtieGraph_not_davisComplex_collapsesTo_deletion
    (w : bowtieGraphᶜ.RightAngledCoxeterGroup) :
    ¬ IsPseudoforest bowtieGraph ∧
    bowtieGraph.independencePolynomial.eval (-1) = 0 ∧
    ¬ CollapsesTo (orderPrecomplex bowtieGraphᶜ.davisCubes)
      (deletion (orderPrecomplex bowtieGraphᶜ.davisCubes) {{w}}) := by
  refine ⟨not_isPseudoforest_bowtieGraph, eval_neg_one_bowtieGraph, fun hcol => ?_⟩
  have hcontr : ContractibleSpace
      (AbstractSimplicialComplex.Realization (bowtieGraph.rIndepAbstractComplex (le_refl 1))) :=
    contractibleSpace_realization_of_davisComplex_collapsesTo_deletion w hcol
  -- Vertex `0` is adjacent to every other vertex in `bowtieGraph`, so any face containing `0`
  -- must be `{0}`. Hence the continuous coordinate `x ↦ x.1 0` takes only values `0` and `1`
  -- on the realization, contradicting connectedness of a contractible space.
  let K := bowtieGraph.rIndepAbstractComplex (le_refl 1)
  have h0_iso : ∀ σ ∈ K, (0 : Fin 5) ∈ σ → σ = {0} := by
    intro σ hσ h0σ
    have hind := (rIndepComplex_one_eq_indepComplex.mp hσ).2
    ext v
    simp only [Finset.mem_singleton]
    refine ⟨fun hv => ?_, fun hv => hv ▸ h0σ⟩
    by_contra hv0
    have hadj : bowtieGraph.Adj 0 v := by
      fin_cases v <;> first | exact absurd rfl hv0 | decide
    exact hind h0σ hv (Ne.symm hv0) hadj
  have hval01 : ∀ x : AbstractSimplicialComplex.Realization K, x.1 0 = 0 ∨ x.1 0 = 1 := by
    intro x
    obtain ⟨σ, hσ, hx⟩ := AbstractSimplicialComplex.mem_realization_iff.mp x.2
    by_cases h0s : (0 : Fin 5) ∈ σ
    · right
      have hsup : σ = {0} := h0_iso σ hσ h0s
      have hx' : x.1 ∈ convexHull ℝ ({Finsupp.single (0 : Fin 5) (1 : ℝ)} : Set (Fin 5 →₀ ℝ)) := by
        simpa [hsup] using hx
      rw [convexHull_singleton, Set.mem_singleton_iff] at hx'
      rw [hx']
      simp
    · left
      have hmem0 : x.1 ∈ {y : Fin 5 →₀ ℝ | y 0 = 0} := by
        refine convexHull_min (fun y hy => ?_) ?_ hx
        · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
          rcases hy with ⟨v, hv, rfl⟩
          have hv0 : v ≠ 0 := fun h => h0s (h ▸ hv)
          exact Finsupp.single_eq_of_ne hv0.symm
        · intro y hy z hz a b _ _ _
          simp only [Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hy hz ⊢
          rw [hy, hz, mul_zero, mul_zero, add_zero]
      exact hmem0
  -- Construct two points in `Realization K`: vertex `0` (with coord 1) and vertex `1` (with coord 0).
  have hmem0 : ({0} : Finset (Fin 5)) ∈ K :=
    rIndepComplex_one_eq_indepComplex.mpr ⟨Finset.singleton_nonempty 0, by simp [IsIndepSet]⟩
  have hmem1 : ({1} : Finset (Fin 5)) ∈ K :=
    rIndepComplex_one_eq_indepComplex.mpr ⟨Finset.singleton_nonempty 1, by simp [IsIndepSet]⟩
  let p0 : AbstractSimplicialComplex.Realization K :=
    ⟨Finsupp.single 0 1,
      AbstractSimplicialComplex.mem_realization_iff.mpr
        ⟨{0}, hmem0, subset_convexHull ℝ _ (by simp)⟩⟩
  let p1 : AbstractSimplicialComplex.Realization K :=
    ⟨Finsupp.single 1 1,
      AbstractSimplicialComplex.mem_realization_iff.mpr
        ⟨{1}, hmem1, subset_convexHull ℝ _ (by simp)⟩⟩
  have hcont : Continuous (fun x : AbstractSimplicialComplex.Realization K => x.1 0) :=
    (continuous_apply 0).comp (AbstractSimplicialComplex.continuous_realization_coe K)
  have hconn : IsPreconnected (Set.range (fun x : AbstractSimplicialComplex.Realization K => x.1 0)) :=
    isPreconnected_univ.image _ hcont.continuousOn |> fun h => by simpa using h
  have hsub : Set.range (fun x : AbstractSimplicialComplex.Realization K => x.1 0) ⊆
      Set.Iio (1 / 2 : ℝ) ∪ Set.Ioi (1 / 2 : ℝ) := by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rcases hval01 x with h | h <;> rw [h]
    · left; norm_num
    · right; norm_num
  have hne1 : (Set.range (fun x : AbstractSimplicialComplex.Realization K => x.1 0) ∩
      Set.Iio (1 / 2 : ℝ)).Nonempty :=
    ⟨0, ⟨p1, by simp [p1]⟩, by norm_num⟩
  have hne2 : (Set.range (fun x : AbstractSimplicialComplex.Realization K => x.1 0) ∩
      Set.Ioi (1 / 2 : ℝ)).Nonempty :=
    ⟨1, ⟨p0, by simp [p0]⟩, by norm_num⟩
  have hboth := hconn (Set.Iio (1 / 2 : ℝ)) (Set.Ioi (1 / 2 : ℝ))
    isOpen_Iio isOpen_Ioi hsub hne1 hne2
  obtain ⟨r, ⟨_, hr1, hr2⟩⟩ := hboth
  exact lt_asymm (Set.mem_Iio.mp hr1) (Set.mem_Ioi.mp hr2)

example :
    ¬ IsPseudoforest bowtieGraph ∧
    bowtieGraph.independencePolynomial.eval (-1) = 0 ∧
    ¬ CollapsesTo (orderPrecomplex bowtieGraphᶜ.davisCubes)
      (deletion (orderPrecomplex bowtieGraphᶜ.davisCubes)
        {{(1 : bowtieGraphᶜ.RightAngledCoxeterGroup)}}) :=
  bowtieGraph_not_davisComplex_collapsesTo_deletion 1

end Discovery

#print axioms Discovery.IsPseudoforest.collapsible_rIndepComplex_one_of_eval_neg_one_eq_zero
#print axioms Discovery.davisComplex_collapsesTo_deletion_iff_eval_neg_one_eq_zero
#print axioms Discovery.bowtieGraph_not_davisComplex_collapsesTo_deletion
