import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for 0-Hyperbolic Graph Comparison Classification
Inline minimal definitions (adapted from `PaperLib/Topology/MetricSpace/GraphComparison/Basic.lean`,
self-contained on pure `Mathlib.*`).
-/

open scoped BigOperators

/-- Graph comparison `MeetsComparison Γ X`: every map `V → X` admits a finite-dimensional
Euclidean model shrinking `Γ`-edges and expanding `Γ`-non-edges. -/
def MeetsComparison {V : Type*} (Γ : SimpleGraph V) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ f : V → X, ∃ d : ℕ, ∃ g : V → EuclideanSpace ℝ (Fin d),
    (∀ u v, Γ.Adj u v → dist (g u) (g v) ≤ dist (f u) (f v)) ∧
    (∀ u v, u ≠ v → ¬ Γ.Adj u v → dist (f u) (f v) ≤ dist (g u) (g v))

/-- 1-dimensional graph comparison (`ℝ`-valued Euclidean model). -/
def MeetsComparison1D {V : Type*} (Γ : SimpleGraph V) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ f : V → X, ∃ g : V → ℝ,
    (∀ u v, Γ.Adj u v → dist (g u) (g v) ≤ dist (f u) (f v)) ∧
    (∀ u v, u ≠ v → ¬ Γ.Adj u v → dist (f u) (f v) ≤ dist (g u) (g v))

/-- Gromov 0-hyperbolic (four-point) condition. -/
def IsZeroHyperbolic (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ a b c d : X, dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c)

/-- Connected-block fusion minor `H ≺ G`. -/
def HasFusionMinor {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  ∃ S : U → Set V,
    (∀ u, (S u).Nonempty) ∧
    (∀ u₁ u₂, u₁ ≠ u₂ → Disjoint (S u₁) (S u₂)) ∧
    (∀ u, (G.induce (S u)).Connected) ∧
    (∀ u₁ u₂, H.Adj u₁ u₂ → ∃ v₁ ∈ S u₁, ∃ v₂ ∈ S u₂, G.Adj v₁ v₂) ∧
    (∀ u₁ u₂, u₁ ≠ u₂ → ¬ H.Adj u₁ u₂ → ∃ v₁ ∈ S u₁, ∃ v₂ ∈ S u₂, ¬ G.Adj v₁ v₂)

/-- The 4-point unit tripod metric space (center `0`, leaves `1, 2, 3`). -/
@[ext]
structure UnitTripod where
  val : Fin 4
  deriving DecidableEq, Fintype

noncomputable def tripodDist (x y : UnitTripod) : ℝ :=
  if x.val = y.val then 0
  else if x.val = 0 ∨ y.val = 0 then 1
  else 2

lemma tripodDist_nonneg (x y : UnitTripod) : 0 ≤ tripodDist x y := by
  unfold tripodDist
  split_ifs <;> norm_num

lemma tripodDist_self (x : UnitTripod) : tripodDist x x = 0 := by
  simp [tripodDist]

lemma tripodDist_comm (x y : UnitTripod) : tripodDist x y = tripodDist y x := by
  unfold tripodDist
  by_cases h : x.val = y.val
  · simp [h]
  · have h' : y.val ≠ x.val := Ne.symm h
    simp [h, h', or_comm]

lemma tripodDist_eq_zero {x y : UnitTripod} : tripodDist x y = 0 → x = y := by
  unfold tripodDist
  split_ifs with h
  · intro _; ext; exact congrArg Fin.val h
  · intro h1; norm_num at h1
  · intro h2; norm_num at h2

lemma tripodDist_triangle (x y z : UnitTripod) :
    tripodDist x z ≤ tripodDist x y + tripodDist y z := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [tripodDist] <;> norm_num

noncomputable instance : MetricSpace UnitTripod where
  dist := tripodDist
  dist_self := tripodDist_self
  dist_comm := tripodDist_comm
  dist_triangle := tripodDist_triangle
  eq_of_dist_eq_zero := tripodDist_eq_zero

/-- The infinite 3-ray metric tripod (three copies of `[0, ∞)` glued at `0`). -/
abbrev Tripod := Unit ⊕ (Fin 3 × {r : ℝ // 0 < r})

noncomputable def fullTripodDist (x y : Tripod) : ℝ :=
  match x, y with
  | .inl (), .inl () => 0
  | .inl (), .inr (_, r) => r.1
  | .inr (_, r), .inl () => r.1
  | .inr (i, r), .inr (j, s) => if i = j then |r.1 - s.1| else r.1 + s.1

lemma fullTripodDist_self (x : Tripod) : fullTripodDist x x = 0 := by
  rcases x with ⟨⟩ | ⟨i, r⟩ <;> simp [fullTripodDist]

lemma fullTripodDist_comm (x y : Tripod) : fullTripodDist x y = fullTripodDist y x := by
  rcases x with ⟨⟩ | ⟨i, r⟩ <;> rcases y with ⟨⟩ | ⟨j, s⟩ <;> simp [fullTripodDist]
  · by_cases h : i = j
    · subst h; simp [abs_sub_comm]
    · simp [h, Ne.symm h, add_comm]

lemma fullTripodDist_eq_zero {x y : Tripod} (h : fullTripodDist x y = 0) : x = y := by
  rcases x with ⟨⟩ | ⟨i, r⟩ <;> rcases y with ⟨⟩ | ⟨j, s⟩ <;> simp [fullTripodDist] at h
  · rfl
  · linarith [s.2]
  · linarith [r.2]
  · split_ifs at h with hij
    · subst hij
      have hrs : r = s := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h))
      rw [hrs]
    · linarith [r.2, s.2]

lemma fullTripodDist_triangle (x y z : Tripod) :
    fullTripodDist x z ≤ fullTripodDist x y + fullTripodDist y z := by
  rcases x with ⟨⟩ | ⟨i, r⟩ <;> rcases y with ⟨⟩ | ⟨j, s⟩ <;> rcases z with ⟨⟩ | ⟨k, t⟩ <;>
    simp [fullTripodDist]
  · linarith [s.2]
  · split_ifs
    · have := abs_le.mp (le_refl |s.1 - t.1|); linarith
    · linarith [s.2]
  · split_ifs
    · rw [abs_le]; constructor <;> linarith [r.2, t.2]
    · exact le_refl _
  · split_ifs
    · have := abs_le.mp (le_refl |r.1 - s.1|); linarith
    · linarith [s.2]
  · split_ifs with hik hij hjk
    · exact abs_sub_le r.1 s.1 t.1
    · exfalso; subst_vars; contradiction
    · exfalso; subst_vars; contradiction
    · rw [abs_le]; constructor <;> linarith [r.2, s.2, t.2]
    · exfalso; subst_vars; contradiction
    · have := abs_le.mp (le_refl |r.1 - s.1|); linarith [t.2]
    · have := abs_le.mp (le_refl |s.1 - t.1|); linarith [r.2]
    · linarith [s.2]

noncomputable instance : MetricSpace Tripod where
  dist := fullTripodDist
  dist_self := fullTripodDist_self
  dist_comm := fullTripodDist_comm
  dist_triangle := fullTripodDist_triangle
  eq_of_dist_eq_zero := fullTripodDist_eq_zero

/-- The tripod graph `K_{1,3}` on `Fin 4` with center `0`. -/
def tripodGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by rintro u v (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [h]⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h rfl⟩

/-- Finite `ℓ₂`-product of pseudo-metric spaces. -/
@[ext]
structure L2Prod {ι : Type*} (X : ι → Type*) where
  toFun : ∀ i, X i

noncomputable def l2Dist {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y : L2Prod X) : ℝ :=
  Real.sqrt (∑ i : ι, dist (x.toFun i) (y.toFun i) ^ 2)

lemma l2Dist_self {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x : L2Prod X) : l2Dist x x = 0 := by
  simp [l2Dist]

lemma l2Dist_comm {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y : L2Prod X) : l2Dist x y = l2Dist y x := by
  simp only [l2Dist, dist_comm]

lemma l2Dist_triangle {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y z : L2Prod X) :
    l2Dist x z ≤ l2Dist x y + l2Dist y z := by
  unfold l2Dist
  let a : EuclideanSpace ℝ ι := (WithLp.equiv 2 (ι → ℝ)).symm (fun i => dist (x.toFun i) (y.toFun i))
  let b : EuclideanSpace ℝ ι := (WithLp.equiv 2 (ι → ℝ)).symm (fun i => dist (y.toFun i) (z.toFun i))
  have h1 : ∑ i : ι, dist (x.toFun i) (z.toFun i) ^ 2 ≤ ∑ i : ι, (a i + b i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have htri : dist (x.toFun i) (z.toFun i) ≤ a i + b i := dist_triangle _ _ _
    have hnn : 0 ≤ dist (x.toFun i) (z.toFun i) := dist_nonneg
    nlinarith
  have h2 : Real.sqrt (∑ i : ι, (a i + b i) ^ 2) = ‖a + b‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [a, b, Real.norm_eq_abs]
  have h3 : ‖a‖ = Real.sqrt (∑ i : ι, dist (x.toFun i) (y.toFun i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [a, Real.norm_eq_abs]
  have h4 : ‖b‖ = Real.sqrt (∑ i : ι, dist (y.toFun i) (z.toFun i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b, Real.norm_eq_abs]
  calc Real.sqrt (∑ i : ι, dist (x.toFun i) (z.toFun i) ^ 2)
      ≤ Real.sqrt (∑ i : ι, (a i + b i) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖a + b‖ := h2
    _ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    _ = Real.sqrt (∑ i : ι, dist (x.toFun i) (y.toFun i) ^ 2) +
        Real.sqrt (∑ i : ι, dist (y.toFun i) (z.toFun i) ^ 2) := by rw [h3, h4]

noncomputable instance {ι : Type*} [Fintype ι] (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] :
    PseudoMetricSpace (L2Prod X) where
  dist := l2Dist
  dist_self := l2Dist_self
  dist_comm := l2Dist_comm
  dist_triangle := l2Dist_triangle

/-! ## The Five Graph Classes -/

/-- Class (A): Trivial multipath (Lebedeva–Petrunin 2022). -/
def IsTrivialMultipath {V : Type*} [Fintype V] (Γ : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (ℓ : V → Fin (m + 1)),
    Function.Surjective ℓ ∧
    (∀ u v, Γ.Adj u v ↔ u ≠ v ∧ |(ℓ u : ℤ) - (ℓ v : ℤ)| ≤ 1) ∧
    let k : Fin (m + 1) → ℕ := fun i => (Finset.univ.filter (fun v => ℓ v = i)).card
    m ≤ 1 ∨
    (m = 2 ∧ (k 0 = 1 ∨ k 1 = 1 ∨ k 2 = 1)) ∨
    (m = 3 ∧ (k 1 = 1 ∨ k 2 = 1)) ∨
    (4 ≤ m ∧ ∀ i : Fin (m + 1), 2 ≤ i.val → i.val ≤ m - 2 → k i = 1)

/-- Cycle graph `C_n` on `Fin n`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i - j : Fin n).val = 1 ∨ (j - i : Fin n).val = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Class (B): Cycle graph `C_n` for `n ≥ 4`. -/
def IsCycleGraph {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 4 ≤ n ∧ Nonempty (Γ ≃g cycleGraph n)

/-- Join `K_m ∨ C_4` on `Fin 4 ⊕ Fin m`. -/
def kmJoinC4 (m : ℕ) : SimpleGraph (Fin 4 ⊕ Fin m) where
  Adj u v := match u, v with
    | .inl i, .inl j => (cycleGraph 4).Adj i j
    | .inr i, .inr j => i ≠ j
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨by intro u v h; cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm, ne_comm]⟩
  loopless := ⟨by intro u h; cases u <;> simp_all⟩

/-- Class (C): `K_m ∨ C_4` for `m ≥ 1`. -/
def IsKmJoinC4 {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nonempty (Γ ≃g kmJoinC4 m)

/-- Complement of `K_2 ⊔ K_{1,m}` on `Fin 2 ⊕ Fin (m + 1)`. -/
def compK2DisjK1m (m : ℕ) : SimpleGraph (Fin 2 ⊕ Fin (m + 1)) where
  Adj u v := u ≠ v ∧ ¬ (
    (u = .inl 0 ∧ v = .inl 1) ∨ (u = .inl 1 ∧ v = .inl 0) ∨
    (u = .inr 0 ∧ ∃ j : Fin (m + 1), j ≠ 0 ∧ v = .inr j) ∨
    (v = .inr 0 ∧ ∃ j : Fin (m + 1), j ≠ 0 ∧ u = .inr j))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (by rcases h' with h' | h' | h' | h' <;> simp [h'])⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Class (D): Complement of `K_2 ⊔ K_{1,m}` for `m ≥ 2`. -/
def IsCompK2DisjK1m {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (Γ ≃g compK2DisjK1m m)

/-- Cross-polytope (octahedral) graph `O_k = \overline{k K_2}` on `Fin k × Fin 2`. -/
def octahedron (k : ℕ) : SimpleGraph (Fin k × Fin 2) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Class (E): Octahedron `O_3`. -/
def IsOctahedron3 {V : Type*} (Γ : SimpleGraph V) : Prop :=
  Nonempty (Γ ≃g octahedron 3)

/-- `K_1 ∨ O_3` on `Unit ⊕ (Fin 3 × Fin 2)`. -/
def k1JoinO3 : SimpleGraph (Unit ⊕ (Fin 3 × Fin 2)) where
  Adj u v := match u, v with
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr a, .inr b => (octahedron 3).Adj a b
  symm := ⟨by intro u v h; cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by intro u h; cases u <;> simp_all⟩

/-- `K_1 ∨ P_4` on `Unit ⊕ Fin 4`. -/
def k1JoinP4 : SimpleGraph (Unit ⊕ Fin 4) where
  Adj u v := match u, v with
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => |(i.val : ℤ) - (j.val : ℤ)| = 1
  symm := ⟨by
    intro u v h; cases u <;> cases v <;> simp_all
    rwa [abs_sub_comm]⟩
  loopless := ⟨by intro u h; cases u <;> simp_all⟩

/-- `K_{2,2,2}` multipath `k = (2, 2, 2)` on `Fin 3 × Fin 2`. -/
def k222 : SimpleGraph (Fin 3 × Fin 2) where
  Adj u v := u ≠ v ∧ |(u.1.val : ℤ) - (v.1.val : ℤ)| ≤ 1
  symm := ⟨by intro u v ⟨hne, h⟩; exact ⟨hne.symm, by rwa [abs_sub_comm]⟩⟩
  loopless := ⟨by intro u ⟨h, _⟩; exact h rfl⟩

/-- Union of the five graph classes. -/
def InFiveClasses {V : Type*} [Fintype V] (Γ : SimpleGraph V) : Prop :=
  IsTrivialMultipath Γ ∨ IsCycleGraph Γ ∨ IsKmJoinC4 Γ ∨ IsCompK2DisjK1m Γ ∨ IsOctahedron3 Γ
