import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import HelperBase
import HelperGraph

/-!
# HelperGeom: Zero-Hyperbolicity of Tripods & `(5) → (1)` Geometric Realizations

This module proves:
1. `Tripod` and `UnitTripod` are `0`-hyperbolic.
2. Every graph in the five classes (`IsTrivialMultipath`, `IsCycleGraph`, `IsKmJoinC4`,
   `IsCompK2DisjK1m`, `IsOctahedron3`) satisfies `MeetsComparison Γ X` for every
   `0`-hyperbolic metric space `X`.
3. Every `K_m ∨ C_4` (and `C_4`) satisfies `MeetsComparison1D Γ X` (Corollary 1).
-/

open Classical

section ZeroHyperbolic

/-- `Tripod` is `0`-hyperbolic (four-point condition). -/
theorem tripod_isZeroHyperbolic : IsZeroHyperbolic Tripod := by
  intro w x y z
  let ray : Tripod → Fin 3 := fun p => match p with | .inl () => 0 | .inr (i, _) => i
  let rad : Tripod → ℝ := fun p => match p with | .inl () => 0 | .inr (_, r) => r.1
  let gp : Tripod → Tripod → ℝ := fun a b => if ray a = ray b then min (rad a) (rad b) else 0
  have hr_nn : ∀ a : Tripod, 0 ≤ rad a := fun a => by
    rcases a with ⟨⟩ | ⟨_, r⟩; simp [rad]; exact le_of_lt r.2
  have hdist : ∀ a b : Tripod, dist a b = rad a + rad b - 2 * gp a b := by
    intro a b
    rcases a with ⟨⟩ | ⟨i, r⟩ <;> rcases b with ⟨⟩ | ⟨j, s⟩ <;>
      simp only [dist, fullTripodDist, ray, rad, gp]
    · simp
    · split_ifs <;> simp [le_of_lt s.2, min_eq_left (le_of_lt s.2)]
    · split_ifs <;> simp [le_of_lt r.2, min_eq_right (le_of_lt r.2)]
    · split_ifs
      · rcases le_total r.1 s.1 with h | h
        · rw [abs_of_nonpos (by linarith), min_eq_left h]; linarith
        · rw [abs_of_nonneg (by linarith), min_eq_right h]; linarith
      · linarith
  have hgp_nn : ∀ a b : Tripod, 0 ≤ gp a b := fun a b => by
    dsimp [gp]; split_ifs; exact le_min (hr_nn a) (hr_nn b); exact le_refl 0
  rw [hdist w x, hdist y z, hdist w y, hdist x z, hdist w z, hdist x y]
  -- Reduce to `min (gp w y + gp x z) (gp w z + gp x y) ≤ gp w x + gp y z`
  suffices h : min (gp w y + gp x z) (gp w z + gp x y) ≤ gp w x + gp y z by
    rw [le_max_iff]
    rcases min_le_iff.mp h with h1 | h1
    · left; linarith
    · right; linarith
  rw [min_le_iff]
  have gp_pos : ∀ a b, ray a = ray b → gp a b = min (rad a) (rad b) := fun a b h => if_pos h
  have gp_neg : ∀ a b, ray a ≠ ray b → gp a b = 0 := fun a b h => if_neg h
  by_cases hwx : ray w = ray x
  · rw [gp_pos w x hwx]
    by_cases hwy : ray w = ray y
    · have hxy : ray x = ray y := hwx.symm.trans hwy
      rw [gp_pos w y hwy, gp_pos x y hxy]
      by_cases hwz : ray w = ray z
      · have hxz : ray x = ray z := hwx.symm.trans hwz
        have hyz : ray y = ray z := hwy.symm.trans hwz
        rw [gp_pos x z hxz, gp_pos w z hwz, gp_pos y z hyz]
        rcases le_total (rad w) (rad x) with h1 | h1 <;>
        rcases le_total (rad y) (rad z) with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]; right
          exact add_le_add (min_le_left (rad w) (rad z)) (min_le_right (rad x) (rad y))
        · rw [min_eq_left h1, min_eq_right h2]; left
          exact add_le_add (min_le_left (rad w) (rad y)) (min_le_right (rad x) (rad z))
        · rw [min_eq_right h1, min_eq_left h2]; left
          linarith [min_le_right (rad w) (rad y), min_le_left (rad x) (rad z)]
        · rw [min_eq_right h1, min_eq_right h2]; right
          linarith [min_le_right (rad w) (rad z), min_le_left (rad x) (rad y)]
      · have hxz : ray x ≠ ray z := fun h => hwz (hwx.trans h)
        have hyz : ray y ≠ ray z := fun h => hwz (hwy.trans h)
        rw [gp_neg x z hxz, gp_neg w z hwz, gp_neg y z hyz]
        rcases le_total (rad w) (rad x) with h1 | h1
        · rw [min_eq_left h1]; left; linarith [min_le_left (rad w) (rad y)]
        · rw [min_eq_right h1]; right; linarith [min_le_left (rad x) (rad y)]
    · have hxy : ray x ≠ ray y := fun h => hwy (hwx.trans h)
      rw [gp_neg w y hwy, gp_neg x y hxy]
      by_cases hwz : ray w = ray z
      · have hxz : ray x = ray z := hwx.symm.trans hwz
        have hyz : ray y ≠ ray z := fun h => hwy (hwz.trans h.symm)
        rw [gp_pos x z hxz, gp_pos w z hwz, gp_neg y z hyz]
        rcases le_total (rad w) (rad x) with h1 | h1
        · rw [min_eq_left h1]; right; linarith [min_le_left (rad w) (rad z)]
        · rw [min_eq_right h1]; left; linarith [min_le_left (rad x) (rad z)]
      · have hxz : ray x ≠ ray z := fun h => hwz (hwx.trans h)
        rw [gp_neg x z hxz, gp_neg w z hwz]
        by_cases hyz : ray y = ray z
        · rw [gp_pos y z hyz]; left; linarith [le_min (hr_nn w) (hr_nn x), le_min (hr_nn y) (hr_nn z)]
        · rw [gp_neg y z hyz]; left; linarith [le_min (hr_nn w) (hr_nn x)]
  · rw [gp_neg w x hwx]
    by_cases hyz : ray y = ray z
    · rw [gp_pos y z hyz]
      by_cases hwy : ray w = ray y
      · have hwz : ray w = ray z := hwy.trans hyz
        have hxy : ray x ≠ ray y := fun h => hwx (hwy.trans h.symm)
        have hxz : ray x ≠ ray z := fun h => hwx (hwz.trans h.symm)
        rw [gp_pos w y hwy, gp_pos w z hwz, gp_neg x y hxy, gp_neg x z hxz]
        rcases le_total (rad y) (rad z) with h2 | h2
        · rw [min_eq_left h2]; left; linarith [min_le_right (rad w) (rad y)]
        · rw [min_eq_right h2]; right; linarith [min_le_right (rad w) (rad z)]
      · have hwz : ray w ≠ ray z := fun h => hwy (h.trans hyz.symm)
        rw [gp_neg w y hwy, gp_neg w z hwz]
        by_cases hxy : ray x = ray y
        · have hxz : ray x = ray z := hxy.trans hyz
          rw [gp_pos x y hxy, gp_pos x z hxz]
          rcases le_total (rad y) (rad z) with h2 | h2
          · rw [min_eq_left h2]; right; linarith [min_le_right (rad x) (rad y)]
          · rw [min_eq_right h2]; left; linarith [min_le_right (rad x) (rad z)]
        · have hxz : ray x ≠ ray z := fun h => hxy (h.trans hyz.symm)
          rw [gp_neg x y hxy, gp_neg x z hxz]
          left; linarith [le_min (hr_nn y) (hr_nn z)]
    · rw [gp_neg y z hyz]
      by_cases hwy : ray w = ray y
      · have hwz : ray w ≠ ray z := fun h => hyz (hwy.symm.trans h)
        have hxy : ray x ≠ ray y := fun h => hwx (hwy.trans h.symm)
        rw [gp_neg w z hwz, gp_neg x y hxy]
        right; linarith
      · rw [gp_neg w y hwy]
        by_cases hxz : ray x = ray z
        · have hwz : ray w ≠ ray z := fun h => hwx (h.trans hxz.symm)
          have hxy : ray x ≠ ray y := fun h => hyz (h.symm.trans hxz)
          rw [gp_neg w z hwz, gp_neg x y hxy]
          right; linarith
        · rw [gp_neg x z hxz]
          left; linarith

/-- `UnitTripod` is `0`-hyperbolic. -/
theorem unitTripod_isZeroHyperbolic : IsZeroHyperbolic UnitTripod := by
  intro w x y z
  rcases w with ⟨w⟩; rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [dist, tripodDist] <;> norm_num

end ZeroHyperbolic

section EmbeddingHelpers

/-- Helper to convert a `1D` (`ℝ`) map `φ : V → ℝ` into a `EuclideanSpace ℝ (Fin 1)` comparison. -/
lemma meetsComparison_of_real {V : Type*} {Γ : SimpleGraph V} {X : Type*} [PseudoMetricSpace X]
    {f : V → X} (φ : V → ℝ)
    (h_edge : ∀ u v, Γ.Adj u v → |φ u - φ v| ≤ dist (f u) (f v))
    (h_non : ∀ u v, u ≠ v → ¬ Γ.Adj u v → dist (f u) (f v) ≤ |φ u - φ v|) :
    ∃ (d : ℕ) (g : V → EuclideanSpace ℝ (Fin d)),
      (∀ u v, Γ.Adj u v → dist (g u) (g v) ≤ dist (f u) (f v)) ∧
      (∀ u v, u ≠ v → ¬ Γ.Adj u v → dist (f u) (f v) ≤ dist (g u) (g v)) := by
  let g : V → EuclideanSpace ℝ (Fin 1) := fun u => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => φ u)
  have hdist : ∀ u v : V, dist (g u) (g v) = |φ u - φ v| := fun u v => by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [g, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  refine ⟨1, g, fun u v h => by rw [hdist]; exact h_edge u v h,
    fun u v hne h => by rw [hdist]; exact h_non u v hne h⟩

/-- Helper to convert a `2D` (`ℝ × ℝ`) map `φ : V → ℝ × ℝ` into a `EuclideanSpace ℝ (Fin 2)` comparison. -/
lemma meetsComparison_of_prod2 {V : Type*} {Γ : SimpleGraph V} {X : Type*} [PseudoMetricSpace X]
    {f : V → X} (φ : V → ℝ × ℝ)
    (h_edge : ∀ u v, Γ.Adj u v → ((φ u).1 - (φ v).1) ^ 2 + ((φ u).2 - (φ v).2) ^ 2 ≤ dist (f u) (f v) ^ 2)
    (h_non : ∀ u v, u ≠ v → ¬ Γ.Adj u v → dist (f u) (f v) ^ 2 ≤ ((φ u).1 - (φ v).1) ^ 2 + ((φ u).2 - (φ v).2) ^ 2) :
    ∃ (d : ℕ) (g : V → EuclideanSpace ℝ (Fin d)),
      (∀ u v, Γ.Adj u v → dist (g u) (g v) ≤ dist (f u) (f v)) ∧
      (∀ u v, u ≠ v → ¬ Γ.Adj u v → dist (f u) (f v) ≤ dist (g u) (g v)) := by
  let g : V → EuclideanSpace ℝ (Fin 2) := fun u =>
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then (φ u).1 else (φ u).2)
  have hdist_sq : ∀ u v : V, dist (g u) (g v) ^ 2 = ((φ u).1 - (φ v).1) ^ 2 + ((φ u).2 - (φ v).2) ^ 2 := fun u v => by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp [g, Real.norm_eq_abs]
  refine ⟨2, g, ?_, ?_⟩
  · intro u v hadj
    have h1 := h_edge u v hadj
    rw [← hdist_sq] at h1
    nlinarith [dist_nonneg (x := g u) (y := g v), dist_nonneg (x := f u) (y := f v)]
  · intro u v hne hnon
    have h1 := h_non u v hne hnon
    rw [← hdist_sq] at h1
    nlinarith [dist_nonneg (x := g u) (y := g v), dist_nonneg (x := f u) (y := f v)]

end EmbeddingHelpers

section ClassA_Multipath

/-- Class (A): Every `IsTrivialMultipath Γ` satisfies `MeetsComparison Γ X` for every
metric space `X` (1D shortest-path potential). -/
theorem meetsComparison_of_isTrivialMultipath {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (hA : IsTrivialMultipath Γ) {X : Type*} [PseudoMetricSpace X] :
    MeetsComparison Γ X := by
  intro f
  obtain ⟨m, ℓ, hsurj, hadj, hmult⟩ := hA
  let k : Fin (m + 1) → ℕ := fun i => (Finset.univ.filter (fun v => ℓ v = i)).card
  -- Helper: if `k i = 1`, extract the unique witness `c : V` with `ℓ v = i ↔ v = c`.
  have unique_at : ∀ i : Fin (m + 1), k i = 1 → ∃ c : V, ∀ v : V, ℓ v = i ↔ v = c := by
    intro i hi
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hi
    refine ⟨c, fun v => ?_⟩
    have hv : v ∈ Finset.univ.filter (fun x => ℓ x = i) ↔ v ∈ ({c} : Finset V) := by rw [hc]
    simpa using hv
  -- Helper: 1-center model `φ v = if (ℓ v).val ≤ i₀ then -dist (f v) (f c) else dist (f v) (f c)`
  -- works whenever `k i₀ = 1` (with `ℓ c = i₀`) and all vertices on `≤ i₀` vs `> i₀` are separated,
  -- OR `φ v = dist (f v) (f c)` when `i₀ = 0` or `i₀ = m`!
  rcases hmult with hm1 | ⟨rfl, hm2⟩ | ⟨rfl, hm3⟩ | ⟨hm4, hm4_k⟩
  · -- `m ≤ 1`: `Γ` is complete! Map all vertices to `0 : ℝ`.
    refine meetsComparison_of_real (fun _ => 0) (fun u v _ => by simp [dist_nonneg]) ?_
    intro u v hne hnon
    exfalso; apply hnon; rw [hadj]
    have hu := (ℓ u).isLt; have hv := (ℓ v).isLt
    exact ⟨hne, by rw [abs_le]; constructor <;> omega⟩
  · -- `m = 2`: `k 0 = 1 ∨ k 1 = 1 ∨ k 2 = 1`
    rcases hm2 with hk0 | hk1 | hk2
    · obtain ⟨c, hc⟩ := unique_at 0 hk0
      refine meetsComparison_of_real (fun v => dist (f v) (f c)) ?_ ?_
      · intro u v _
        simpa only [abs_sub_comm] using abs_dist_sub_le (f u) (f v) (f c)
      · intro u v hne hnon
        rw [hadj] at hnon
        have hu := (ℓ u).isLt; have hv := (ℓ v).isLt
        have hsep : ((ℓ u).val = 0 ∧ (ℓ v).val = 2) ∨ ((ℓ v).val = 0 ∧ (ℓ u).val = 2) := by
          by_contra hcon; apply hnon; refine ⟨hne, ?_⟩; rw [abs_le]; constructor <;> omega
        rcases hsep with ⟨hu0, _⟩ | ⟨hv0, _⟩
        · have huc : u = c := (hc u).mp (Fin.ext hu0)
          subst huc; simp [dist_self, dist_comm]
        · have hvc : v = c := (hc v).mp (Fin.ext hv0)
          subst hvc; simp [dist_self]
    · obtain ⟨c, hc⟩ := unique_at 1 hk1
      refine meetsComparison_of_real (fun v => if (ℓ v).val ≤ 1 then -dist (f v) (f c) else dist (f v) (f c)) ?_ ?_
      · intro u v hadj_uv
        rw [hadj] at hadj_uv
        rw [abs_le] at hadj_uv
        by_cases hu1 : (ℓ u).val ≤ 1 <;> by_cases hv1 : (ℓ v).val ≤ 1
        · simp only [ite_eq_left, hu1, hv1, ↓reduceIte, neg_sub_neg]
          rw [abs_sub_comm]; exact abs_dist_sub_le (f u) (f v) (f c)
        · have hu1' : (ℓ u).val = 1 := by omega
          have huc : u = c := (hc u).mp (Fin.ext hu1')
          subst huc
          simp only [hu1, ↓reduceIte, hv1, dist_self, neg_zero, zero_sub, abs_neg,
            abs_of_nonneg dist_nonneg, dist_comm]
          exact le_rfl
        · have hv1' : (ℓ v).val = 1 := by omega
          have hvc : v = c := (hc v).mp (Fin.ext hv1')
          subst hvc
          simp only [hu1, ↓reduceIte, hv1, dist_self, neg_zero, sub_zero,
            abs_of_nonneg dist_nonneg]
          exact le_rfl
        · simp only [ite_eq_right, hu1, hv1, ↓reduceIte]
          exact abs_dist_sub_le (f u) (f v) (f c)
      · intro u v hne hnon
        rw [hadj] at hnon
        have hu := (ℓ u).isLt; have hv := (ℓ v).isLt
        have hsep : ((ℓ u).val = 0 ∧ (ℓ v).val = 2) ∨ ((ℓ v).val = 0 ∧ (ℓ u).val = 2) := by
          by_contra hcon; apply hnon; refine ⟨hne, ?_⟩; rw [abs_le]; constructor <;> omega
        rcases hsep with ⟨hu0, hv2⟩ | ⟨hv0, hu2⟩
        · simp only [show (ℓ u).val ≤ 1 by omega, ↓reduceIte, show ¬ (ℓ v).val ≤ 1 by omega]
          rw [show |-dist (f u) (f c) - dist (f v) (f c)| = dist (f u) (f c) + dist (f v) (f c) from
            by rw [abs_of_nonpos (by linarith [dist_nonneg (x := f u) (y := f c), dist_nonneg (x := f v) (y := f c)])]; ring]
          exact dist_triangle_right (f u) (f v) (f c)
        · simp only [show ¬ (ℓ u).val ≤ 1 by omega, ↓reduceIte, show (ℓ v).val ≤ 1 by omega]
          rw [show |dist (f u) (f c) - -dist (f v) (f c)| = dist (f u) (f c) + dist (f v) (f c) from
            by rw [abs_of_nonneg (by linarith [dist_nonneg (x := f u) (y := f c), dist_nonneg (x := f v) (y := f c)])]; ring]
          exact dist_triangle_right (f u) (f v) (f c)
    · obtain ⟨c, hc⟩ := unique_at 2 hk2
      refine meetsComparison_of_real (fun v => dist (f v) (f c)) ?_ ?_
      · intro u v _; exact abs_dist_sub_le (f u) (f v) (f c)
      · intro u v hne hnon
        rw [hadj] at hnon
        have hu := (ℓ u).isLt; have hv := (ℓ v).isLt
        have hsep : ((ℓ u).val = 2 ∧ (ℓ v).val = 0) ∨ ((ℓ v).val = 2 ∧ (ℓ u).val = 0) := by
          by_contra hcon; apply hnon; refine ⟨hne, ?_⟩; rw [abs_le]; constructor <;> omega
        rcases hsep with ⟨hu2, _⟩ | ⟨hv2, _⟩
        · have huc : u = c := (hc u).mp (Fin.ext hu2)
          subst huc; simp [dist_self, dist_comm]
        · have hvc : v = c := (hc v).mp (Fin.ext hv2)
          subst hvc; simp [dist_self]
  · -- `m = 3`: `k 1 = 1 ∨ k 2 = 1`
    -- Notice: if `k 1 = 1` (`c` at level 1), `φ v = if (ℓ v).val ≤ 1 then -dist (f v) (f c) else dist (f v) (f c)`
    -- works identically; if `k 2 = 1` (`c` at level 2), `≤ 2` vs `> 2` works identically!
    have split_at_unique : ∀ (i₀ : Fin 4), k i₀ = 1 → 1 ≤ i₀.val → i₀.val ≤ 2 →
        ∃ (d : ℕ) (g : V → EuclideanSpace ℝ (Fin d)),
          (∀ u v, Γ.Adj u v → dist (g u) (g v) ≤ dist (f u) (f v)) ∧
          (∀ u v, u ≠ v → ¬ Γ.Adj u v → dist (f u) (f v) ≤ dist (g u) (g v)) := by
      intro i₀ hi₀ hlo hhi
      obtain ⟨c, hc⟩ := unique_at i₀ hi₀
      refine meetsComparison_of_real (fun v => if (ℓ v).val ≤ i₀.val then -dist (f v) (f c) else dist (f v) (f c)) ?_ ?_
      · intro u v hadj_uv
        rw [hadj, abs_le] at hadj_uv
        by_cases hu : (ℓ u).val ≤ i₀.val <;> by_cases hv : (ℓ v).val ≤ i₀.val
        · simp only [hu, hv, ↓reduceIte, neg_sub_neg]
          rw [abs_sub_comm]; exact abs_dist_sub_le (f u) (f v) (f c)
        · have hui : ℓ u = i₀ := Fin.ext (by omega)
          have huc : u = c := (hc u).mp hui
          subst huc
          simp only [hu, hv, ↓reduceIte, dist_self, neg_zero, zero_sub, abs_neg,
            abs_of_nonneg dist_nonneg, dist_comm]
          exact le_rfl
        · have hvi : ℓ v = i₀ := Fin.ext (by omega)
          have hvc : v = c := (hc v).mp hvi
          subst hvc
          simp only [hu, hv, ↓reduceIte, dist_self, neg_zero, sub_zero,
            abs_of_nonneg dist_nonneg]
          exact le_rfl
        · simp only [hu, hv, ↓reduceIte]
          exact abs_dist_sub_le (f u) (f v) (f c)
      · intro u v hne hnon
        rw [hadj] at hnon
        have hgt : (ℓ u).val ≥ (ℓ v).val + 2 ∨ (ℓ v).val ≥ (ℓ u).val + 2 := by
          by_contra hcon; apply hnon; refine ⟨hne, ?_⟩; rw [abs_le]; constructor <;> omega
        rcases hgt with h | h
        · by_cases hu : (ℓ u).val ≤ i₀.val
          · have hv : (ℓ v).val ≤ i₀.val := by omega
            have hui : (ℓ u).val = i₀.val := by omega
            have huc : u = c := (hc u).mp (Fin.ext hui)
            subst huc
            simp only [hu, hv, ↓reduceIte, dist_self, neg_zero, zero_sub, abs_neg,
              abs_of_nonneg dist_nonneg, dist_comm]
            exact le_rfl
          · by_cases hv : (ℓ v).val ≤ i₀.val
            · simp only [hu, hv, ↓reduceIte]
              rw [show |dist (f u) (f c) - -dist (f v) (f c)| = dist (f u) (f c) + dist (f v) (f c) from
                by rw [abs_of_nonneg (by linarith [dist_nonneg (x := f u) (y := f c), dist_nonneg (x := f v) (y := f c)])]; ring]
              exact dist_triangle_right (f u) (f v) (f c)
            · have hvi : (ℓ v).val = i₀.val := by omega
              omega
        · by_cases hv : (ℓ v).val ≤ i₀.val
          · have hu : (ℓ u).val ≤ i₀.val := by omega
            have hvi : (ℓ v).val = i₀.val := by omega
            have hvc : v = c := (hc v).mp (Fin.ext hvi)
            subst hvc
            simp only [hu, hv, ↓reduceIte, dist_self, neg_zero, sub_zero]
            simp [abs_of_nonneg, dist_nonneg]
          · by_cases hu : (ℓ u).val ≤ i₀.val
            · simp only [hu, hv, ↓reduceIte]
              rw [show |-dist (f u) (f c) - dist (f v) (f c)| = dist (f u) (f c) + dist (f v) (f c) from
                by rw [abs_of_nonpos (by linarith [dist_nonneg (x := f u) (y := f c), dist_nonneg (x := f v) (y := f c)])]; ring]
              exact dist_triangle_right (f u) (f v) (f c)
            · omega
    rcases hm3 with hk1 | hk2
    · exact split_at_unique 1 hk1 (by decide) (by decide)
    · exact split_at_unique 2 hk2 (by decide) (by decide)
  · -- `4 ≤ m`: `∀ i, 2 ≤ i.val → i.val ≤ m - 2 → k i = 1`
    have hc_spine : ∀ (i : ℕ) (hi2 : 2 ≤ i) (him : i ≤ m - 2),
        ∃ c : V, ∀ v : V, ℓ v = ⟨i, by omega⟩ ↔ v = c := fun i hi2 him =>
      unique_at ⟨i, by omega⟩ (hm4_k ⟨i, by omega⟩ hi2 him)
    let c : ∀ (i : ℕ), 2 ≤ i → i ≤ m - 2 → V := fun i hi2 him => Classical.choose (hc_spine i hi2 him)
    have hc_spec : ∀ (i : ℕ) (hi2 : 2 ≤ i) (him : i ≤ m - 2) (v : V),
        ℓ v = ⟨i, by omega⟩ ↔ v = c i hi2 him := fun i hi2 him =>
      Classical.choose_spec (hc_spine i hi2 him)
    let c₂ : V := c 2 le_rfl (by omega)
    let cm2 : V := c (m - 2) (by omega) le_rfl
    -- Cumulative spine coordinate `S j` for `2 ≤ j ≤ m - 2`
    let S : ℕ → ℝ := fun j =>
      ∑ r ∈ Finset.Ico 2 j, if hr : 2 ≤ r ∧ r + 1 ≤ m - 2 then
        dist (f (c r hr.1 (by omega))) (f (c (r + 1) (by omega) hr.2))
      else 0
    have hS_step : ∀ (r : ℕ) (hr2 : 2 ≤ r) (hr1 : r + 1 ≤ m - 2),
        S (r + 1) - S r = dist (f (c r hr2 (by omega))) (f (c (r + 1) (by omega) hr1)) := by
      intro r hr2 hr1
      simp only [S, Finset.sum_Ico_succ_top hr2]
      rw [dif_pos (⟨hr2, hr1⟩ : 2 ≤ r ∧ r + 1 ≤ m - 2)]
      ring
    have hS_mono_tri : ∀ (a b : ℕ) (ha2 : 2 ≤ a) (hab : a ≤ b) (hbm : b ≤ m - 2),
        dist (f (c a ha2 (by omega))) (f (c b (by omega) hbm)) ≤ S b - S a := by
      intro a b ha2 hab hbm
      induction b, hab using Nat.le_induction with
      | base => simp [dist_self]
      | succ k hak ih =>
        have ih' := ih (by omega)
        have hstep := hS_step k (by omega) (by omega)
        have htri := dist_triangle (f (c a ha2 (by omega))) (f (c k (by omega) (by omega)))
          (f (c (k + 1) (by omega) hbm))
        linarith
    have hS_add : ∀ (a b : ℕ) (ha2 : 2 ≤ a) (hab : a ≤ b) (hbm : b ≤ m - 2),
        0 ≤ S b - S a := fun a b ha2 hab hbm =>
      le_trans dist_nonneg (hS_mono_tri a b ha2 hab hbm)
    have hc2_val : (ℓ c₂).val = 2 := by
      have := (hc_spec 2 le_rfl (by omega) c₂).mpr rfl
      exact congrArg Fin.val this
    have hcm2_val : (ℓ cm2).val = m - 2 := by
      have := (hc_spec (m - 2) (by omega) le_rfl cm2).mpr rfl
      exact congrArg Fin.val this
    let φ : V → ℝ := fun v =>
      if h1 : (ℓ v).val ≤ 1 then -dist (f v) (f c₂)
      else if hm1 : m - 1 ≤ (ℓ v).val then S (m - 2) + dist (f v) (f cm2)
      else S (ℓ v).val
    refine meetsComparison_of_real φ ?_ ?_
    · intro u v hadj_uv
      rw [hadj, abs_le] at hadj_uv
      by_cases hu1 : (ℓ u).val ≤ 1 <;> by_cases hv1 : (ℓ v).val ≤ 1
      · simp only [φ, dif_pos hu1, dif_pos hv1, neg_sub_neg]
        rw [abs_sub_comm]; exact abs_dist_sub_le (f u) (f v) (f c₂)
      · have hu2 : (ℓ u).val = 1 := by omega
        have hv2 : (ℓ v).val = 2 := by omega
        have hvm1 : ¬ m - 1 ≤ (ℓ v).val := by omega
        have hvc : v = c₂ := (hc_spec 2 le_rfl (by omega) v).mp (Fin.ext hv2)
        subst hvc
        have hφc2 : φ c₂ = 0 := by
          dsimp only [φ]
          rw [dif_neg (by omega), dif_neg (by omega), hc2_val]
          dsimp only [S]; simp
        rw [hφc2]
        simp only [φ, dif_pos hu1, sub_zero, abs_neg]
        rw [abs_of_nonneg (dist_nonneg (x := f u) (y := f c₂))]
      · have hv2 : (ℓ v).val = 1 := by omega
        have hu2 : (ℓ u).val = 2 := by omega
        have hum1 : ¬ m - 1 ≤ (ℓ u).val := by omega
        have huc : u = c₂ := (hc_spec 2 le_rfl (by omega) u).mp (Fin.ext hu2)
        subst huc
        have hφc2 : φ c₂ = 0 := by
          dsimp only [φ]
          rw [dif_neg (by omega), dif_neg (by omega), hc2_val]
          dsimp only [S]; simp
        rw [hφc2]
        simp only [φ, dif_pos hv1, sub_neg_eq_add, zero_add]
        rw [abs_of_nonneg (dist_nonneg (x := f v) (y := f c₂)), dist_comm]
      · by_cases hum1 : m - 1 ≤ (ℓ u).val <;> by_cases hvm1 : m - 1 ≤ (ℓ v).val
        · simp only [φ, dif_neg hu1, dif_neg hv1, dif_pos hum1, dif_pos hvm1]
          rw [show S (m - 2) + dist (f u) (f cm2) - (S (m - 2) + dist (f v) (f cm2)) =
            dist (f u) (f cm2) - dist (f v) (f cm2) by ring]
          exact abs_dist_sub_le (f u) (f v) (f cm2)
        · have hum : (ℓ u).val = m - 1 := by omega
          have hvm : (ℓ v).val = m - 2 := by omega
          have hvc : v = cm2 := (hc_spec (m - 2) (by omega) le_rfl v).mp (Fin.ext hvm)
          subst hvc
          simp only [φ, dif_neg hu1, dif_neg (by omega : ¬ (ℓ cm2).val ≤ 1), dif_pos hum1,
            dif_neg (by omega : ¬ m - 1 ≤ (ℓ cm2).val), hcm2_val,
            show S (m - 2) + dist (f u) (f cm2) - S (m - 2) = dist (f u) (f cm2) by ring]
          simp [abs_of_nonneg, dist_nonneg]
        · have hvm : (ℓ v).val = m - 1 := by omega
          have hum : (ℓ u).val = m - 2 := by omega
          have huc : u = cm2 := (hc_spec (m - 2) (by omega) le_rfl u).mp (Fin.ext hum)
          subst huc
          simp only [φ, dif_neg (by omega : ¬ (ℓ cm2).val ≤ 1), dif_neg hv1,
            dif_neg (by omega : ¬ m - 1 ≤ (ℓ cm2).val), dif_pos hvm1, hcm2_val,
            show S (m - 2) - (S (m - 2) + dist (f v) (f cm2)) = -dist (f v) (f cm2) by ring,
            abs_neg, dist_comm]
          simp [abs_of_nonneg, dist_nonneg]
        · -- Both in `[2, m - 2]`
          simp only [φ, dif_neg hu1, dif_neg hv1, dif_neg hum1, dif_neg hvm1]
          have huc := (hc_spec (ℓ u).val (by omega) (by omega) u).mp (Fin.ext rfl)
          have hvc := (hc_spec (ℓ v).val (by omega) (by omega) v).mp (Fin.ext rfl)
          rcases lt_trichotomy (ℓ u).val (ℓ v).val with hlt | heq | hgt
          · have h1 : (ℓ v).val = (ℓ u).val + 1 := by omega
            have hstep := hS_step (ℓ u).val (by omega) (by omega)
            have hcu : c (ℓ u).val (by omega) (by omega) = u := huc.symm
            have hcv : c ((ℓ u).val + 1) (by omega) (by omega) = v := by
              have := (hc_spec ((ℓ u).val + 1) (by omega) (by omega) v).mp (Fin.ext h1)
              exact this.symm
            rw [hcu, hcv] at hstep
            rw [h1, abs_of_nonpos (by linarith [dist_nonneg (x := f u) (y := f v)]), neg_sub, hstep]
          · rw [heq]; simp [dist_nonneg]
          · have h1 : (ℓ u).val = (ℓ v).val + 1 := by omega
            have hstep := hS_step (ℓ v).val (by omega) (by omega)
            have hcv : c (ℓ v).val (by omega) (by omega) = v := hvc.symm
            have hcu : c ((ℓ v).val + 1) (by omega) (by omega) = u := by
              have := (hc_spec ((ℓ v).val + 1) (by omega) (by omega) u).mp (Fin.ext h1)
              exact this.symm
            rw [hcv, hcu] at hstep
            rw [h1, abs_of_nonneg (by linarith [dist_nonneg (x := f v) (y := f u)]), hstep, dist_comm]
    · -- Non-edges for `4 ≤ m`
      intro u v hne hnon
      rw [hadj] at hnon
      have hgt : (ℓ u).val ≥ (ℓ v).val + 2 ∨ (ℓ v).val ≥ (ℓ u).val + 2 := by
        by_contra hcon; apply hnon; refine ⟨hne, ?_⟩; rw [abs_le]; constructor <;> omega
      suffices aux : ∀ a b : V, (ℓ b).val ≥ (ℓ a).val + 2 → dist (f a) (f b) ≤ φ b - φ a by
        rcases hgt with h | h
        · rw [dist_comm]
          exact le_trans (aux v u h) (le_abs_self (φ u - φ v))
        · rw [abs_sub_comm]
          exact le_trans (aux u v h) (le_abs_self (φ v - φ u))
      intro a b hab
      by_cases ha1 : (ℓ a).val ≤ 1
      · by_cases hb1 : (ℓ b).val ≤ 1
        · exfalso; omega
        · by_cases hbm1 : m - 1 ≤ (ℓ b).val
          · simp only [φ, dif_pos ha1, dif_neg hb1, dif_pos hbm1]
            have htri1 := dist_triangle (f a) (f c₂) (f cm2)
            have htri2 := dist_triangle (f a) (f cm2) (f b)
            have hspine := hS_mono_tri 2 (m - 2) le_rfl (by omega) le_rfl
            have hs2 : S 2 = 0 := by simp [S]
            rw [hs2, sub_zero] at hspine
            rw [show S (m - 2) + dist (f b) (f cm2) - -dist (f a) (f c₂) =
              dist (f a) (f c₂) + S (m - 2) + dist (f cm2) (f b) by rw [dist_comm (f b) (f cm2)]; ring]
            linarith
          · simp only [φ, dif_pos ha1, dif_neg hb1, dif_neg hbm1]
            have hbc := (hc_spec (ℓ b).val (by omega) (by omega) b).mp (Fin.ext rfl)
            have hspine := hS_mono_tri 2 (ℓ b).val le_rfl (by omega) (by omega)
            have hs2 : S 2 = 0 := by simp [S]
            rw [hs2, sub_zero, ← hbc] at hspine
            have htri := dist_triangle (f a) (f c₂) (f b)
            linarith
      · by_cases ham1 : m - 1 ≤ (ℓ a).val
        · exfalso; have := (ℓ b).isLt; omega
        · by_cases hb1 : (ℓ b).val ≤ 1
          · exfalso; omega
          · by_cases hbm1 : m - 1 ≤ (ℓ b).val
            · simp only [φ, dif_neg ha1, dif_neg ham1, dif_neg hb1, dif_pos hbm1]
              have hac := (hc_spec (ℓ a).val (by omega) (by omega) a).mp (Fin.ext rfl)
              have hspine := hS_mono_tri (ℓ a).val (m - 2) (by omega) (by omega) le_rfl
              rw [← hac] at hspine
              have htri := dist_triangle (f a) (f cm2) (f b)
              rw [dist_comm (f b) (f cm2)]
              linarith
            · simp only [φ, dif_neg ha1, dif_neg ham1, dif_neg hb1, dif_neg hbm1]
              have hac := (hc_spec (ℓ a).val (by omega) (by omega) a).mp (Fin.ext rfl)
              have hbc := (hc_spec (ℓ b).val (by omega) (by omega) b).mp (Fin.ext rfl)
              have hspine := hS_mono_tri (ℓ a).val (ℓ b).val (by omega) (by omega) (by omega)
              rw [← hac, ← hbc] at hspine
              exact hspine

end ClassA_Multipath

section IsoAndProduct

/-- `MeetsComparison` is invariant under graph isomorphism. -/
lemma meetsComparison_iso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) {X : Type*} [PseudoMetricSpace X] (h : MeetsComparison Γ₂ X) :
    MeetsComparison Γ₁ X := by
  intro f
  obtain ⟨d, g, hadj, hnon⟩ := h (fun v => f (e.symm v))
  refine ⟨d, fun v => g (e v), ?_, ?_⟩
  · intro u v huv
    have := hadj (e u) (e v) (e.map_rel_iff.mpr huv)
    simpa [e.symm_apply_apply] using this
  · intro u v hne hnon_uv
    have hne' : e u ≠ e v := fun h => hne (e.injective h)
    have hnon' : ¬ Γ₂.Adj (e u) (e v) := fun h => hnon_uv (e.map_rel_iff.mp h)
    have := hnon (e u) (e v) hne' hnon'
    simpa [e.symm_apply_apply] using this

/-- `MeetsComparison1D` is invariant under graph isomorphism. -/
lemma meetsComparison1D_iso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) {X : Type*} [PseudoMetricSpace X] (h : MeetsComparison1D Γ₂ X) :
    MeetsComparison1D Γ₁ X := by
  intro f
  obtain ⟨g, hadj, hnon⟩ := h (fun v => f (e.symm v))
  refine ⟨fun v => g (e v), ?_, ?_⟩
  · intro u v huv
    have := hadj (e u) (e v) (e.map_rel_iff.mpr huv)
    simpa [e.symm_apply_apply] using this
  · intro u v hne hnon_uv
    have hne' : e u ≠ e v := fun h => hne (e.injective h)
    have hnon' : ¬ Γ₂.Adj (e u) (e v) := fun h => hnon_uv (e.map_rel_iff.mp h)
    have := hnon (e u) (e v) hne' hnon'
    simpa [e.symm_apply_apply] using this

/-- Any `MeetsComparison1D` implies `MeetsComparison` (with `d = 1`). -/
lemma meetsComparison1D_to_meetsComparison {V : Type*} {Γ : SimpleGraph V}
    {X : Type*} [PseudoMetricSpace X] (h : MeetsComparison1D Γ X) :
    MeetsComparison Γ X := by
  intro f
  obtain ⟨g, hadj, hnon⟩ := h f
  exact meetsComparison_of_real g
    (fun u v huv => by simpa only [Real.dist_eq] using hadj u v huv)
    (fun u v hne hnon_uv => by simpa only [Real.dist_eq] using hnon u v hne hnon_uv)

/-- Finite `ℓ₂`-products preserve `MeetsComparison`. -/
theorem meetsComparison_l2Prod {V : Type*} {Γ : SimpleGraph V}
    {ι : Type*} [Fintype ι] (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)]
    (h : ∀ i, MeetsComparison Γ (X i)) :
    MeetsComparison Γ (L2Prod X) := by
  intro f
  choose d g hadj hnon using fun i => h i (fun v => (f v).toFun i)
  let D : ℕ := ∑ i : ι, d i
  -- Embed `(i, j : Fin (d i))` into `Fin D` via `finSigmaFinEquiv` or `Finset.sum`
  -- Simpler: use `EuclideanSpace ℝ (Σ i : ι, Fin (d i))` and `Fintype.equivFin`!
  let e : (Σ i : ι, Fin (d i)) ≃ Fin (Fintype.card (Σ i : ι, Fin (d i))) := Fintype.equivFin _
  let G : V → EuclideanSpace ℝ (Fin (Fintype.card (Σ i : ι, Fin (d i)))) := fun v =>
    (WithLp.equiv 2 _).symm (fun k => g (e.symm k).1 v (e.symm k).2)
  have hdist_sq : ∀ u v : V, dist (G u) (G v) ^ 2 = ∑ i : ι, dist (g i u) (g i v) ^ 2 := by
    intro u v
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsum : (∑ k : Fin (Fintype.card (Σ i : ι, Fin (d i))), ‖(G u - G v) k‖ ^ 2) =
        ∑ p : Σ i : ι, Fin (d i), ‖g p.1 u p.2 - g p.1 v p.2‖ ^ 2 := by
      refine Fintype.sum_equiv e.symm _ _ fun k => ?_
      simp [G, Real.norm_eq_abs]
    rw [hsum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  refine ⟨Fintype.card (Σ i : ι, Fin (d i)), G, ?_, ?_⟩
  · intro u v huv
    have hsq : dist (G u) (G v) ^ 2 ≤ dist (f u) (f v) ^ 2 := by
      rw [hdist_sq]
      calc ∑ i : ι, dist (g i u) (g i v) ^ 2
          ≤ ∑ i : ι, dist ((f u).toFun i) ((f v).toFun i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := hadj i u v huv
            nlinarith [dist_nonneg (x := g i u) (y := g i v),
              dist_nonneg (x := (f u).toFun i) (y := (f v).toFun i)]
        _ = dist (f u) (f v) ^ 2 := by
            change _ = l2Dist (f u) (f v) ^ 2
            unfold l2Dist
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    nlinarith [dist_nonneg (x := G u) (y := G v), dist_nonneg (x := f u) (y := f v)]
  · intro u v hne hnon_uv
    have hsq : dist (f u) (f v) ^ 2 ≤ dist (G u) (G v) ^ 2 := by
      rw [hdist_sq]
      calc dist (f u) (f v) ^ 2
          = ∑ i : ι, dist ((f u).toFun i) ((f v).toFun i) ^ 2 := by
            change l2Dist (f u) (f v) ^ 2 = _
            unfold l2Dist
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        _ ≤ ∑ i : ι, dist (g i u) (g i v) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := hnon i u v hne hnon_uv
            nlinarith [dist_nonneg (x := g i u) (y := g i v),
              dist_nonneg (x := (f u).toFun i) (y := (f v).toFun i)]
    nlinarith [dist_nonneg (x := G u) (y := G v), dist_nonneg (x := f u) (y := f v)]

end IsoAndProduct

section ClassC_KmJoinC4

private lemma c4_1d_mcshane {X : Type*} [PseudoMetricSpace X]
    {m : ℕ} (f : Fin 4 ⊕ Fin m → X)
    (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (horder : dist (f (.inl a)) (f (.inl c)) + dist (f (.inl b)) (f (.inl d)) ≤
              dist (f (.inl a)) (f (.inl d)) + dist (f (.inl b)) (f (.inl c)))
    (hnon_iff : ∀ u v : Fin 4 ⊕ Fin m, u ≠ v → ¬ (kmJoinC4 m).Adj u v →
      (u = .inl a ∧ v = .inl c) ∨ (u = .inl c ∧ v = .inl a) ∨
      (u = .inl b ∧ v = .inl d) ∨ (u = .inl d ∧ v = .inl b)) :
    ∃ g : Fin 4 ⊕ Fin m → ℝ,
      (∀ u v, (kmJoinC4 m).Adj u v → dist (g u) (g v) ≤ dist (f u) (f v)) ∧
      (∀ u v, u ≠ v → ¬ (kmJoinC4 m).Adj u v → dist (f u) (f v) ≤ dist (g u) (g v)) := by
  let fa := f (.inl a); let fb := f (.inl b); let fc := f (.inl c); let fd := f (.inl d)
  let φ₀ : Fin 4 → ℝ := fun i =>
    if i = a then 0
    else if i = c then dist fa fc
    else if i = d then dist fa fd
    else dist fa fd - dist fb fd
  have hφ₀_a : φ₀ a = 0 := by simp [φ₀]
  have hφ₀_c : φ₀ c = dist fa fc := by simp [φ₀, hac.symm]
  have hφ₀_d : φ₀ d = dist fa fd := by
    dsimp only [φ₀]; rw [if_neg had.symm, if_neg hcd.symm, if_pos rfl]
  have hφ₀_b : φ₀ b = dist fa fd - dist fb fd := by
    dsimp only [φ₀]; rw [if_neg hab.symm, if_neg hbc, if_neg hbd]
  -- 1-Lipschitz on all 4 points `{a, b, c, d}`
  have mem_abcd : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
    have hcard : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
      simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    intro x
    have hx : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hφ₀_lip : ∀ i j : Fin 4, |φ₀ i - φ₀ j| ≤ dist (f (.inl i)) (f (.inl j)) := by
    intro i j
    rcases mem_abcd i with rfl | rfl | rfl | rfl <;> rcases mem_abcd j with rfl | rfl | rfl | rfl
    · simp [dist_self]
    · rw [hφ₀_a, hφ₀_b, zero_sub, abs_neg, abs_le]
      constructor <;> linarith [dist_triangle fa fb fd, dist_triangle fb fa fd,
        dist_comm fa fd, dist_comm fb fd, dist_comm fa fb]
    · rw [hφ₀_a, hφ₀_c, zero_sub, abs_neg, abs_of_nonneg (dist_nonneg (x := fa) (y := fc))]
    · rw [hφ₀_a, hφ₀_d, zero_sub, abs_neg, abs_of_nonneg (dist_nonneg (x := fa) (y := fd))]
    · rw [hφ₀_b, hφ₀_a, sub_zero, abs_le]
      constructor <;> linarith [dist_triangle fa fb fd, dist_triangle fb fa fd,
        dist_comm fa fd, dist_comm fb fd, dist_comm fa fb]
    · simp [dist_self]
    · rw [hφ₀_b, hφ₀_c, abs_le]
      have htri1 := dist_triangle fa fb fd
      have htri2 := dist_triangle fa fc fb
      have hcomm1 : dist fa fb = dist fb fa := dist_comm _ _
      have hcomm2 : dist fc fb = dist fb fc := dist_comm _ _
      constructor <;> linarith
    · rw [hφ₀_b, hφ₀_d, show dist fa fd - dist fb fd - dist fa fd = -dist fb fd by ring,
        abs_neg, abs_of_nonneg (dist_nonneg (x := fb) (y := fd))]
    · rw [hφ₀_c, hφ₀_a, sub_zero, abs_of_nonneg (dist_nonneg (x := fa) (y := fc)), dist_comm]
    · rw [hφ₀_c, hφ₀_b, abs_sub_comm, abs_le]
      have htri1 := dist_triangle fa fb fd
      have htri2 := dist_triangle fa fc fb
      have hcomm1 : dist fa fb = dist fb fa := dist_comm _ _
      have hcomm2 : dist fc fb = dist fb fc := dist_comm _ _
      constructor <;> linarith
    · simp [dist_self]
    · rw [hφ₀_c, hφ₀_d, dist_comm fa fc, dist_comm fa fd]
      exact abs_dist_sub_le fc fd fa
    · rw [hφ₀_d, hφ₀_a, sub_zero, abs_of_nonneg (dist_nonneg (x := fa) (y := fd)), dist_comm]
    · rw [hφ₀_d, hφ₀_b, show dist fa fd - (dist fa fd - dist fb fd) = dist fb fd by ring,
        abs_of_nonneg (dist_nonneg (x := fb) (y := fd)), dist_comm]
    · rw [hφ₀_d, hφ₀_c, dist_comm fa fc, dist_comm fa fd]
      exact abs_dist_sub_le fd fc fa
    · simp [dist_self]
  -- McShane extension `g x = inf_{i : Fin 4} (φ₀ i + dist (f x) (f (.inl i)))`
  let g : Fin 4 ⊕ Fin m → ℝ := fun x =>
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 => φ₀ i + dist (f x) (f (.inl i)))
  have hg_inl : ∀ i : Fin 4, g (.inl i) = φ₀ i := by
    intro i
    apply le_antisymm
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ i)) ?_
      simp [dist_self]
    · rw [Finset.le_inf'_iff]
      intro j _
      have := abs_le.mp (hφ₀_lip j i)
      linarith [dist_comm (f (.inl i)) (f (.inl j))]
  have hg_one_sided : ∀ u v : Fin 4 ⊕ Fin m, g u - g v ≤ dist (f u) (f v) := by
    intro u v
    have hle : g u - dist (f u) (f v) ≤ g v := by
      rw [Finset.le_inf'_iff]
      intro j _
      have hgu : g u ≤ φ₀ j + dist (f u) (f (.inl j)) := Finset.inf'_le _ (Finset.mem_univ j)
      have htri := dist_triangle (f u) (f v) (f (.inl j))
      linarith
    linarith
  have hg_lip : ∀ u v : Fin 4 ⊕ Fin m, |g u - g v| ≤ dist (f u) (f v) := by
    intro u v
    rw [abs_le]
    exact ⟨by linarith [hg_one_sided v u, dist_comm (f u) (f v)], hg_one_sided u v⟩
  refine ⟨g, fun u v _ => by rw [Real.dist_eq]; exact hg_lip u v, ?_⟩
  intro u v hne hnon
  rw [Real.dist_eq]
  rcases hnon_iff u v hne hnon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hg_inl a, hg_inl c, hφ₀_a, hφ₀_c, zero_sub, abs_neg, abs_of_nonneg (dist_nonneg (x := fa) (y := fc))]
  · rw [hg_inl c, hg_inl a, hφ₀_c, hφ₀_a, sub_zero, abs_of_nonneg (dist_nonneg (x := fa) (y := fc)), dist_comm]
  · rw [hg_inl b, hg_inl d, hφ₀_b, hφ₀_d,
      show dist fa fd - dist fb fd - dist fa fd = -dist fb fd by ring,
      abs_neg, abs_of_nonneg (dist_nonneg (x := fb) (y := fd))]
  · rw [hg_inl d, hg_inl b, hφ₀_d, hφ₀_b,
      show dist fa fd - (dist fa fd - dist fb fd) = dist fb fd by ring,
      abs_of_nonneg (dist_nonneg (x := fb) (y := fd)), dist_comm]

/-- `kmJoinC4 m` satisfies `MeetsComparison1D` for every `0`-hyperbolic space `X` and `m : ℕ`. -/
theorem meetsComparison1D_of_kmJoinC4 (m : ℕ) {X : Type*} [PseudoMetricSpace X]
    (hX : IsZeroHyperbolic X) : MeetsComparison1D (kmJoinC4 m) X := by
  intro f
  have h4 := hX (f (.inl 0)) (f (.inl 2)) (f (.inl 1)) (f (.inl 3))
  have hnon_iff : ∀ u v : Fin 4 ⊕ Fin m, u ≠ v → ¬ (kmJoinC4 m).Adj u v →
      (u = .inl 0 ∧ v = .inl 2) ∨ (u = .inl 2 ∧ v = .inl 0) ∨
      (u = .inl 1 ∧ v = .inl 3) ∨ (u = .inl 3 ∧ v = .inl 1) := by
    intro u v hne hnon
    rcases u with i | i <;> rcases v with j | j
    · simp only [kmJoinC4, cycleGraph] at hnon
      fin_cases i <;> fin_cases j <;>
        first
        | (exfalso; apply hnon; decide)
        | simp_all
    · exact absurd trivial hnon
    · exact absurd trivial hnon
    · exact absurd (fun h => hne (congrArg Sum.inr h)) hnon
  rw [le_max_iff] at h4
  rcases h4 with h1 | h2
  · have hnon_iff' : ∀ u v : Fin 4 ⊕ Fin m, u ≠ v → ¬ (kmJoinC4 m).Adj u v →
        (u = .inl 0 ∧ v = .inl 2) ∨ (u = .inl 2 ∧ v = .inl 0) ∨
        (u = .inl 3 ∧ v = .inl 1) ∨ (u = .inl 1 ∧ v = .inl 3) := by
      intro u v hne hnon
      rcases hnon_iff u v hne hnon with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    exact c4_1d_mcshane f 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith [dist_comm (f (.inl 1)) (f (.inl 3)), dist_comm (f (.inl 2)) (f (.inl 3)),
        dist_comm (f (.inl 0)) (f (.inl 1)), dist_comm (f (.inl 3)) (f (.inl 2))]) hnon_iff'
  · exact c4_1d_mcshane f 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith [dist_comm (f (.inl 0)) (f (.inl 3)), dist_comm (f (.inl 1)) (f (.inl 2))]) hnon_iff

/-- Class (C): Every `IsKmJoinC4 Γ` satisfies `MeetsComparison1D` (and hence `MeetsComparison`). -/
theorem meetsComparison1D_of_isKmJoinC4 {V : Type*} {Γ : SimpleGraph V}
    (hC : IsKmJoinC4 Γ) {X : Type*} [PseudoMetricSpace X] (hX : IsZeroHyperbolic X) :
    MeetsComparison1D Γ X := by
  obtain ⟨m, _, ⟨e⟩⟩ := hC
  exact meetsComparison1D_iso e (meetsComparison1D_of_kmJoinC4 m hX)

theorem meetsComparison_of_isKmJoinC4 {V : Type*} {Γ : SimpleGraph V}
    (hC : IsKmJoinC4 Γ) {X : Type*} [PseudoMetricSpace X] (hX : IsZeroHyperbolic X) :
    MeetsComparison Γ X :=
  meetsComparison1D_to_meetsComparison (meetsComparison1D_of_isKmJoinC4 hC hX)

/-- Special case `m = 0`: `C_4` satisfies `MeetsComparison1D` on every `0`-hyperbolic space. -/
theorem meetsComparison1D_of_cycle4 {X : Type*} [PseudoMetricSpace X] (hX : IsZeroHyperbolic X) :
    MeetsComparison1D (cycleGraph 4) X := by
  have e : cycleGraph 4 ≃g kmJoinC4 0 :=
    { toFun := Sum.inl
      invFun := fun x => match x with | .inl i => i | .inr j => Fin.elim0 j
      left_inv := fun i => rfl
      right_inv := fun x => match x with | .inl _ => rfl | .inr j => Fin.elim0 j
      map_rel_iff' := fun {a b} => Iff.rfl }
  exact meetsComparison1D_iso e (meetsComparison1D_of_kmJoinC4 0 hX)

end ClassC_KmJoinC4

section ClassD_CompK2DisjK1m

private lemma n2_tri (P Q R : ℝ × ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPQ : (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 ≤ a ^ 2)
    (hQR : (Q.1 - R.1) ^ 2 + (Q.2 - R.2) ^ 2 ≤ b ^ 2) :
    (P.1 - R.1) ^ 2 + (P.2 - R.2) ^ 2 ≤ (a + b) ^ 2 := by
  let pP : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then P.1 else P.2)
  let pQ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then Q.1 else Q.2)
  let pR : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then R.1 else R.2)
  have hd : ∀ U V : ℝ × ℝ, dist
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then U.1 else U.2))
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then V.1 else V.2)) =
      Real.sqrt ((U.1 - V.1) ^ 2 + (U.2 - V.2) ^ 2) := by
    intro U V; rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have h1 : Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) ≤ a := by
    rw [← Real.sqrt_sq ha]; exact Real.sqrt_le_sqrt hPQ
  have h2 : Real.sqrt ((Q.1 - R.1) ^ 2 + (Q.2 - R.2) ^ 2) ≤ b := by
    rw [← Real.sqrt_sq hb]; exact Real.sqrt_le_sqrt hQR
  have h3 : Real.sqrt ((P.1 - R.1) ^ 2 + (P.2 - R.2) ^ 2) ≤ a + b := by
    calc Real.sqrt ((P.1 - R.1) ^ 2 + (P.2 - R.2) ^ 2) = dist pP pR := (hd P R).symm
      _ ≤ dist pP pQ + dist pQ pR := dist_triangle pP pQ pR
      _ = Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) + Real.sqrt ((Q.1 - R.1) ^ 2 + (Q.2 - R.2) ^ 2) := by
          rw [hd P Q, hd Q R]
      _ ≤ a + b := add_le_add h1 h2
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h3
  rw [Real.mul_self_sqrt (by positivity)] at hsq
  linarith

private lemma compD_rays (h β δ : ℝ) (hh : 0 ≤ h) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∃ (a0 b0 d0 p0 : ℝ × ℝ) (γ_b γ_d γ_o : ℝ → ℝ × ℝ),
      (a0.1 - b0.1) ^ 2 + (a0.2 - b0.2) ^ 2 = (h + β) ^ 2 ∧
      (a0.1 - d0.1) ^ 2 + (a0.2 - d0.2) ^ 2 = (h + δ) ^ 2 ∧
      (b0.1 - d0.1) ^ 2 + (b0.2 - d0.2) ^ 2 = (β + δ) ^ 2 ∧
      γ_b 0 = p0 ∧ γ_d 0 = p0 ∧ γ_o 0 = p0 ∧
      γ_b β = b0 ∧ γ_d δ = d0 ∧
      (∀ s t : ℝ, (γ_b s - γ_b t).1 ^ 2 + (γ_b s - γ_b t).2 ^ 2 ≤ (s - t) ^ 2) ∧
      (∀ s t : ℝ, (γ_d s - γ_d t).1 ^ 2 + (γ_d s - γ_d t).2 ^ 2 ≤ (s - t) ^ 2) ∧
      (∀ s t : ℝ, (γ_o s - γ_o t).1 ^ 2 + (γ_o s - γ_o t).2 ^ 2 ≤ (s - t) ^ 2) ∧
      (∀ t : ℝ, 0 ≤ t → (h + t) ^ 2 ≤ (a0.1 - (γ_b t).1) ^ 2 + (a0.2 - (γ_b t).2) ^ 2) ∧
      (∀ t : ℝ, 0 ≤ t → (h + t) ^ 2 ≤ (a0.1 - (γ_d t).1) ^ 2 + (a0.2 - (γ_d t).2) ^ 2) ∧
      (∀ t : ℝ, 0 ≤ t → (h + t) ^ 2 ≤ (a0.1 - (γ_o t).1) ^ 2 + (a0.2 - (γ_o t).2) ^ 2) := by
  let p0 : ℝ × ℝ := (0, 0)
  let b0 : ℝ × ℝ := (-β, 0)
  let d0 : ℝ × ℝ := (δ, 0)
  let x_a : ℝ := if β + δ = 0 then 0 else h * (β - δ) / (β + δ)
  let y_a : ℝ := if β + δ = 0 then h else Real.sqrt ((h + β) ^ 2 - (x_a + β) ^ 2)
  let a0 : ℝ × ℝ := (x_a, y_a)
  have hrad_nn : 0 ≤ (h + β) ^ 2 - (x_a + β) ^ 2 := by
    by_cases hbd0 : β + δ = 0
    · have hβ0 : β = 0 := by linarith
      dsimp [x_a]; rw [if_pos hbd0, hβ0]; ring_nf; exact sq_nonneg h
    · dsimp [x_a]; rw [if_neg hbd0]
      have hid : (h + β) ^ 2 - (h * (β - δ) / (β + δ) + β) ^ 2 =
          4 * h * β * δ * (h + β + δ) / (β + δ) ^ 2 := by field_simp; ring
      rw [hid]; positivity
  have ha_b : (a0.1 - b0.1) ^ 2 + (a0.2 - b0.2) ^ 2 = (h + β) ^ 2 := by
    by_cases hbd0 : β + δ = 0
    · have hβ0 : β = 0 := by linarith
      dsimp [a0, b0, x_a, y_a]; rw [if_pos hbd0, if_pos hbd0, hβ0]; ring
    · simp only [a0, b0, y_a, if_neg hbd0, sub_zero]
      rw [sub_neg_eq_add, Real.sq_sqrt hrad_nn]; ring
  have ha_d : (a0.1 - d0.1) ^ 2 + (a0.2 - d0.2) ^ 2 = (h + δ) ^ 2 := by
    by_cases hbd0 : β + δ = 0
    · have hβ0 : β = 0 := by linarith
      have hδ0 : δ = 0 := by linarith
      dsimp [a0, d0, x_a, y_a]; rw [if_pos hbd0, if_pos hbd0, hδ0]; ring
    · simp only [a0, d0, y_a, if_neg hbd0, sub_zero]
      rw [Real.sq_sqrt hrad_nn]
      dsimp [x_a]; rw [if_neg hbd0]; field_simp; ring
  have hb_d : (b0.1 - d0.1) ^ 2 + (b0.2 - d0.2) ^ 2 = (β + δ) ^ 2 := by
    simp [b0, d0]; ring
  have ha_p : (a0.1 - p0.1) ^ 2 + (a0.2 - p0.2) ^ 2 ≥ h ^ 2 := by
    by_cases hbd0 : β + δ = 0
    · dsimp [a0, p0, x_a, y_a]; rw [if_pos hbd0, if_pos hbd0]; ring_nf; rfl
    · simp only [a0, p0, y_a, if_neg hbd0, sub_zero]
      rw [Real.sq_sqrt hrad_nn]
      have hid : x_a ^ 2 + ((h + β) ^ 2 - (x_a + β) ^ 2) - h ^ 2 =
          4 * h * β * δ / (β + δ) := by
        dsimp [x_a]; rw [if_neg hbd0]; field_simp; ring
      have hpos : 0 ≤ 4 * h * β * δ / (β + δ) := by positivity
      linarith
  have ha_seg_b : ∀ t : ℝ, 0 ≤ t → t ≤ β → ((-t - a0.1) ^ 2 + (0 - a0.2) ^ 2) ≥ (h + t) ^ 2 := by
    intro t ht0 htβ
    by_cases hbd0 : β + δ = 0
    · have hβ0 : β = 0 := by linarith
      have ht : t = 0 := by linarith
      subst ht; dsimp [a0, x_a, y_a]; rw [if_pos hbd0, if_pos hbd0]; ring_nf; rfl
    · simp only [a0, y_a, if_neg hbd0, zero_sub, neg_sq]
      rw [Real.sq_sqrt hrad_nn]
      have hid : (-t - x_a) ^ 2 + ((h + β) ^ 2 - (x_a + β) ^ 2) - (h + t) ^ 2 =
          4 * h * δ * (β - t) / (β + δ) := by
        dsimp [x_a]; rw [if_neg hbd0]; field_simp; ring
      have hpos : 0 ≤ 4 * h * δ * (β - t) / (β + δ) := by
        apply div_nonneg
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh) hδ) (by linarith)
        · linarith
      linarith
  have ha_seg_d : ∀ t : ℝ, 0 ≤ t → t ≤ δ → ((t - a0.1) ^ 2 + (0 - a0.2) ^ 2) ≥ (h + t) ^ 2 := by
    intro t ht0 htδ
    by_cases hbd0 : β + δ = 0
    · have hδ0 : δ = 0 := by linarith
      have ht : t = 0 := by linarith
      subst ht; dsimp [a0, x_a, y_a]; rw [if_pos hbd0, if_pos hbd0]; ring_nf; rfl
    · simp only [a0, y_a, if_neg hbd0, zero_sub, neg_sq]
      rw [Real.sq_sqrt hrad_nn]
      have hid : (t - x_a) ^ 2 + ((h + β) ^ 2 - (x_a + β) ^ 2) - (h + t) ^ 2 =
          4 * h * β * (δ - t) / (β + δ) := by
        dsimp [x_a]; rw [if_neg hbd0]; field_simp; ring
      have hpos : 0 ≤ 4 * h * β * (δ - t) / (β + δ) := by
        apply div_nonneg
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh) hβ) (by linarith)
        · linarith
      linarith
  let u_b : ℝ × ℝ := if 0 < h + β then ((b0.1 - a0.1) / (h + β), (b0.2 - a0.2) / (h + β)) else (-1, 0)
  let u_d : ℝ × ℝ := if 0 < h + δ then ((d0.1 - a0.1) / (h + δ), (d0.2 - a0.2) / (h + δ)) else (1, 0)
  let dap : ℝ := Real.sqrt ((p0.1 - a0.1) ^ 2 + (p0.2 - a0.2) ^ 2)
  let u_o : ℝ × ℝ := if 0 < dap then ((p0.1 - a0.1) / dap, (p0.2 - a0.2) / dap) else (0, -1)
  have hu_b : u_b.1 ^ 2 + u_b.2 ^ 2 = 1 := by
    dsimp [u_b]; split_ifs with hpos
    · rw [div_pow, div_pow, ← add_div, sub_sq_comm b0.1 a0.1, sub_sq_comm b0.2 a0.2, ha_b, div_self]
      positivity
    · norm_num
  have hu_d : u_d.1 ^ 2 + u_d.2 ^ 2 = 1 := by
    dsimp [u_d]; split_ifs with hpos
    · rw [div_pow, div_pow, ← add_div, sub_sq_comm d0.1 a0.1, sub_sq_comm d0.2 a0.2, ha_d, div_self]
      positivity
    · norm_num
  have hu_o : u_o.1 ^ 2 + u_o.2 ^ 2 = 1 := by
    dsimp [u_o]; split_ifs with hpos
    · rw [div_pow, div_pow, ← add_div]
      have hsq : dap ^ 2 = (p0.1 - a0.1) ^ 2 + (p0.2 - a0.2) ^ 2 := Real.sq_sqrt (by positivity)
      rw [← hsq, div_self]; positivity
    · norm_num
  let γ_b : ℝ → ℝ × ℝ := fun t => if t ≤ β then (-t, 0) else (b0.1 + (t - β) * u_b.1, b0.2 + (t - β) * u_b.2)
  let γ_d : ℝ → ℝ × ℝ := fun t => if t ≤ δ then (t, 0) else (d0.1 + (t - δ) * u_d.1, d0.2 + (t - δ) * u_d.2)
  let γ_o : ℝ → ℝ × ℝ := fun t => (p0.1 + t * u_o.1, p0.2 + t * u_o.2)
  let n2 : ℝ × ℝ → ℝ × ℝ → ℝ := fun P Q => (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2
  have hγb_lip : ∀ s t : ℝ, n2 (γ_b s) (γ_b t) ≤ (s - t) ^ 2 := by
    intro s t
    have one_side : ∀ x y : ℝ, x ≤ y → n2 (γ_b x) (γ_b y) ≤ (x - y) ^ 2 := by
      intro x y hxy
      dsimp [γ_b, n2]
      by_cases hx : x ≤ β <;> by_cases hy : y ≤ β
      · simp [hx, hy]; ring_nf; rfl
      · simp only [hx, ↓reduceIte, hy]
        have h1 : Real.sqrt (n2 (-x, 0) b0) ≤ β - x := by
          dsimp [n2, b0]; rw [show (-x - -β) ^ 2 + (0 - 0) ^ 2 = (β - x) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        have h2 : Real.sqrt (n2 b0 (b0.1 + (y - β) * u_b.1, b0.2 + (y - β) * u_b.2)) ≤ y - β := by
          simp only [n2]; rw [show (b0.1 - (b0.1 + (y - β) * u_b.1)) ^ 2 + (b0.2 - (b0.2 + (y - β) * u_b.2)) ^ 2 =
            (y - β) ^ 2 * (u_b.1 ^ 2 + u_b.2 ^ 2) by ring, hu_b, mul_one, Real.sqrt_sq (by linarith)]
        have htri : Real.sqrt (n2 (-x, 0) (b0.1 + (y - β) * u_b.1, b0.2 + (y - β) * u_b.2)) ≤
            Real.sqrt (n2 (-x, 0) b0) + Real.sqrt (n2 b0 (b0.1 + (y - β) * u_b.1, b0.2 + (y - β) * u_b.2)) := by
          have hd : ∀ u v : ℝ × ℝ, Real.sqrt (n2 u v) = dist
              ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then u.1 else u.2))
              ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then v.1 else v.2)) := by
            intro u v; rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [n2, Real.norm_eq_abs]
          rw [hd, hd, hd]; exact dist_triangle _ _ _
        have hsum : Real.sqrt (n2 (-x, 0) (b0.1 + (y - β) * u_b.1, b0.2 + (y - β) * u_b.2)) ≤ y - x := by linarith
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsum
        rw [Real.mul_self_sqrt (by dsimp [n2]; positivity)] at hsq
        linarith
      · exfalso; linarith
      · simp only [hx, ↓reduceIte, hy]
        rw [show (b0.1 + (x - β) * u_b.1 - (b0.1 + (y - β) * u_b.1)) ^ 2 +
            (b0.2 + (x - β) * u_b.2 - (b0.2 + (y - β) * u_b.2)) ^ 2 =
            (x - y) ^ 2 * (u_b.1 ^ 2 + u_b.2 ^ 2) by ring, hu_b, mul_one]
    rcases le_total s t with hst | hst
    · exact one_side s t hst
    · rw [show n2 (γ_b s) (γ_b t) = n2 (γ_b t) (γ_b s) by dsimp [n2]; ring,
          show (s - t) ^ 2 = (t - s) ^ 2 by ring]
      exact one_side t s hst
  have hγd_lip : ∀ s t : ℝ, n2 (γ_d s) (γ_d t) ≤ (s - t) ^ 2 := by
    intro s t
    have one_side : ∀ x y : ℝ, x ≤ y → n2 (γ_d x) (γ_d y) ≤ (x - y) ^ 2 := by
      intro x y hxy
      dsimp [γ_d, n2]
      by_cases hx : x ≤ δ <;> by_cases hy : y ≤ δ
      · simp [hx, hy]
      · simp only [hx, ↓reduceIte, hy]
        have h1 : Real.sqrt (n2 (x, 0) d0) ≤ δ - x := by
          dsimp [n2, d0]; rw [show (x - δ) ^ 2 + (0 - 0) ^ 2 = (δ - x) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        have h2 : Real.sqrt (n2 d0 (d0.1 + (y - δ) * u_d.1, d0.2 + (y - δ) * u_d.2)) ≤ y - δ := by
          simp only [n2]; rw [show (d0.1 - (d0.1 + (y - δ) * u_d.1)) ^ 2 + (d0.2 - (d0.2 + (y - δ) * u_d.2)) ^ 2 =
            (y - δ) ^ 2 * (u_d.1 ^ 2 + u_d.2 ^ 2) by ring, hu_d, mul_one, Real.sqrt_sq (by linarith)]
        have htri : Real.sqrt (n2 (x, 0) (d0.1 + (y - δ) * u_d.1, d0.2 + (y - δ) * u_d.2)) ≤
            Real.sqrt (n2 (x, 0) d0) + Real.sqrt (n2 d0 (d0.1 + (y - δ) * u_d.1, d0.2 + (y - δ) * u_d.2)) := by
          have hd : ∀ u v : ℝ × ℝ, Real.sqrt (n2 u v) = dist
              ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then u.1 else u.2))
              ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then v.1 else v.2)) := by
            intro u v; rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [n2, Real.norm_eq_abs]
          rw [hd, hd, hd]; exact dist_triangle _ _ _
        have hsum : Real.sqrt (n2 (x, 0) (d0.1 + (y - δ) * u_d.1, d0.2 + (y - δ) * u_d.2)) ≤ y - x := by linarith
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsum
        rw [Real.mul_self_sqrt (by dsimp [n2]; positivity)] at hsq
        linarith
      · exfalso; linarith
      · simp only [hx, ↓reduceIte, hy]
        rw [show (d0.1 + (x - δ) * u_d.1 - (d0.1 + (y - δ) * u_d.1)) ^ 2 +
            (d0.2 + (x - δ) * u_d.2 - (d0.2 + (y - δ) * u_d.2)) ^ 2 =
            (x - y) ^ 2 * (u_d.1 ^ 2 + u_d.2 ^ 2) by ring, hu_d, mul_one]
    rcases le_total s t with hst | hst
    · exact one_side s t hst
    · rw [show n2 (γ_d s) (γ_d t) = n2 (γ_d t) (γ_d s) by dsimp [n2]; ring,
          show (s - t) ^ 2 = (t - s) ^ 2 by ring]
      exact one_side t s hst
  have hγo_lip : ∀ s t : ℝ, n2 (γ_o s) (γ_o t) ≤ (s - t) ^ 2 := by
    intro s t
    dsimp [γ_o, n2]
    rw [show (p0.1 + s * u_o.1 - (p0.1 + t * u_o.1)) ^ 2 +
        (p0.2 + s * u_o.2 - (p0.2 + t * u_o.2)) ^ 2 =
        (s - t) ^ 2 * (u_o.1 ^ 2 + u_o.2 ^ 2) by ring, hu_o, mul_one]
  refine ⟨a0, b0, d0, p0, γ_b, γ_d, γ_o, ha_b, ha_d, hb_d,
    by simp [γ_b, hβ, p0], by simp [γ_d, hδ, p0], by simp [γ_o, p0],
    by simp [γ_b, b0], by simp [γ_d, d0],
    fun s t => by simpa [n2] using hγb_lip s t,
    fun s t => by simpa [n2] using hγd_lip s t,
    fun s t => by simpa [n2] using hγo_lip s t, ?_, ?_, ?_⟩
  · intro t ht0
    dsimp [γ_b]
    by_cases htβ : t ≤ β
    · simp only [htβ, ↓reduceIte]
      linarith [ha_seg_b t ht0 htβ, show (-t - a0.1) ^ 2 + (0 - a0.2) ^ 2 = (a0.1 - -t) ^ 2 + (a0.2 - 0) ^ 2 by ring]
    · simp only [htβ, ↓reduceIte]
      by_cases hpos : 0 < h + β
      · have hub : b0.1 + (t - β) * u_b.1 - a0.1 = (h + t) * u_b.1 ∧
            b0.2 + (t - β) * u_b.2 - a0.2 = (h + t) * u_b.2 := by
          dsimp [u_b]; rw [if_pos hpos]; constructor <;> (field_simp; ring)
        rw [show (a0.1 - (b0.1 + (t - β) * u_b.1)) ^ 2 + (a0.2 - (b0.2 + (t - β) * u_b.2)) ^ 2 =
            (b0.1 + (t - β) * u_b.1 - a0.1) ^ 2 + (b0.2 + (t - β) * u_b.2 - a0.2) ^ 2 by ring,
            hub.1, hub.2, show ((h + t) * u_b.1) ^ 2 + ((h + t) * u_b.2) ^ 2 =
            (h + t) ^ 2 * (u_b.1 ^ 2 + u_b.2 ^ 2) by ring, hu_b, mul_one]
      · have hh0 : h = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        have ha_eq : a0 = b0 := by
          have h0 : (a0.1 - b0.1) ^ 2 + (a0.2 - b0.2) ^ 2 = 0 := by rw [ha_b, hh0, hβ0]; ring
          have h1 : (a0.1 - b0.1) ^ 2 = 0 := by linarith [sq_nonneg (a0.1 - b0.1), sq_nonneg (a0.2 - b0.2)]
          have h2 : (a0.2 - b0.2) ^ 2 = 0 := by linarith [sq_nonneg (a0.1 - b0.1), sq_nonneg (a0.2 - b0.2)]
          exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))
        rw [ha_eq, hh0, hβ0]
        simp only [sub_zero, add_zero]
        rw [show (b0.1 - (b0.1 + t * u_b.1)) ^ 2 + (b0.2 - (b0.2 + t * u_b.2)) ^ 2 =
            t ^ 2 * (u_b.1 ^ 2 + u_b.2 ^ 2) by ring, hu_b, mul_one]
        simp
  · intro t ht0
    dsimp [γ_d]
    by_cases htδ : t ≤ δ
    · simp only [htδ, ↓reduceIte]
      linarith [ha_seg_d t ht0 htδ, show (t - a0.1) ^ 2 + (0 - a0.2) ^ 2 = (a0.1 - t) ^ 2 + (a0.2 - 0) ^ 2 by ring]
    · simp only [htδ, ↓reduceIte]
      by_cases hpos : 0 < h + δ
      · have hud : d0.1 + (t - δ) * u_d.1 - a0.1 = (h + t) * u_d.1 ∧
            d0.2 + (t - δ) * u_d.2 - a0.2 = (h + t) * u_d.2 := by
          dsimp [u_d]; rw [if_pos hpos]; constructor <;> (field_simp; ring)
        rw [show (a0.1 - (d0.1 + (t - δ) * u_d.1)) ^ 2 + (a0.2 - (d0.2 + (t - δ) * u_d.2)) ^ 2 =
            (d0.1 + (t - δ) * u_d.1 - a0.1) ^ 2 + (d0.2 + (t - δ) * u_d.2 - a0.2) ^ 2 by ring,
            hud.1, hud.2, show ((h + t) * u_d.1) ^ 2 + ((h + t) * u_d.2) ^ 2 =
            (h + t) ^ 2 * (u_d.1 ^ 2 + u_d.2 ^ 2) by ring, hu_d, mul_one]
      · have hh0 : h = 0 := by linarith
        have hδ0 : δ = 0 := by linarith
        have ha_eq : a0 = d0 := by
          have h0 : (a0.1 - d0.1) ^ 2 + (a0.2 - d0.2) ^ 2 = 0 := by rw [ha_d, hh0, hδ0]; ring
          have h1 : (a0.1 - d0.1) ^ 2 = 0 := by linarith [sq_nonneg (a0.1 - d0.1), sq_nonneg (a0.2 - d0.2)]
          have h2 : (a0.2 - d0.2) ^ 2 = 0 := by linarith [sq_nonneg (a0.1 - d0.1), sq_nonneg (a0.2 - d0.2)]
          exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))
        rw [ha_eq, hh0, hδ0]
        simp only [sub_zero, add_zero]
        rw [show (d0.1 - (d0.1 + t * u_d.1)) ^ 2 + (d0.2 - (d0.2 + t * u_d.2)) ^ 2 =
            t ^ 2 * (u_d.1 ^ 2 + u_d.2 ^ 2) by ring, hu_d, mul_one]
        simp
  · intro t ht0
    dsimp [γ_o]
    by_cases hpos : 0 < dap
    · have huo : p0.1 + t * u_o.1 - a0.1 = (dap + t) * u_o.1 ∧
          p0.2 + t * u_o.2 - a0.2 = (dap + t) * u_o.2 := by
        dsimp [u_o]; rw [if_pos hpos]; constructor <;> (field_simp; ring)
      rw [show (a0.1 - (p0.1 + t * u_o.1)) ^ 2 + (a0.2 - (p0.2 + t * u_o.2)) ^ 2 =
          (p0.1 + t * u_o.1 - a0.1) ^ 2 + (p0.2 + t * u_o.2 - a0.2) ^ 2 by ring,
          huo.1, huo.2, show ((dap + t) * u_o.1) ^ 2 + ((dap + t) * u_o.2) ^ 2 =
          (dap + t) ^ 2 * (u_o.1 ^ 2 + u_o.2 ^ 2) by ring, hu_o, mul_one]
      have hsq : h ^ 2 ≤ (p0.1 - a0.1) ^ 2 + (p0.2 - a0.2) ^ 2 := by
        linarith [ha_p, show (p0.1 - a0.1) ^ 2 + (p0.2 - a0.2) ^ 2 = (a0.1 - p0.1) ^ 2 + (a0.2 - p0.2) ^ 2 by ring]
      have hdap_ge : h ≤ dap := by
        dsimp only [dap]
        exact Real.le_sqrt_of_sq_le hsq
      exact pow_le_pow_left₀ (by linarith) (by linarith : h + t ≤ dap + t) 2
    · have hdap0 : dap = 0 := le_antisymm (not_lt.mp hpos) (Real.sqrt_nonneg _)
      have hap0 : (a0.1 - p0.1) ^ 2 + (a0.2 - p0.2) ^ 2 = 0 := by
        have := congrArg (· ^ 2) hdap0
        dsimp [dap] at this
        rw [Real.sq_sqrt (by positivity)] at this
        linarith [show (a0.1 - p0.1) ^ 2 + (a0.2 - p0.2) ^ 2 = (p0.1 - a0.1) ^ 2 + (p0.2 - a0.2) ^ 2 by ring]
      have hh0 : h = 0 := by
        have h2 : h ^ 2 ≤ 0 := by linarith [ha_p, hap0]
        exact sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg h))
      have ha_p_eq : a0.1 = p0.1 ∧ a0.2 = p0.2 := by
        have h1 : (a0.1 - p0.1) ^ 2 = 0 := by linarith [sq_nonneg (a0.1 - p0.1), sq_nonneg (a0.2 - p0.2)]
        have h2 : (a0.2 - p0.2) ^ 2 = 0 := by linarith [sq_nonneg (a0.1 - p0.1), sq_nonneg (a0.2 - p0.2)]
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
      simp only [ha_p_eq.1, ha_p_eq.2, hh0, zero_add]
      rw [show (p0.1 - (p0.1 + t * u_o.1)) ^ 2 + (p0.2 - (p0.2 + t * u_o.2)) ^ 2 =
          t ^ 2 * (u_o.1 ^ 2 + u_o.2 ^ 2) by ring, hu_o, mul_one]

/-- Class (D): `compK2DisjK1m m` satisfies `MeetsComparison` for every `0`-hyperbolic space `X`. -/
theorem meetsComparison_of_compK2DisjK1m (m : ℕ) {X : Type*} [PseudoMetricSpace X]
    (hX : IsZeroHyperbolic X) : MeetsComparison (compK2DisjK1m m) X := by
  intro f
  let b : Fin 2 ⊕ Fin (m + 1) := .inl 0
  let d : Fin 2 ⊕ Fin (m + 1) := .inl 1
  let a : Fin 2 ⊕ Fin (m + 1) := .inr 0
  let dab := dist (f a) (f b)
  let dad := dist (f a) (f d)
  let dbd := dist (f b) (f d)
  let h : ℝ := (dab + dad - dbd) / 2
  let β : ℝ := (dab + dbd - dad) / 2
  let δ : ℝ := (dad + dbd - dab) / 2
  have hh : 0 ≤ h := by
    dsimp [h, dab, dad, dbd]; linarith [dist_triangle (f b) (f a) (f d), dist_comm (f b) (f a), dist_comm (f a) (f d)]
  have hβ : 0 ≤ β := by
    dsimp [β, dab, dad, dbd]; linarith [dist_triangle (f a) (f b) (f d)]
  have hδ : 0 ≤ δ := by
    dsimp [δ, dab, dad, dbd]; linarith [dist_triangle (f a) (f d) (f b), dist_comm (f d) (f b)]
  have hdab : dist (f (.inr 0)) (f (.inl 0)) = h + β := by dsimp [h, β, dab, dad, dbd, a, b]; ring
  have hdad : dist (f (.inr 0)) (f (.inl 1)) = h + δ := by dsimp [h, δ, dab, dad, dbd, a, d]; ring
  have hdbd : dist (f (.inl 0)) (f (.inl 1)) = β + δ := by dsimp [β, δ, dab, dad, dbd, b, d]; ring
  obtain ⟨a0, b0, d0, p0, γ_b, γ_d, γ_o,
    ha_b, ha_d, hb_d, hγb0, hγd0, hγo0, hγb_b0, hγd_d0,
    hγb_lip, hγd_lip, hγo_lip, ha_γb, ha_γd, ha_γo⟩ := compD_rays h β δ hh hβ hδ
  let n2 : ℝ × ℝ → ℝ × ℝ → ℝ := fun P Q => (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2
  let tc : Fin (m + 1) → ℝ := fun i =>
    max 0 (max (dist (f a) (f (.inr i)) - h)
      (max (dist (f b) (f (.inr i)) - β) (dist (f d) (f (.inr i)) - δ)))
  let rayIdx : Fin (m + 1) → Fin 3 := fun i =>
    if dist (f b) (f (.inr i)) - β ≤ min (dist (f a) (f (.inr i)) - h) (dist (f d) (f (.inr i)) - δ) then 0
    else if dist (f d) (f (.inr i)) - δ ≤ min (dist (f a) (f (.inr i)) - h) (dist (f b) (f (.inr i)) - β) then 1
    else 2
  let φ : Fin 2 ⊕ Fin (m + 1) → ℝ × ℝ := fun v =>
    match v with
    | .inl 0 => b0
    | .inl 1 => d0
    | .inr 0 => a0
    | .inr i =>
      if rayIdx i = 0 then γ_b (tc i)
      else if rayIdx i = 1 then γ_d (tc i)
      else γ_o (tc i)
  have hφ_b : φ (.inl 0) = b0 := rfl
  have hφ_d : φ (.inl 1) = d0 := rfl
  have hφ_a : φ (.inr 0) = a0 := rfl
  have hφ_inr : ∀ i : Fin (m + 1), i ≠ 0 → φ (.inr i) =
      if rayIdx i = 0 then γ_b (tc i) else if rayIdx i = 1 then γ_d (tc i) else γ_o (tc i) := by
    intro i hi0
    cases i using Fin.cases with
    | zero => exact absurd rfl hi0
    | succ j => rfl
  refine meetsComparison_of_prod2 φ ?_ ?_
  · have htc_nn : ∀ i, 0 ≤ tc i := fun i => le_max_left _ _
    have htc_a_le : ∀ i, dist (f a) (f (.inr i)) - h ≤ max (dist (f b) (f (.inr i)) - β) (dist (f d) (f (.inr i)) - δ) := by
      intro i
      have h4 := hX (f b) (f d) (f a) (f (.inr i))
      rw [le_max_iff] at h4
      rcases h4 with h1 | h2
      · rw [le_max_iff]; right; linarith [hdbd, show dist (f b) (f a) = h + β by rw [dist_comm]; exact hdab]
      · rw [le_max_iff]; left; linarith [hdbd, show dist (f d) (f a) = h + δ by rw [dist_comm]; exact hdad]
    have htc_eq_max : ∀ i, tc i = max (dist (f b) (f (.inr i)) - β) (dist (f d) (f (.inr i)) - δ) := by
      intro i
      have hsum : 0 ≤ (dist (f b) (f (.inr i)) - β) + (dist (f d) (f (.inr i)) - δ) := by
        linarith [dist_triangle (f b) (f (.inr i)) (f d), hdbd, dist_comm (f (.inr i)) (f d)]
      have hmax_nn : 0 ≤ max (dist (f b) (f (.inr i)) - β) (dist (f d) (f (.inr i)) - δ) := by
        rcases le_total (dist (f b) (f (.inr i)) - β) (dist (f d) (f (.inr i)) - δ) with h1 | h1 <;>
          simp only [max_eq_right, max_eq_left, h1] <;> linarith
      dsimp [tc]
      rw [max_eq_right (htc_a_le i), max_eq_right hmax_nn]
    have htc_lip : ∀ i j, |tc i - tc j| ≤ dist (f (.inr i)) (f (.inr j)) := by
      intro i j
      have one_side : ∀ x y : Fin (m + 1), tc x - tc y ≤ dist (f (.inr x)) (f (.inr y)) := by
        intro x y
        rw [htc_eq_max x, htc_eq_max y, sub_le_iff_le_add, max_le_iff]
        constructor
        · have htri := dist_triangle (f b) (f (.inr y)) (f (.inr x))
          have hy : dist (f b) (f (.inr y)) - β ≤ max (dist (f b) (f (.inr y)) - β) (dist (f d) (f (.inr y)) - δ) := le_max_left _ _
          rw [dist_comm (f (.inr y)) (f (.inr x))] at htri; linarith
        · have htri := dist_triangle (f d) (f (.inr y)) (f (.inr x))
          have hy : dist (f d) (f (.inr y)) - δ ≤ max (dist (f b) (f (.inr y)) - β) (dist (f d) (f (.inr y)) - δ) := le_max_right _ _
          rw [dist_comm (f (.inr y)) (f (.inr x))] at htri; linarith
      rw [abs_le]
      exact ⟨by linarith [one_side j i, dist_comm (f (.inr i)) (f (.inr j))], one_side i j⟩
    have hn2_tri : ∀ P Q R : ℝ × ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        n2 P Q ≤ a ^ 2 → n2 Q R ≤ b ^ 2 → n2 P R ≤ (a + b) ^ 2 := fun P Q R a b ha hb h1 h2 =>
      n2_tri P Q R ha hb h1 h2
    have hn2_p0_φ : ∀ i : Fin (m + 1), i ≠ 0 → n2 p0 (φ (.inr i)) ≤ tc i ^ 2 := by
      intro i hi0
      rw [hφ_inr i hi0]
      split_ifs
      · rw [← hγb0]; simpa [n2, sub_zero] using hγb_lip 0 (tc i)
      · rw [← hγd0]; simpa [n2, sub_zero] using hγd_lip 0 (tc i)
      · rw [← hγo0]; simpa [n2, sub_zero] using hγo_lip 0 (tc i)
    have hn2_symm : ∀ P Q : ℝ × ℝ, n2 P Q = n2 Q P := fun P Q => by dsimp [n2]; ring
    have r0 : ∀ x, rayIdx x = 0 → dist (f b) (f (.inr x)) - β ≤ dist (f a) (f (.inr x)) - h ∧
        dist (f b) (f (.inr x)) - β ≤ dist (f d) (f (.inr x)) - δ ∧
        tc x = dist (f d) (f (.inr x)) - δ := by
      intro x hx
      dsimp [rayIdx] at hx; split_ifs at hx with h1 <;> try omega
      exact ⟨le_trans h1 (min_le_left _ _), le_trans h1 (min_le_right _ _),
        by rw [htc_eq_max, max_eq_right (le_trans h1 (min_le_right _ _))]⟩
    have r1 : ∀ x, rayIdx x = 1 → dist (f d) (f (.inr x)) - δ ≤ dist (f a) (f (.inr x)) - h ∧
        dist (f d) (f (.inr x)) - δ < dist (f b) (f (.inr x)) - β ∧
        tc x = dist (f b) (f (.inr x)) - β := by
      intro x hx
      dsimp [rayIdx] at hx; split_ifs at hx with h1 h2 <;> try omega
      have hnot : dist (f d) (f (.inr x)) - δ < dist (f b) (f (.inr x)) - β := by
        by_contra hcon
        exact h1 (le_min (by linarith [le_trans h2 (min_le_left _ _)]) (le_of_not_gt hcon))
      exact ⟨le_trans h2 (min_le_left _ _), hnot,
        by rw [htc_eq_max, max_eq_left (le_of_lt hnot)]⟩
    have r2 : ∀ x, rayIdx x = 2 → dist (f a) (f (.inr x)) - h < dist (f b) (f (.inr x)) - β ∧
        dist (f a) (f (.inr x)) - h < dist (f d) (f (.inr x)) - δ ∧
        dist (f b) (f (.inr x)) - β = dist (f d) (f (.inr x)) - δ ∧
        tc x = dist (f b) (f (.inr x)) - β := by
      intro x hx
      dsimp [rayIdx] at hx; split_ifs at hx with h1 h2 <;> try omega
      push_neg at h1 h2
      have ha1 : dist (f a) (f (.inr x)) - h < dist (f b) (f (.inr x)) - β := by
        rcases min_lt_iff.mp h1 with h' | h'
        · exact h'
        · rcases min_lt_iff.mp h2 with h'' | h''
          · linarith
          · exfalso; linarith
      have ha2 : dist (f a) (f (.inr x)) - h < dist (f d) (f (.inr x)) - δ := by
        rcases min_lt_iff.mp h2 with h' | h'
        · exact h'
        · linarith
      have h4' := hX (f d) (f (.inr x)) (f a) (f b)
      rw [le_max_iff] at h4'
      have heq1 : dist (f d) (f (.inr x)) - δ ≤ dist (f b) (f (.inr x)) - β := by
        rcases h4' with h' | h'
        · linarith only [h', hdad, hdbd, hdab, dist_comm (f d) (f a), dist_comm (f d) (f b), dist_comm (f (.inr x)) (f b)]
        · exfalso; linarith only [h', ha2, hdad, hdbd, hdab, dist_comm (f d) (f a), dist_comm (f d) (f b), dist_comm (f (.inr x)) (f a)]
      have h4' := hX (f b) (f (.inr x)) (f a) (f d)
      rw [le_max_iff] at h4'
      have heq2 : dist (f b) (f (.inr x)) - β ≤ dist (f d) (f (.inr x)) - δ := by
        rcases h4' with h' | h'
        · linarith only [h', hdad, hdbd, hdab, dist_comm (f b) (f a), dist_comm (f (.inr x)) (f d)]
        · exfalso; linarith only [h', ha1, hdad, hdbd, hdab, dist_comm (f b) (f a), dist_comm (f (.inr x)) (f a)]
      have heq : dist (f b) (f (.inr x)) - β = dist (f d) (f (.inr x)) - δ := le_antisymm heq2 heq1
      exact ⟨ha1, ha2, heq, by rw [htc_eq_max, max_eq_left heq1]⟩
    have edge_b_inr : ∀ i : Fin (m + 1), i ≠ 0 → n2 b0 (φ (.inr i)) ≤ dist (f b) (f (.inr i)) ^ 2 := by
      intro i hi0
      rw [hφ_inr i hi0]
      split_ifs with hr0 hr1
      · obtain ⟨_, _, htc_val⟩ := r0 i hr0
        have htri1 := dist_triangle (f d) (f b) (f (.inr i))
        have htri2 := dist_triangle (f b) (f (.inr i)) (f d)
        rw [dist_comm (f d) (f b)] at htri1
        rw [dist_comm (f (.inr i)) (f d)] at htri2
        have habs : |β - tc i| ≤ dist (f b) (f (.inr i)) := by
          rw [htc_val, abs_le]; constructor <;> linarith [hdbd]
        have hle : (β - tc i) ^ 2 ≤ dist (f b) (f (.inr i)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (dist_nonneg (x := f b) (y := f (.inr i)))]; exact habs)
        rw [← hγb_b0]; exact le_trans (hγb_lip β (tc i)) hle
      · obtain ⟨_, _, htc_val⟩ := r1 i hr1
        have htc_le : β + tc i ≤ dist (f b) (f (.inr i)) := by rw [htc_val]; linarith
        refine (hn2_tri b0 p0 (γ_d (tc i)) β (tc i) hβ (htc_nn i) ?_ ?_).trans
          (pow_le_pow_left₀ (by linarith [hβ, htc_nn i]) htc_le 2)
        · rw [← hγb_b0, ← hγb0]; simpa [n2, sub_zero] using hγb_lip β 0
        · rw [← hγd0]; simpa [n2, sub_zero] using hγd_lip 0 (tc i)
      · have hr2 : rayIdx i = 2 := Fin.ext (by have := (rayIdx i).isLt; omega)
        obtain ⟨_, _, _, htc_val⟩ := r2 i hr2
        have htc_le : β + tc i ≤ dist (f b) (f (.inr i)) := by rw [htc_val]; linarith
        refine (hn2_tri b0 p0 (γ_o (tc i)) β (tc i) hβ (htc_nn i) ?_ ?_).trans
          (pow_le_pow_left₀ (by linarith [hβ, htc_nn i]) htc_le 2)
        · rw [← hγb_b0, ← hγb0]; simpa [n2, sub_zero] using hγb_lip β 0
        · rw [← hγo0]; simpa [n2, sub_zero] using hγo_lip 0 (tc i)
    have edge_d_inr : ∀ i : Fin (m + 1), i ≠ 0 → n2 d0 (φ (.inr i)) ≤ dist (f d) (f (.inr i)) ^ 2 := by
      intro i hi0
      rw [hφ_inr i hi0]
      split_ifs with hr0 hr1
      · obtain ⟨_, _, htc_val⟩ := r0 i hr0
        have htc_le : δ + tc i ≤ dist (f d) (f (.inr i)) := by rw [htc_val]; linarith
        refine (hn2_tri d0 p0 (γ_b (tc i)) δ (tc i) hδ (htc_nn i) ?_ ?_).trans
          (pow_le_pow_left₀ (by linarith [hδ, htc_nn i]) htc_le 2)
        · rw [← hγd_d0, ← hγd0]; simpa [n2, sub_zero] using hγd_lip δ 0
        · rw [← hγb0]; simpa [n2, sub_zero] using hγb_lip 0 (tc i)
      · obtain ⟨_, _, htc_val⟩ := r1 i hr1
        have htri1 := dist_triangle (f b) (f d) (f (.inr i))
        have htri2 := dist_triangle (f d) (f (.inr i)) (f b)
        rw [dist_comm (f (.inr i)) (f b), dist_comm (f d) (f b)] at htri2
        have habs : |δ - tc i| ≤ dist (f d) (f (.inr i)) := by
          rw [htc_val, abs_le]; constructor <;> linarith only [htri1, htri2, hdbd]
        have hle : (δ - tc i) ^ 2 ≤ dist (f d) (f (.inr i)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (dist_nonneg (x := f d) (y := f (.inr i)))]; exact habs)
        rw [← hγd_d0]; exact le_trans (hγd_lip δ (tc i)) hle
      · have hr2 : rayIdx i = 2 := Fin.ext (by have := (rayIdx i).isLt; omega)
        obtain ⟨_, _, heq, htc_val⟩ := r2 i hr2
        have htc_le : δ + tc i ≤ dist (f d) (f (.inr i)) := by rw [htc_val, heq]; linarith
        refine (hn2_tri d0 p0 (γ_o (tc i)) δ (tc i) hδ (htc_nn i) ?_ ?_).trans
          (pow_le_pow_left₀ (by linarith [hδ, htc_nn i]) htc_le 2)
        · rw [← hγd_d0, ← hγd0]; simpa [n2, sub_zero] using hγd_lip δ 0
        · rw [← hγo0]; simpa [n2, sub_zero] using hγo_lip 0 (tc i)
    have edge_inr_inr : ∀ i j : Fin (m + 1), i ≠ 0 → j ≠ 0 → i ≠ j →
        n2 (φ (.inr i)) (φ (.inr j)) ≤ dist (f (.inr i)) (f (.inr j)) ^ 2 := by
      intro i j hi0 hj0 hij
      by_cases hsame : rayIdx i = rayIdx j
      · rw [hφ_inr i hi0, hφ_inr j hj0, hsame]
        have hle : (tc i - tc j) ^ 2 ≤ dist (f (.inr i)) (f (.inr j)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (dist_nonneg (x := f (.inr i)) (y := f (.inr j)))]; exact htc_lip i j)
        split_ifs
        · exact le_trans (hγb_lip (tc i) (tc j)) hle
        · exact le_trans (hγd_lip (tc i) (tc j)) hle
        · exact le_trans (hγo_lip (tc i) (tc j)) hle
      · have hsum_le : tc i + tc j ≤ dist (f (.inr i)) (f (.inr j)) := by
          have pair01 : ∀ x y, rayIdx x = 0 → rayIdx y = 1 → tc x + tc y ≤ dist (f (.inr x)) (f (.inr y)) := by
            intro x y hx hy
            obtain ⟨_, hbx, htx⟩ := r0 x hx
            obtain ⟨_, hdy, hty⟩ := r1 y hy
            have h4 := hX (f d) (f (.inr x)) (f b) (f (.inr y))
            rw [le_max_iff] at h4
            rcases h4 with h' | h'
            · linarith only [h', htx, hty, show dist (f d) (f b) = β + δ by rw [dist_comm]; exact hdbd]
            · exfalso; linarith only [h', hbx, hdy, dist_comm (f d) (f (.inr y)), dist_comm (f (.inr x)) (f b)]
          have pair02 : ∀ x y, rayIdx x = 0 → rayIdx y = 2 → tc x + tc y ≤ dist (f (.inr x)) (f (.inr y)) := by
            intro x y hx hy
            obtain ⟨hax, hbx, htx⟩ := r0 x hx
            obtain ⟨hay, _, heqy, hty⟩ := r2 y hy
            rcases lt_or_eq_of_le hbx with hlt | heq
            · have h4 := hX (f d) (f (.inr x)) (f b) (f (.inr y))
              rw [le_max_iff] at h4
              rcases h4 with h' | h'
              · linarith only [h', htx, hty, show dist (f d) (f b) = β + δ by rw [dist_comm]; exact hdbd]
              · exfalso; linarith only [h', hlt, heqy, dist_comm (f d) (f (.inr y)), dist_comm (f (.inr x)) (f b)]
            · have ha_le_b : dist (f a) (f (.inr x)) - h ≤ dist (f b) (f (.inr x)) - β := by
                have hmx := htc_a_le x
                rw [← heq, max_self] at hmx
                exact hmx
              have ha_eq : dist (f a) (f (.inr x)) - h = dist (f b) (f (.inr x)) - β :=
                le_antisymm ha_le_b hax
              have h4 := hX (f a) (f (.inr x)) (f b) (f (.inr y))
              rw [le_max_iff] at h4
              rcases h4 with h' | h'
              · linarith only [h', ha_eq, heq, htx, hty, hdab]
              · exfalso; linarith only [h', ha_eq, hay, dist_comm (f a) (f (.inr y)), dist_comm (f (.inr x)) (f b)]
          have pair12 : ∀ x y, rayIdx x = 1 → rayIdx y = 2 → tc x + tc y ≤ dist (f (.inr x)) (f (.inr y)) := by
            intro x y hx hy
            obtain ⟨hdx, hlt, htx⟩ := r1 x hx
            obtain ⟨_, hay, heqy, hty⟩ := r2 y hy
            have h4 := hX (f b) (f (.inr x)) (f d) (f (.inr y))
            rw [le_max_iff] at h4
            rcases h4 with h' | h'
            · linarith only [h', htx, hty, heqy, hdbd]
            · exfalso; linarith only [h', hlt, heqy, dist_comm (f b) (f (.inr y)), dist_comm (f (.inr x)) (f d)]
          generalize hi_r : rayIdx i = ri
          generalize hj_r : rayIdx j = rj
          fin_cases ri <;> fin_cases rj
          · exfalso; exact hsame (hi_r.trans hj_r.symm)
          · exact pair01 i j hi_r hj_r
          · exact pair02 i j hi_r hj_r
          · rw [add_comm, dist_comm]; exact pair01 j i hj_r hi_r
          · exfalso; exact hsame (hi_r.trans hj_r.symm)
          · exact pair12 i j hi_r hj_r
          · rw [add_comm, dist_comm]; exact pair02 j i hj_r hi_r
          · rw [add_comm, dist_comm]; exact pair12 j i hj_r hi_r
          · exfalso; exact hsame (hi_r.trans hj_r.symm)
        refine (hn2_tri (φ (.inr i)) p0 (φ (.inr j)) (tc i) (tc j) (htc_nn i) (htc_nn j) ?_ ?_).trans
          (pow_le_pow_left₀ (by linarith [htc_nn i, htc_nn j]) hsum_le 2)
        · rw [hn2_symm]; exact hn2_p0_φ i hi0
        · exact hn2_p0_φ j hj0
    intro u v hadj_uv
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u <;> fin_cases v
      · exact absurd rfl hadj_uv.1
      · exfalso; exact hadj_uv.2 (Or.inl ⟨rfl, rfl⟩)
      · exfalso; exact hadj_uv.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact absurd rfl hadj_uv.1
    · fin_cases u
      · by_cases hv0 : v = 0
        · subst hv0
          rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
          rw [hφ_b, hφ_a, show (b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2 =
              (a0.1 - b0.1) ^ 2 + (a0.2 - b0.2) ^ 2 by ring, ha_b, dist_comm, hdab]
        · exact edge_b_inr v hv0
      · by_cases hv0 : v = 0
        · subst hv0
          rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
          rw [hφ_d, hφ_a, show (d0.1 - a0.1) ^ 2 + (d0.2 - a0.2) ^ 2 =
              (a0.1 - d0.1) ^ 2 + (a0.2 - d0.2) ^ 2 by ring, ha_d, dist_comm, hdad]
        · exact edge_d_inr v hv0
    · fin_cases v
      · by_cases hu0 : u = 0
        · subst hu0
          rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
          rw [hφ_a, hφ_b, ha_b, hdab]
        · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hφ_b]
          rw [show ((φ (.inr u)).1 - b0.1) ^ 2 + ((φ (.inr u)).2 - b0.2) ^ 2 =
              n2 b0 (φ (.inr u)) by dsimp [n2]; ring, dist_comm]
          exact edge_b_inr u hu0
      · by_cases hu0 : u = 0
        · subst hu0
          rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
          rw [hφ_a, hφ_d, ha_d, hdad]
        · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hφ_d]
          rw [show ((φ (.inr u)).1 - d0.1) ^ 2 + ((φ (.inr u)).2 - d0.2) ^ 2 =
              n2 d0 (φ (.inr u)) by dsimp [n2]; ring, dist_comm]
          exact edge_d_inr u hu0
    · by_cases hu0 : u = 0
      · subst hu0
        by_cases hv0 : v = 0
        · subst hv0; exact absurd rfl hadj_uv.1
        · exfalso; exact hadj_uv.2 (Or.inr (Or.inr (Or.inl ⟨rfl, v, hv0, rfl⟩)))
      · by_cases hv0 : v = 0
        · subst hv0
          exfalso; exact hadj_uv.2 (Or.inr (Or.inr (Or.inr ⟨rfl, u, hu0, rfl⟩)))
        · exact edge_inr_inr u v hu0 hv0 (by intro h; subst h; exact hadj_uv.1 rfl)
  · intro u v hne hnon
    have hnon_cases : (u = b ∧ v = d) ∨ (u = d ∧ v = b) ∨
        (∃ i : Fin (m + 1), i ≠ 0 ∧ ((u = a ∧ v = .inr i) ∨ (u = .inr i ∧ v = a))) := by
      rcases u with u | u <;> rcases v with v | v
      · fin_cases u <;> fin_cases v <;> simp_all [compK2DisjK1m, b, d]
      · exfalso; apply hnon; refine ⟨hne, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, _, h2⟩ | ⟨j, _, h2⟩) <;> simp_all
      · exfalso; apply hnon; refine ⟨hne, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, _, h2⟩ | ⟨j, _, h2⟩) <;> simp_all
      · by_cases hu0 : u = 0
        · subst hu0; right; right; refine ⟨v, ?_, Or.inl ⟨rfl, rfl⟩⟩; intro h; subst h; exact hne rfl
        · by_cases hv0 : v = 0
          · subst hv0; right; right; refine ⟨u, hu0, Or.inr ⟨rfl, rfl⟩⟩
          · exfalso; apply hnon; refine ⟨hne, ?_⟩
            rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, _, h2⟩ | ⟨j, _, h2⟩) <;> simp_all
    rcases hnon_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · dsimp [b, d]; rw [hφ_b, hφ_d, hb_d, hdbd]
    · dsimp [b, d]; rw [hφ_d, hφ_b, show (d0.1 - b0.1) ^ 2 + (d0.2 - b0.2) ^ 2 = (b0.1 - d0.1) ^ 2 + (b0.2 - d0.2) ^ 2 by ring, hb_d, dist_comm, hdbd]
    · have htc_a : dist (f a) (f (.inr i)) ≤ h + tc i := by
        have : dist (f a) (f (.inr i)) - h ≤ tc i := le_max_of_le_right (le_max_left _ _)
        linarith
      have hsq : dist (f a) (f (.inr i)) ^ 2 ≤ (h + tc i) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htc_a 2
      dsimp [a]; rw [hφ_a, hφ_inr i hi0]; split_ifs
      · exact le_trans hsq (ha_γb (tc i) (le_max_left _ _))
      · exact le_trans hsq (ha_γd (tc i) (le_max_left _ _))
      · exact le_trans hsq (ha_γo (tc i) (le_max_left _ _))
    · have htc_a : dist (f a) (f (.inr i)) ≤ h + tc i := by
        have : dist (f a) (f (.inr i)) - h ≤ tc i := le_max_of_le_right (le_max_left _ _)
        linarith
      have hsq : dist (f a) (f (.inr i)) ^ 2 ≤ (h + tc i) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htc_a 2
      dsimp [a]; rw [hφ_a, hφ_inr i hi0, dist_comm]
      rw [show ((if rayIdx i = 0 then γ_b (tc i) else if rayIdx i = 1 then γ_d (tc i) else γ_o (tc i)).1 - a0.1) ^ 2 +
          ((if rayIdx i = 0 then γ_b (tc i) else if rayIdx i = 1 then γ_d (tc i) else γ_o (tc i)).2 - a0.2) ^ 2 =
          (a0.1 - (if rayIdx i = 0 then γ_b (tc i) else if rayIdx i = 1 then γ_d (tc i) else γ_o (tc i)).1) ^ 2 +
          (a0.2 - (if rayIdx i = 0 then γ_b (tc i) else if rayIdx i = 1 then γ_d (tc i) else γ_o (tc i)).2) ^ 2 by ring]
      split_ifs
      · exact le_trans hsq (ha_γb (tc i) (le_max_left _ _))
      · exact le_trans hsq (ha_γd (tc i) (le_max_left _ _))
      · exact le_trans hsq (ha_γo (tc i) (le_max_left _ _))

end ClassD_CompK2DisjK1m

