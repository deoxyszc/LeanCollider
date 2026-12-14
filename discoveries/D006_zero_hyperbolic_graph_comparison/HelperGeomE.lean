import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import HelperBase
import HelperGraph
import HelperGeom

open Classical

section ClassE_Octahedron3

/-- Abstract 6-point pseudo-metric satisfying the 0-hyperbolic four-point condition. -/
private structure Fin6ZeroHyp where
  d : Fin 6 → Fin 6 → ℝ
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  hyp : ∀ w x y z, d w x + d y z ≤ max (d w y + d x z) (d w z + d x y)

private lemma fin6_nonneg (M : Fin6ZeroHyp) (x y : Fin 6) : 0 ≤ M.d x y := by
  have h := M.tri x y x
  rw [M.self, M.comm y x] at h
  linarith

private lemma n2_tri (P Q R : ℝ × ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPQ : (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 ≤ a ^ 2)
    (hQR : (Q.1 - R.1) ^ 2 + (Q.2 - R.2) ^ 2 ≤ b ^ 2) :
    (P.1 - R.1) ^ 2 + (P.2 - R.2) ^ 2 ≤ (a + b) ^ 2 := by
  have hsq : ((P.1 - Q.1) * (Q.1 - R.1) + (P.2 - Q.2) * (Q.2 - R.2)) ^ 2 ≤ a ^ 2 * b ^ 2 := by
    nlinarith [sq_nonneg ((P.1 - Q.1) * (Q.2 - R.2) - (P.2 - Q.2) * (Q.1 - R.1))]
  nlinarith [mul_nonneg ha hb,
    show (P.1 - R.1) ^ 2 + (P.2 - R.2) ^ 2 =
      ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) + ((Q.1 - R.1) ^ 2 + (Q.2 - R.2) ^ 2) +
      2 * ((P.1 - Q.1) * (Q.1 - R.1) + (P.2 - Q.2) * (Q.2 - R.2)) by ring]

/-- Bridge-shrinking a pair `(a, b)` in a 6-point 0-hyperbolic space preserves all axioms,
preserves `d a b`, decreases all other cross-distances by `δ ≥ 0`, and achieves equality
with `conv(Fin 6 \ {a, b})`. -/
private lemma shrink_pair (M : Fin6ZeroHyp) (a b : Fin 6) (hab : a ≠ b) :
    ∃ M' : Fin6ZeroHyp,
      M'.d a b = M.d a b ∧
      (∀ x y, M'.d x y ≤ M.d x y) ∧
      (∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → M'.d x y = M.d x y) ∧
      (∃ u v : Fin 6, u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧
        M'.d a b + M'.d u v = max (M'.d a u + M'.d b v) (M'.d a v + M'.d b u)) := by
  let others : Finset (Fin 6) := Finset.univ.filter (fun u => u ≠ a ∧ u ≠ b)
  have h_ne : (others ×ˢ others).Nonempty := by
    have hu : ∃ u : Fin 6, u ≠ a ∧ u ≠ b := by
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hab
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    obtain ⟨u, hu1, hu2⟩ := hu
    exact ⟨(u, u), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, hu2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, hu2⟩⟩⟩
  let fuv : Fin 6 × Fin 6 → ℝ := fun p =>
    (max (M.d a p.1 + M.d b p.2) (M.d a p.2 + M.d b p.1) - M.d a b - M.d p.1 p.2) / 2
  let δ : ℝ := (others ×ˢ others).inf' h_ne fuv
  have hδ_nn : 0 ≤ δ := by
    rw [Finset.le_inf'_iff]
    intro p _
    dsimp [fuv]
    have h4 := M.hyp a b p.1 p.2
    linarith
  have hδ_le : ∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      δ ≤ (max (M.d a u + M.d b v) (M.d a v + M.d b u) - M.d a b - M.d u v) / 2 := by
    intro u v hua hub hva hvb
    change δ ≤ fuv (u, v)
    exact Finset.inf'_le fuv (by dsimp [others]; simp [hua, hub, hva, hvb])
  have hδ_mem : ∃ p ∈ others ×ˢ others, δ = fuv p := Finset.exists_mem_eq_inf' h_ne fuv
  let inAB : Fin 6 → Prop := fun x => x = a ∨ x = b
  let d' : Fin 6 → Fin 6 → ℝ := fun x y =>
    if (inAB x ∧ ¬ inAB y) ∨ (¬ inAB x ∧ inAB y) then M.d x y - δ else M.d x y
  have hd'_nn : ∀ x y, 0 ≤ d' x y := by
    intro x y
    dsimp [d']
    split_ifs with h
    · suffices hle : δ ≤ M.d x y by linarith
      rcases h with ⟨hxa, hy⟩ | ⟨hx, hya⟩
      · have hya' : y ≠ a := fun h => hy (Or.inl h)
        have hyb' : y ≠ b := fun h => hy (Or.inr h)
        have hle := hδ_le y y hya' hyb' hya' hyb'
        rw [M.self y, max_self] at hle
        rcases hxa with hxa' | hxb'
        · rw [hxa']; have htri := M.tri b a y; rw [M.comm b a] at htri; linarith
        · rw [hxb']; have htri := M.tri a b y; linarith
      · have hxa' : x ≠ a := fun h => hx (Or.inl h)
        have hxb' : x ≠ b := fun h => hx (Or.inr h)
        have hle := hδ_le x x hxa' hxb' hxa' hxb'
        rw [M.self x, max_self] at hle
        rcases hya with hya' | hyb'
        · rw [hya']; have htri := M.tri b a x; rw [M.comm b a] at htri; rw [M.comm a x] at hle htri; linarith
        · rw [hyb']; have htri := M.tri a b x; rw [M.comm b x] at hle htri; linarith
    · exact fin6_nonneg M x y
  have hd'_self : ∀ x, d' x x = 0 := fun x => by
    dsimp [d']; split_ifs with h
    · exfalso; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    · exact M.self x
  have hd'_comm : ∀ x y, d' x y = d' y x := fun x y => by
    dsimp [d']; split_ifs
    · exact congrArg (· - δ) (M.comm x y)
    · exfalso; tauto
    · exfalso; tauto
    · exact M.comm x y
  have hd'_tri : ∀ x y z, d' x z ≤ d' x y + d' y z := by
    intro x y z
    dsimp [d']
    by_cases hx : inAB x <;> by_cases hy : inAB y <;> by_cases hz : inAB z
    · simp [hx, hy, hz]; exact M.tri x y z
    · simp [hx, hy, hz]; linarith [M.tri x y z]
    · simp only [hx, hy, hz, and_self, not_true_eq_false, and_false, or_self, ↓reduceIte,
        not_false_eq_true, and_true, true_and, or_true, true_or]
      have hy1 : y ≠ a := fun h => hy (Or.inl h)
      have hy2 : y ≠ b := fun h => hy (Or.inr h)
      have hle := hδ_le y y hy1 hy2 hy1 hy2
      rw [M.self y, max_self] at hle
      have htri := M.tri x y z
      rcases hx with hx1 | hx2 <;> rcases hz with hz1 | hz2
      · rw [hx1, hz1, M.self a]; linarith [fin6_nonneg M a b, M.comm a y, M.comm b y, M.tri b a y, M.comm b a]
      · rw [hx1, hz2]; linarith [fin6_nonneg M a b, M.comm a y, M.comm b y, M.tri a b y, M.tri b a y, M.comm b a]
      · rw [hx2, hz1]; linarith [fin6_nonneg M a b, M.comm b a, M.comm a y, M.comm b y, M.tri a b y, M.tri b a y]
      · rw [hx2, hz2, M.self b]; linarith [fin6_nonneg M a b, M.comm a y, M.comm b y, M.tri a b y]
    · simp [hx, hy, hz]; linarith [M.tri x y z]
    · simp [hx, hy, hz]; linarith [M.tri x y z]
    · simp only [hx, hy, hz, and_self, not_true_eq_false, and_false, or_self, ↓reduceIte,
        not_false_eq_true, and_true, true_and, or_true, true_or]
      have hx1 : x ≠ a := fun h => hx (Or.inl h)
      have hx2 : x ≠ b := fun h => hx (Or.inr h)
      have hz1 : z ≠ a := fun h => hz (Or.inl h)
      have hz2 : z ≠ b := fun h => hz (Or.inr h)
      have hle := hδ_le x z hx1 hx2 hz1 hz2
      rcases le_total (M.d a x + M.d b z) (M.d a z + M.d b x) with hmx | hmx
      · rw [max_eq_right hmx] at hle
        rcases hy with hy1 | hy2
        · rw [hy1]; have htri1 := M.tri b a x; rw [M.comm b a] at htri1; linarith [M.comm x a, M.comm z a]
        · rw [hy2]; have htri1 := M.tri a b z; linarith [M.comm x b, M.comm z b]
      · rw [max_eq_left hmx] at hle
        rcases hy with hy1 | hy2
        · rw [hy1]; have htri1 := M.tri b a z; rw [M.comm b a] at htri1; linarith [M.comm x a, M.comm z a]
        · rw [hy2]; have htri1 := M.tri a b x; linarith [M.comm x b, M.comm z b]
    · simp [hx, hy, hz]; linarith [M.tri x y z]
    · simp [hx, hy, hz]; exact M.tri x y z
  have hd'_hyp : ∀ w x y z, d' w x + d' y z ≤ max (d' w y + d' x z) (d' w z + d' x y) := by
    intro w x y z
    dsimp [d']
    by_cases hw : inAB w <;> by_cases hx : inAB x <;> by_cases hy : inAB y <;> by_cases hz : inAB z
    all_goals simp only [hw, hx, hy, hz, and_self, not_true_eq_false, and_false, or_self, ↓reduceIte,
      not_false_eq_true, and_true, true_and, or_true, true_or]
    all_goals try (have := M.hyp w x y z; rw [le_max_iff] at this ⊢; rcases this with h | h <;> [left; right] <;> linarith; done)
    · have hy1 : y ≠ a := fun h => hy (Or.inl h)
      have hy2 : y ≠ b := fun h => hy (Or.inr h)
      have hz1 : z ≠ a := fun h => hz (Or.inl h)
      have hz2 : z ≠ b := fun h => hz (Or.inr h)
      have hle := hδ_le y z hy1 hy2 hz1 hz2
      rcases le_total (M.d a y + M.d b z) (M.d a z + M.d b y) with hmx | hmx
      · rw [max_eq_right hmx] at hle
        rcases hw with hw1 | hw2 <;> rcases hx with hx1 | hx2
        · rw [hw1, hx1, M.self a, zero_add]; rw [le_max_iff]; left
          have htri1 := M.tri b a y; have htri2 := M.tri b a z; rw [M.comm b a] at htri1 htri2; linarith
        · rw [hw1, hx2, le_max_iff]; right; linarith
        · rw [hw2, hx1, le_max_iff]; left; linarith [M.comm b a]
        · rw [hw2, hx2, M.self b, zero_add]; rw [le_max_iff]; left
          have htri1 := M.tri a b y; have htri2 := M.tri a b z; linarith
      · rw [max_eq_left hmx] at hle
        rcases hw with hw1 | hw2 <;> rcases hx with hx1 | hx2
        · rw [hw1, hx1, M.self a, zero_add]; rw [le_max_iff]; left
          have htri1 := M.tri b a y; have htri2 := M.tri b a z; rw [M.comm b a] at htri1 htri2; linarith
        · rw [hw1, hx2, le_max_iff]; left; linarith
        · rw [hw2, hx1, le_max_iff]; right; linarith [M.comm b a]
        · rw [hw2, hx2, M.self b, zero_add]; rw [le_max_iff]; left
          have htri1 := M.tri a b y; have htri2 := M.tri a b z; linarith
    · have hw1 : w ≠ a := fun h => hw (Or.inl h)
      have hw2 : w ≠ b := fun h => hw (Or.inr h)
      have hx1 : x ≠ a := fun h => hx (Or.inl h)
      have hx2 : x ≠ b := fun h => hx (Or.inr h)
      have hle := hδ_le w x hw1 hw2 hx1 hx2
      rcases le_total (M.d a w + M.d b x) (M.d a x + M.d b w) with hmx | hmx
      · rw [max_eq_right hmx] at hle
        rcases hy with hy1 | hy2 <;> rcases hz with hz1 | hz2
        · rw [hy1, hz1, M.self a, add_zero]; rw [le_max_iff]; left
          have htri1 := M.tri b a w; have htri2 := M.tri b a x; rw [M.comm b a] at htri1 htri2
          linarith [M.comm w a, M.comm x a]
        · rw [hy1, hz2, le_max_iff]; right; linarith [M.comm w a, M.comm w b, M.comm x a, M.comm x b]
        · rw [hy2, hz1, le_max_iff]; left; linarith [M.comm a b, M.comm w a, M.comm w b, M.comm x a, M.comm x b]
        · rw [hy2, hz2, M.self b, add_zero]; rw [le_max_iff]; left
          have htri1 := M.tri a b w; have htri2 := M.tri a b x; linarith [M.comm w b, M.comm x b]
      · rw [max_eq_left hmx] at hle
        rcases hy with hy1 | hy2 <;> rcases hz with hz1 | hz2
        · rw [hy1, hz1, M.self a, add_zero]; rw [le_max_iff]; left
          have htri1 := M.tri b a w; have htri2 := M.tri b a x; rw [M.comm b a] at htri1 htri2
          linarith [M.comm w a, M.comm x a]
        · rw [hy1, hz2, le_max_iff]; left; linarith [M.comm w a, M.comm w b, M.comm x a, M.comm x b]
        · rw [hy2, hz1, le_max_iff]; right; linarith [M.comm a b, M.comm w a, M.comm w b, M.comm x a, M.comm x b]
        · rw [hy2, hz2, M.self b, add_zero]; rw [le_max_iff]; left
          have htri1 := M.tri a b w; have htri2 := M.tri a b x; linarith [M.comm w b, M.comm x b]
  refine ⟨⟨d', hd'_self, hd'_comm, hd'_tri, hd'_hyp⟩, ?_, ?_, ?_, ?_⟩
  · dsimp [d']; simp [inAB]
  · intro x y; dsimp [d']; split_ifs; linarith; exact le_rfl
  · intro x y hxa hxb hya hyb; dsimp [d']; simp [inAB, hxa, hxb, hya, hyb]
  · obtain ⟨⟨u, v⟩, huv, hEq⟩ := hδ_mem
    have hu := (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).2
    have hv := (Finset.mem_filter.mp (Finset.mem_product.mp huv).2).2
    refine ⟨u, v, hu.1, hu.2, hv.1, hv.2, ?_⟩
    dsimp [fuv] at hEq
    have h1 : d' a b = M.d a b := by dsimp [d']; simp [inAB]
    have h2 : d' u v = M.d u v := by dsimp [d']; simp [inAB, hu.1, hu.2, hv.1, hv.2]
    have h3 : d' a u = M.d a u - δ := by dsimp [d']; simp [inAB, hu.1, hu.2]
    have h4 : d' b v = M.d b v - δ := by dsimp [d']; simp [inAB, hv.1, hv.2]
    have h5 : d' a v = M.d a v - δ := by dsimp [d']; simp [inAB, hv.1, hv.2]
    have h6 : d' b u = M.d b u - δ := by dsimp [d']; simp [inAB, hu.1, hu.2]
    try dsimp [fuv] at hEq
    dsimp only; rw [h1, h2, h3, h4, h5, h6]
    rcases le_total (M.d a u + M.d b v) (M.d a v + M.d b u) with h | h
    · have hle : M.d a u - δ + (M.d b v - δ) ≤ M.d a v - δ + (M.d b u - δ) := by linarith
      rw [max_eq_right hle]; rw [max_eq_right h] at hEq; linarith
    · have hle : M.d a v - δ + (M.d b u - δ) ≤ M.d a u - δ + (M.d b v - δ) := by linarith
      rw [max_eq_left hle]; rw [max_eq_left h] at hEq; linarith

/-- Soddy-triangle 2D realization for the 3-branch pinwheel configuration of `O_3`:
`{0, 5}` on branch A, `{1, 2}` on branch B, `{3, 4}` on branch C,
with non-edges `(0, 1)`, `(2, 3)`, `(4, 5)`. -/
private lemma o3_soddy (rx0 ry0 rx1 ry1 rx2 ry2 : ℝ)
    (hx0 : 0 ≤ rx0) (hy0 : 0 ≤ ry0) (hx1 : 0 ≤ rx1)
    (hy1 : 0 ≤ ry1) (hx2 : 0 ≤ rx2) (hy2 : 0 ≤ ry2) :
    ∃ P : Fin 6 → ℝ × ℝ,
      (rx0 + ry0) ^ 2 ≤ ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 ∧
      (rx1 + ry1) ^ 2 ≤ ((P 2).1 - (P 3).1) ^ 2 + ((P 2).2 - (P 3).2) ^ 2 ∧
      (rx2 + ry2) ^ 2 ≤ ((P 4).1 - (P 5).1) ^ 2 + ((P 4).2 - (P 5).2) ^ 2 ∧
      ((P 0).1 - (P 5).1) ^ 2 + ((P 0).2 - (P 5).2) ^ 2 ≤ (rx0 - ry2) ^ 2 ∧
      ((P 1).1 - (P 2).1) ^ 2 + ((P 1).2 - (P 2).2) ^ 2 ≤ (ry0 - rx1) ^ 2 ∧
      ((P 3).1 - (P 4).1) ^ 2 + ((P 3).2 - (P 4).2) ^ 2 ≤ (ry1 - rx2) ^ 2 ∧
      (∀ u ∈ ({0, 5} : Finset (Fin 6)), ∀ v ∈ ({1, 2} : Finset (Fin 6)),
        let ru := if u = 0 then rx0 else ry2
        let rv := if v = 1 then ry0 else rx1
        ((P u).1 - (P v).1) ^ 2 + ((P u).2 - (P v).2) ^ 2 ≤ (ru + rv) ^ 2) ∧
      (∀ u ∈ ({1, 2} : Finset (Fin 6)), ∀ v ∈ ({3, 4} : Finset (Fin 6)),
        let ru := if u = 1 then ry0 else rx1
        let rv := if v = 3 then ry1 else rx2
        ((P u).1 - (P v).1) ^ 2 + ((P u).2 - (P v).2) ^ 2 ≤ (ru + rv) ^ 2) ∧
      (∀ u ∈ ({3, 4} : Finset (Fin 6)), ∀ v ∈ ({0, 5} : Finset (Fin 6)),
        let ru := if u = 3 then ry1 else rx2
        let rv := if v = 0 then rx0 else ry2
        ((P u).1 - (P v).1) ^ 2 + ((P u).2 - (P v).2) ^ 2 ≤ (ru + rv) ^ 2) := by
  let rA := min rx0 ry2
  let rB := min ry0 rx1
  let rC := min ry1 rx2
  have hrA : 0 ≤ rA := le_min hx0 hy2
  have hrB : 0 ≤ rB := le_min hy0 hx1
  have hrC : 0 ≤ rC := le_min hy1 hx2
  let lAB := rA + rB
  let lBC := rB + rC
  let lCA := rC + rA
  let A : ℝ × ℝ := (0, 0)
  let B : ℝ × ℝ := (lAB, 0)
  let cx : ℝ := if lAB = 0 then rC else (lAB ^ 2 + lCA ^ 2 - lBC ^ 2) / (2 * lAB)
  let cy : ℝ := if lAB = 0 then 0 else Real.sqrt (lCA ^ 2 - cx ^ 2)
  let C : ℝ × ℝ := (cx, cy)
  have hrad : 0 ≤ lCA ^ 2 - cx ^ 2 := by
    by_cases h0 : lAB = 0
    · simp [cx, h0, lCA, show rA = 0 by linarith]
    · dsimp [cx]; rw [if_neg h0]
      have hid : lCA ^ 2 - ((lAB ^ 2 + lCA ^ 2 - lBC ^ 2) / (2 * lAB)) ^ 2 =
          4 * rA * rB * rC * (rA + rB + rC) / lAB ^ 2 := by
        have h0' : rA + rB ≠ 0 := h0
        dsimp [lAB, lBC, lCA]; field_simp; ring
      rw [hid]; positivity
  have hAB : (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 = lAB ^ 2 := by simp [A, B]
  have hCA : (C.1 - A.1) ^ 2 + (C.2 - A.2) ^ 2 = lCA ^ 2 := by
    by_cases h0 : lAB = 0
    · have hrA0 : rA = 0 := by linarith
      have hrB0 : rB = 0 := by linarith
      dsimp [C, A, cx, cy, lCA]; rw [if_pos h0, if_pos h0, hrA0]; ring
    · simp only [C, A, cy, if_neg h0, sub_zero]
      rw [Real.sq_sqrt hrad]; ring
  have hBC : (B.1 - C.1) ^ 2 + (B.2 - C.2) ^ 2 = lBC ^ 2 := by
    by_cases h0 : lAB = 0
    · have hrB0 : rB = 0 := by linarith
      dsimp [B, C, cx, cy, lBC]; rw [if_pos h0, if_pos h0, h0, hrB0]; ring
    · simp only [B, C, cy, if_neg h0, zero_sub, neg_sq]
      rw [Real.sq_sqrt hrad]
      dsimp [cx]; rw [if_neg h0]; field_simp; ring
  let unitVec : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ := fun P Q fb =>
    let d := Real.sqrt ((Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2)
    if 0 < d then ((Q.1 - P.1) / d, (Q.2 - P.2) / d) else fb
  have hunit_norm : ∀ (P Q fb : ℝ × ℝ), fb.1 ^ 2 + fb.2 ^ 2 = 1 →
      (unitVec P Q fb).1 ^ 2 + (unitVec P Q fb).2 ^ 2 = 1 := by
    intro P Q fb hfb; dsimp [unitVec]; split_ifs with h
    · rw [div_pow, div_pow, ← add_div]
      have hsq : Real.sqrt ((Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2) ^ 2 = (Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [hsq, div_self]
      intro h0
      have : Real.sqrt ((Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2) = 0 := by rw [h0, Real.sqrt_zero]
      linarith
    · exact hfb
  have hunit_col : ∀ (P Q fb : ℝ × ℝ) (L s t : ℝ), 0 ≤ L → 0 ≤ s → 0 ≤ t →
      fb.1 ^ 2 + fb.2 ^ 2 = 1 →
      (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 = L ^ 2 →
      let P' := (P.1 + s * (unitVec Q P (-fb.1, -fb.2)).1, P.2 + s * (unitVec Q P (-fb.1, -fb.2)).2)
      let Q' := (Q.1 + t * (unitVec P Q fb).1, Q.2 + t * (unitVec P Q fb).2)
      (P'.1 - Q'.1) ^ 2 + (P'.2 - Q'.2) ^ 2 = (s + L + t) ^ 2 := by
    intro P Q fb L s t hL hs ht hfb hPQ P' Q'
    by_cases hL0 : L = 0
    · subst hL0
      have h0 : (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 = 0 := by rw [hPQ]; ring
      have h1 : P.1 = Q.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (P.1 - Q.1), sq_nonneg (P.2 - Q.2)]))
      have h2 : P.2 = Q.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (P.1 - Q.1), sq_nonneg (P.2 - Q.2)]))
      have hPQ_eq : P = Q := Prod.ext h1 h2
      subst hPQ_eq
      dsimp [P', Q', unitVec]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_zero, lt_self_iff_false, ↓reduceIte]
      rw [show (P.1 + s * -fb.1 - (P.1 + t * fb.1)) ^ 2 + (P.2 + s * -fb.2 - (P.2 + t * fb.2)) ^ 2 =
          (s + 0 + t) ^ 2 * (fb.1 ^ 2 + fb.2 ^ 2) by ring, hfb, mul_one]
      ring
    · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      have hd1 : Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) = L := by rw [hPQ, Real.sqrt_sq hL]
      have hd2 : Real.sqrt ((Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2) = L := by
        rw [show (Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2 = (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 by ring, hd1]
      dsimp [P', Q', unitVec]
      simp only [hd1, hd2, if_pos hL_pos]
      have hid1 : P.1 + s * ((P.1 - Q.1) / L) - (Q.1 + t * ((Q.1 - P.1) / L)) = (s + L + t) * (P.1 - Q.1) / L := by
        field_simp; ring
      have hid2 : P.2 + s * ((P.2 - Q.2) / L) - (Q.2 + t * ((Q.2 - P.2) / L)) = (s + L + t) * (P.2 - Q.2) / L := by
        field_simp; ring
      rw [hid1, hid2, div_pow, div_pow, ← add_div]
      rw [show ((s + L + t) * (P.1 - Q.1)) ^ 2 + ((s + L + t) * (P.2 - Q.2)) ^ 2 =
          (s + L + t) ^ 2 * ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) by ring, hPQ]
      field_simp
  let addV : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ × ℝ := fun P u s => (P.1 + s * u.1, P.2 + s * u.2)
  let fbAB : ℝ × ℝ := (1, 0)
  let fbBA : ℝ × ℝ := (-1, 0)
  let fbBC : ℝ × ℝ := (0, 1)
  let fbCB : ℝ × ℝ := (0, -1)
  let fbCA : ℝ × ℝ := (-1, 0)
  let fbAC : ℝ × ℝ := (1, 0)
  let P : Fin 6 → ℝ × ℝ := fun i =>
    match i with
    | 0 => addV A (unitVec B A fbBA) (rx0 - rA)
    | 1 => addV B (unitVec A B fbAB) (ry0 - rB)
    | 2 => addV B (unitVec C B fbCB) (rx1 - rB)
    | 3 => addV C (unitVec B C fbBC) (ry1 - rC)
    | 4 => addV C (unitVec A C fbAC) (rx2 - rC)
    | 5 => addV A (unitVec C A fbCA) (ry2 - rA)
  have hP0 : P 0 = addV A (unitVec B A fbBA) (rx0 - rA) := rfl
  have hP1 : P 1 = addV B (unitVec A B fbAB) (ry0 - rB) := rfl
  have hP2 : P 2 = addV B (unitVec C B fbCB) (rx1 - rB) := rfl
  have hP3 : P 3 = addV C (unitVec B C fbBC) (ry1 - rC) := rfl
  have hP4 : P 4 = addV C (unitVec A C fbAC) (rx2 - rC) := rfl
  have hP5 : P 5 = addV A (unitVec C A fbCA) (ry2 - rA) := rfl
  have hsame_v : ∀ (V u1 u2 : ℝ × ℝ) (s1 s2 : ℝ), s1 = 0 ∨ s2 = 0 →
      (u1.1 ^ 2 + u1.2 ^ 2 = 1) → (u2.1 ^ 2 + u2.2 ^ 2 = 1) →
      ((addV V u1 s1).1 - (addV V u2 s2).1) ^ 2 + ((addV V u1 s1).2 - (addV V u2 s2).2) ^ 2 = (s1 - s2) ^ 2 := by
    intro V u1 u2 s1 s2 hs hu1 hu2
    dsimp [addV]
    rcases hs with rfl | rfl
    · rw [show (V.1 + 0 * u1.1 - (V.1 + s2 * u2.1)) ^ 2 + (V.2 + 0 * u1.2 - (V.2 + s2 * u2.2)) ^ 2 =
          s2 ^ 2 * (u2.1 ^ 2 + u2.2 ^ 2) by ring, hu2, mul_one]; ring
    · rw [show (V.1 + s1 * u1.1 - (V.1 + 0 * u2.1)) ^ 2 + (V.2 + s1 * u1.2 - (V.2 + 0 * u2.2)) ^ 2 =
          s1 ^ 2 * (u1.1 ^ 2 + u1.2 ^ 2) by ring, hu1, mul_one]; ring
  have htri_edge : ∀ (V₁ V₂ u1 u2 : ℝ × ℝ) (L s1 s2 : ℝ), 0 ≤ L → 0 ≤ s1 → 0 ≤ s2 →
      (V₁.1 - V₂.1) ^ 2 + (V₁.2 - V₂.2) ^ 2 = L ^ 2 →
      (u1.1 ^ 2 + u1.2 ^ 2 = 1) → (u2.1 ^ 2 + u2.2 ^ 2 = 1) →
      ((addV V₁ u1 s1).1 - (addV V₂ u2 s2).1) ^ 2 + ((addV V₁ u1 s1).2 - (addV V₂ u2 s2).2) ^ 2 ≤ (s1 + L + s2) ^ 2 := by
    intro V₁ V₂ u1 u2 L s1 s2 hL hs1 hs2 hV hu1 hu2
    have h1 : ((addV V₁ u1 s1).1 - V₁.1) ^ 2 + ((addV V₁ u1 s1).2 - V₁.2) ^ 2 ≤ s1 ^ 2 := by
      dsimp [addV]; rw [show (V₁.1 + s1 * u1.1 - V₁.1) ^ 2 + (V₁.2 + s1 * u1.2 - V₁.2) ^ 2 =
        s1 ^ 2 * (u1.1 ^ 2 + u1.2 ^ 2) by ring, hu1, mul_one]
    have h2 : (V₂.1 - (addV V₂ u2 s2).1) ^ 2 + (V₂.2 - (addV V₂ u2 s2).2) ^ 2 ≤ s2 ^ 2 := by
      dsimp [addV]; rw [show (V₂.1 - (V₂.1 + s2 * u2.1)) ^ 2 + (V₂.2 - (V₂.2 + s2 * u2.2)) ^ 2 =
        s2 ^ 2 * (u2.1 ^ 2 + u2.2 ^ 2) by ring, hu2, mul_one]
    have h12 := n2_tri (addV V₁ u1 s1) V₁ V₂ hs1 hL h1 (le_of_eq hV)
    exact n2_tri (addV V₁ u1 s1) V₂ (addV V₂ u2 s2) (by linarith) hs2 h12 h2
  have hrA_eq : rx0 - rA = 0 ∨ ry2 - rA = 0 := by
    rcases le_total rx0 ry2 with h | h <;> [left; right] <;> simp [rA, h]
  have hrB_eq : ry0 - rB = 0 ∨ rx1 - rB = 0 := by
    rcases le_total ry0 rx1 with h | h <;> [left; right] <;> simp [rB, h]
  have hrC_eq : ry1 - rC = 0 ∨ rx2 - rC = 0 := by
    rcases le_total ry1 rx2 with h | h <;> [left; right] <;> simp [rC, h]
  have hP01 : ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 = (rx0 + ry0) ^ 2 := by
    have := hunit_col A B fbAB lAB (rx0 - rA) (ry0 - rB) (by linarith) (sub_nonneg.mpr (min_le_left _ _))
      (sub_nonneg.mpr (min_le_left _ _)) (by norm_num [fbAB]) hAB
    rw [show (rx0 - rA) + lAB + (ry0 - rB) = rx0 + ry0 by dsimp [lAB]; ring] at this
    exact this
  have hP23 : ((P 2).1 - (P 3).1) ^ 2 + ((P 2).2 - (P 3).2) ^ 2 = (rx1 + ry1) ^ 2 := by
    have := hunit_col B C fbBC lBC (rx1 - rB) (ry1 - rC) (by linarith) (sub_nonneg.mpr (min_le_right _ _))
      (sub_nonneg.mpr (min_le_left _ _)) (by norm_num [fbBC]) hBC
    rw [show (rx1 - rB) + lBC + (ry1 - rC) = rx1 + ry1 by dsimp [lBC]; ring] at this
    exact this
  have hP45 : ((P 4).1 - (P 5).1) ^ 2 + ((P 4).2 - (P 5).2) ^ 2 = (rx2 + ry2) ^ 2 := by
    have := hunit_col C A fbCA lCA (rx2 - rC) (ry2 - rA) (by linarith) (sub_nonneg.mpr (min_le_right _ _))
      (sub_nonneg.mpr (min_le_right _ _)) (by norm_num [fbCA]) hCA
    rw [show (rx2 - rC) + lCA + (ry2 - rA) = rx2 + ry2 by dsimp [lCA]; ring] at this
    exact this
  refine ⟨P, le_of_eq hP01.symm, le_of_eq hP23.symm, le_of_eq hP45.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP0, hP5, show rx0 - ry2 = (rx0 - rA) - (ry2 - rA) by ring]
    exact le_of_eq (hsame_v A (unitVec B A fbBA) (unitVec C A fbCA) (rx0 - rA) (ry2 - rA) hrA_eq
      (hunit_norm B A fbBA (by norm_num [fbBA])) (hunit_norm C A fbCA (by norm_num [fbCA])))
  · rw [hP1, hP2, show ry0 - rx1 = (ry0 - rB) - (rx1 - rB) by ring]
    exact le_of_eq (hsame_v B (unitVec A B fbAB) (unitVec C B fbCB) (ry0 - rB) (rx1 - rB) hrB_eq
      (hunit_norm A B fbAB (by norm_num [fbAB])) (hunit_norm C B fbCB (by norm_num [fbCB])))
  · rw [hP3, hP4, show ry1 - rx2 = (ry1 - rC) - (rx2 - rC) by ring]
    exact le_of_eq (hsame_v C (unitVec B C fbBC) (unitVec A C fbAC) (ry1 - rC) (rx2 - rC) hrC_eq
      (hunit_norm B C fbBC (by norm_num [fbBC])) (hunit_norm A C fbAC (by norm_num [fbAC])))
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact le_of_eq hP01
    · rw [hP0, hP2]; simpa [show (rx0 - rA) + lAB + (rx1 - rB) = rx0 + rx1 by dsimp [lAB]; ring] using
        htri_edge A B (unitVec B A fbBA) (unitVec C B fbCB) lAB (rx0 - rA) (rx1 - rB) (by linarith)
          (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _)) hAB
          (hunit_norm B A fbBA (by norm_num [fbBA])) (hunit_norm C B fbCB (by norm_num [fbCB]))
    · rw [hP5, hP1]; simpa [show (ry2 - rA) + lAB + (ry0 - rB) = ry2 + ry0 by dsimp [lAB]; ring] using
        htri_edge A B (unitVec C A fbCA) (unitVec A B fbAB) lAB (ry2 - rA) (ry0 - rB) (by linarith)
          (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr (min_le_left _ _)) hAB
          (hunit_norm C A fbCA (by norm_num [fbCA])) (hunit_norm A B fbAB (by norm_num [fbAB]))
    · rw [hP5, hP2]; simpa [show (ry2 - rA) + lAB + (rx1 - rB) = ry2 + rx1 by dsimp [lAB]; ring] using
        htri_edge A B (unitVec C A fbCA) (unitVec C B fbCB) lAB (ry2 - rA) (rx1 - rB) (by linarith)
          (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr (min_le_right _ _)) hAB
          (hunit_norm C A fbCA (by norm_num [fbCA])) (hunit_norm C B fbCB (by norm_num [fbCB]))
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [hP1, hP3]; simpa [show (ry0 - rB) + lBC + (ry1 - rC) = ry0 + ry1 by dsimp [lBC]; ring] using
        htri_edge B C (unitVec A B fbAB) (unitVec B C fbBC) lBC (ry0 - rB) (ry1 - rC) (by linarith)
          (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _)) hBC
          (hunit_norm A B fbAB (by norm_num [fbAB])) (hunit_norm B C fbBC (by norm_num [fbBC]))
    · rw [hP1, hP4]; simpa [show (ry0 - rB) + lBC + (rx2 - rC) = ry0 + rx2 by dsimp [lBC]; ring] using
        htri_edge B C (unitVec A B fbAB) (unitVec A C fbAC) lBC (ry0 - rB) (rx2 - rC) (by linarith)
          (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _)) hBC
          (hunit_norm A B fbAB (by norm_num [fbAB])) (hunit_norm A C fbAC (by norm_num [fbAC]))
    · exact le_of_eq hP23
    · rw [hP2, hP4]; simpa [show (rx1 - rB) + lBC + (rx2 - rC) = rx1 + rx2 by dsimp [lBC]; ring] using
        htri_edge B C (unitVec C B fbCB) (unitVec A C fbAC) lBC (rx1 - rB) (rx2 - rC) (by linarith)
          (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr (min_le_right _ _)) hBC
          (hunit_norm C B fbCB (by norm_num [fbCB])) (hunit_norm A C fbAC (by norm_num [fbAC]))
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [hP3, hP0]; simpa [show (ry1 - rC) + lCA + (rx0 - rA) = ry1 + rx0 by dsimp [lCA]; ring] using
        htri_edge C A (unitVec B C fbBC) (unitVec B A fbBA) lCA (ry1 - rC) (rx0 - rA) (by linarith)
          (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _)) hCA
          (hunit_norm B C fbBC (by norm_num [fbBC])) (hunit_norm B A fbBA (by norm_num [fbBA]))
    · rw [hP3, hP5]; simpa [show (ry1 - rC) + lCA + (ry2 - rA) = ry1 + ry2 by dsimp [lCA]; ring] using
        htri_edge C A (unitVec B C fbBC) (unitVec C A fbCA) lCA (ry1 - rC) (ry2 - rA) (by linarith)
          (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _)) hCA
          (hunit_norm B C fbBC (by norm_num [fbBC])) (hunit_norm C A fbCA (by norm_num [fbCA]))
    · rw [hP4, hP0]; simpa [show (rx2 - rC) + lCA + (rx0 - rA) = rx2 + rx0 by dsimp [lCA]; ring] using
        htri_edge C A (unitVec A C fbAC) (unitVec B A fbBA) lCA (rx2 - rC) (rx0 - rA) (by linarith)
          (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr (min_le_left _ _)) hCA
          (hunit_norm A C fbAC (by norm_num [fbAC])) (hunit_norm B A fbBA (by norm_num [fbBA]))
    · exact le_of_eq hP45

private lemma o3_1d_side_aux (M : Fin6ZeroHyp) (a b c e u0 u1 : Fin 6)
    (heq_max : M.d a c + M.d b e = M.d a e + M.d b c)
    (hL_pos : 0 < M.d a c + M.d b e - M.d a b - M.d c e)
    (hside : M.d a c + M.d b e - M.d a b - M.d c e ≤
        (M.d u0 a + M.d u0 b - M.d a b) - (M.d u0 c + M.d u0 e - M.d c e) ∧
      M.d a c + M.d b e - M.d a b - M.d c e ≤
        (M.d u1 a + M.d u1 b - M.d a b) - (M.d u1 c + M.d u1 e - M.d c e))
    (hce4 : M.d c e + M.d u0 u1 ≤ M.d c u1 + M.d e u0)
    (huniv : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = e ∨ x = u0 ∨ x = u1)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hau0 : a ≠ u0) (hau1 : a ≠ u1)
    (hbc : b ≠ c) (hbe : b ≠ e) (hbu0 : b ≠ u0) (hbu1 : b ≠ u1)
    (hce : c ≠ e) (hcu0 : c ≠ u0) (hcu1 : c ≠ u1)
    (heu0 : e ≠ u0) (heu1 : e ≠ u1) (hu01 : u0 ≠ u1) :
    ∃ φ : Fin 6 → ℝ,
      M.d a b ≤ |φ a - φ b| ∧ M.d c e ≤ |φ c - φ e| ∧ M.d u0 u1 ≤ |φ u0 - φ u1| ∧
      (∀ x y : Fin 6, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = e) ∨ (x = e ∧ y = c) ∨
           (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u0)) →
        |φ x - φ y| ≤ M.d x y) := by
  let L : ℝ := (M.d a c + M.d b e - M.d a b - M.d c e) / 2
  let dab_u : Fin 6 → ℝ := fun u => (M.d u a + M.d u b - M.d a b) / 2
  let dce_u : Fin 6 → ℝ := fun u => (M.d u c + M.d u e - M.d c e) / 2
  let ra : ℝ := dce_u a - L
  let rb : ℝ := dce_u b - L
  have hra_nn : 0 ≤ ra := by dsimp [ra, dce_u, L]; linarith [M.tri b a e, M.comm b a]
  have hrb_nn : 0 ≤ rb := by dsimp [rb, dce_u, L]; linarith [M.tri a b c, M.comm a b]
  have hrab : ra + rb = M.d a b := by dsimp [ra, rb, dce_u, L]; linarith
  -- C4 realization on {c, u0, e, u1}
  let ψ : Fin 6 → ℝ := fun x =>
    if x = c then 0
    else if x = u0 then M.d c u1 - M.d u0 u1
    else if x = e then M.d c e
    else M.d c u1
  have hψ_c : ψ c = 0 := by simp [ψ]
  have hψ_u0 : ψ u0 = M.d c u1 - M.d u0 u1 := by simp [ψ, hcu0.symm]
  have hψ_e : ψ e = M.d c e := by dsimp [ψ]; rw [if_neg hce.symm, if_neg heu0, if_pos rfl]
  have hψ_u1 : ψ u1 = M.d c u1 := by simp only [ψ, hcu1.symm, hu01.symm, heu1.symm, ↓reduceIte]
  have hψ_lip : ∀ x y : Fin 6, (x = c ∨ x = e ∨ x = u0 ∨ x = u1) →
      (y = c ∨ y = e ∨ y = u0 ∨ y = u1) → |ψ x - ψ y| ≤ M.d x y := by
    intro x y hx hy
    have hc_u1_u0 : |M.d c u1 - M.d u0 u1| ≤ M.d c u0 := by
      rw [abs_le]; constructor <;> linarith [M.tri c u0 u1, M.tri c u1 u0, M.tri u0 c u1, M.comm u0 u1, M.comm c u0, M.comm c u1, M.comm u0 c]
    have he_u0 : |M.d c u1 - M.d u0 u1 - M.d c e| ≤ M.d u0 e := by
      rw [abs_le]; constructor
      · linarith [M.tri c e u0, M.tri e u0 u1, M.comm e u0, M.comm c e, M.comm u0 u1, M.comm c u0, M.comm c u1, hce4]
      · linarith [M.tri c e u0, M.tri c u0 u1, M.comm c u1, M.comm u0 u1, M.comm u0 e, M.comm e u0, M.comm e c, M.comm c u0]
    have hu1_e : |M.d c e - M.d c u1| ≤ M.d e u1 := by
      rw [abs_le]; constructor <;> linarith [M.tri c e u1, M.tri c u1 e, M.comm e u1, M.comm e c]
    rcases hx with hxc | hxe | hxu0 | hxu1 <;> rcases hy with hyc | hye | hyu0 | hyu1
    · rw [hxc, hyc, sub_self, abs_zero, M.self]
    · rw [hxc, hye, hψ_c, hψ_e, zero_sub, abs_neg, abs_of_nonneg (fin6_nonneg M c e)]
    · rw [hxc, hyu0, hψ_c, hψ_u0, zero_sub, abs_neg]; exact hc_u1_u0
    · rw [hxc, hyu1, hψ_c, hψ_u1, zero_sub, abs_neg, abs_of_nonneg (fin6_nonneg M c u1)]
    · rw [hxe, hyc, hψ_e, hψ_c, sub_zero, abs_of_nonneg (fin6_nonneg M c e), M.comm]
    · rw [hxe, hye, sub_self, abs_zero, M.self]
    · rw [hxe, hyu0, hψ_e, hψ_u0, abs_sub_comm, M.comm e u0]; exact he_u0
    · rw [hxe, hyu1, hψ_e, hψ_u1]; exact hu1_e
    · rw [hxu0, hyc, hψ_u0, hψ_c, sub_zero, M.comm u0 c]; exact hc_u1_u0
    · rw [hxu0, hye, hψ_u0, hψ_e]; exact he_u0
    · rw [hxu0, hyu0, sub_self, abs_zero, M.self]
    · rw [hxu0, hyu1, hψ_u0, hψ_u1, show M.d c u1 - M.d u0 u1 - M.d c u1 = -M.d u0 u1 by ring, abs_neg, abs_of_nonneg (fin6_nonneg M u0 u1)]
    · rw [hxu1, hyc, hψ_u1, hψ_c, sub_zero, abs_of_nonneg (fin6_nonneg M c u1), M.comm]
    · rw [hxu1, hye, hψ_u1, hψ_e, abs_sub_comm, M.comm u1 e]; exact hu1_e
    · rw [hxu1, hyu0, hψ_u1, hψ_u0, show M.d c u1 - (M.d c u1 - M.d u0 u1) = M.d u0 u1 by ring, abs_of_nonneg (fin6_nonneg M u0 u1), M.comm]
    · rw [hxu1, hyu1, sub_self, abs_zero, M.self]
  have hdab_side : ∀ x, (x = c ∨ x = e ∨ x = u0 ∨ x = u1) → L ≤ dab_u x - dce_u x := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · have : dce_u x = 0 := by dsimp [dce_u]; rw [M.self x, zero_add, sub_self, zero_div]
      rw [this, sub_zero]; dsimp [dab_u, L]; linarith [M.tri e x b, M.comm e x, M.comm e b, M.comm x a, M.comm x b]
    · have : dce_u x = 0 := by dsimp [dce_u]; rw [M.self x, add_zero, M.comm x c, sub_self, zero_div]
      rw [this, sub_zero]; dsimp [dab_u, L]; linarith [M.tri c x a, M.comm c x, M.comm c a, M.comm x a, M.comm x b]
    · dsimp [dab_u, dce_u, L]; linarith [hside.1]
    · dsimp [dab_u, dce_u, L]; linarith [hside.2]
  have hdab_a : ∀ x, (x = c ∨ x = e ∨ x = u0 ∨ x = u1) → ra + dab_u x ≤ M.d a x := by
    intro x hx
    have hx' := hdab_side x hx
    dsimp [ra, dab_u, dce_u, L] at hx' ⊢
    have h1 := M.hyp x b a e; have h2 := M.hyp x b a c; have h3 := M.hyp x a c e
    rw [le_max_iff] at h1 h2 h3
    rcases h1 with h1 | h1
    · linarith [M.comm x a, M.comm x b]
    · rcases h2 with h2 | h2
      · linarith [h2, heq_max, M.comm x a, M.comm x b, M.comm a c, M.comm b c]
      · rcases h3 with h3 | h3
        · linarith [h1, h3, hx', hL_pos, M.comm a b, M.comm x a, M.comm x b, M.comm x c, M.comm x e, M.comm a e, M.comm a c, M.comm b e, M.comm b c]
        · linarith [h2, h3, hx', hL_pos, M.comm a b, M.comm x a, M.comm x b, M.comm x c, M.comm x e, M.comm a e, M.comm a c, M.comm b e, M.comm b c]
  have hdab_b : ∀ x, (x = c ∨ x = e ∨ x = u0 ∨ x = u1) → rb + dab_u x ≤ M.d b x := by
    intro x hx
    have hx' := hdab_side x hx
    dsimp [rb, dab_u, dce_u, L] at hx' ⊢
    have h1 := M.hyp x a b c; have h2 := M.hyp x a b e; have h3 := M.hyp x b c e
    rw [le_max_iff] at h1 h2 h3
    rcases h1 with h1 | h1
    · linarith [M.comm x a, M.comm x b]
    · rcases h2 with h2 | h2
      · linarith [h2, heq_max, M.comm x a, M.comm x b, M.comm a e, M.comm b e]
      · rcases h3 with h3 | h3
        · linarith [h1, h3, hx', hL_pos, heq_max, M.comm a b, M.comm c e, M.comm x a, M.comm x b, M.comm x c, M.comm x e, M.comm a e, M.comm a c, M.comm b e, M.comm b c]
        · linarith [h2, h3, hx', hL_pos, heq_max, M.comm a b, M.comm c e, M.comm x a, M.comm x b, M.comm x c, M.comm x e, M.comm a e, M.comm a c, M.comm b e, M.comm b c]
  have hdab_sum : ∀ x y, (x = c ∨ x = e ∨ x = u0 ∨ x = u1) →
      (y = c ∨ y = e ∨ y = u0 ∨ y = u1) → M.d x y ≤ dab_u x + dab_u y := by
    intro x y hx hy
    have hxa : M.d a x = ra + dab_u x := by
      have := hdab_a x hx; have := hdab_b x hx
      dsimp [dab_u] at *; linarith [hrab, M.comm a x, M.comm b x]
    have hxb : M.d b x = rb + dab_u x := by
      have := hdab_a x hx; have := hdab_b x hx
      dsimp [dab_u] at *; linarith [hrab, M.comm a x, M.comm b x]
    have hya : M.d a y = ra + dab_u y := by
      have := hdab_a y hy; have := hdab_b y hy
      dsimp [dab_u] at *; linarith [hrab, M.comm a y, M.comm b y]
    have hyb : M.d b y = rb + dab_u y := by
      have := hdab_a y hy; have := hdab_b y hy
      dsimp [dab_u] at *; linarith [hrab, M.comm a y, M.comm b y]
    have hxy := M.hyp x y a b
    rw [le_max_iff] at hxy
    rcases hxy with h | h <;> linarith [hxa, hxb, hya, hyb, hrab, M.comm a x, M.comm b x, M.comm a y, M.comm b y]
  let S4 : Finset (Fin 6) := {c, e, u0, u1}
  have hS4_ne : S4.Nonempty := ⟨c, by simp [S4]⟩
  let lo : ℝ := S4.sup' hS4_ne (fun x => ψ x - dab_u x)
  let hi : ℝ := S4.inf' hS4_ne (fun x => ψ x + dab_u x)
  have hlo_le_hi : lo ≤ hi := by
    rw [Finset.sup'_le_iff]
    intro x hx
    rw [Finset.le_inf'_iff]
    intro y hy
    have hx' : x = c ∨ x = e ∨ x = u0 ∨ x = u1 := by simpa [S4] using hx
    have hy' : y = c ∨ y = e ∨ y = u0 ∨ y = u1 := by simpa [S4] using hy
    have hlip := (abs_le.mp (hψ_lip x y hx' hy')).2
    linarith [hdab_sum x y hx' hy']
  let t : ℝ := -(lo + hi) / 2
  let φ : Fin 6 → ℝ := fun x =>
    if x = a then -ra
    else if x = b then rb
    else ψ x + t
  have hφ_a : φ a = -ra := by simp [φ]
  have hφ_b : φ b = rb := by simp [φ, hab.symm]
  have hφ_c : φ c = ψ c + t := by simp [φ, hac.symm, hbc.symm]
  have hφ_e : φ e = ψ e + t := by simp [φ, hae.symm, hbe.symm]
  have hφ_u0 : φ u0 = ψ u0 + t := by simp [φ, hau0.symm, hbu0.symm]
  have hφ_u1 : φ u1 = ψ u1 + t := by simp [φ, hau1.symm, hbu1.symm]
  have hψ_bound : ∀ x, (x = c ∨ x = e ∨ x = u0 ∨ x = u1) → |ψ x + t| ≤ dab_u x := by
    intro x hx
    have hxS : x ∈ S4 := by rcases hx with rfl | rfl | rfl | rfl <;> simp [S4]
    have h1 : ψ x - dab_u x ≤ lo := Finset.le_sup' (fun z => ψ z - dab_u z) hxS
    have h2 : hi ≤ ψ x + dab_u x := Finset.inf'_le (fun z => ψ z + dab_u z) hxS
    dsimp [t]; rw [abs_le]; constructor <;> linarith [hlo_le_hi]
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [hφ_a, hφ_b, show -ra - rb = -(ra + rb) by ring, abs_neg, abs_of_nonneg (by linarith), hrab]
  · rw [hφ_c, hφ_e, hψ_c, hψ_e, show 0 + t - (M.d c e + t) = -M.d c e by ring, abs_neg, abs_of_nonneg (fin6_nonneg M _ _)]
  · rw [hφ_u0, hφ_u1, hψ_u0, hψ_u1, show M.d c u1 - M.d u0 u1 + t - (M.d c u1 + t) = -M.d u0 u1 by ring, abs_neg, abs_of_nonneg (fin6_nonneg M _ _)]
  · intro x y hne hnot
    have hax : ∀ z, (z = c ∨ z = e ∨ z = u0 ∨ z = u1) → |φ a - (ψ z + t)| ≤ M.d a z := by
      intro z hz; rw [hφ_a]; have := abs_le.mp (hψ_bound z hz); have := hdab_a z hz
      rw [abs_le]; constructor <;> linarith
    have hbx : ∀ z, (z = c ∨ z = e ∨ z = u0 ∨ z = u1) → |φ b - (ψ z + t)| ≤ M.d b z := by
      intro z hz; rw [hφ_b]; have := abs_le.mp (hψ_bound z hz); have := hdab_b z hz
      rw [abs_le]; constructor <;> linarith
    have hxy_s : ∀ x y, (x = c ∨ x = e ∨ x = u0 ∨ x = u1) → (y = c ∨ y = e ∨ y = u0 ∨ y = u1) →
        |(ψ x + t) - (ψ y + t)| ≤ M.d x y := by
      intro x y hx hy; simpa [show ψ x + t - (ψ y + t) = ψ x - ψ y by ring] using hψ_lip x y hx hy
    rcases huniv x with hxa | hxb | hxc | hxe | hxu0 | hxu1 <;>
      rcases huniv y with hya | hyb | hyc | hye | hyu0 | hyu1
    · rw [hxa, hya] at hne; exact absurd rfl hne
    · exfalso; apply hnot; left; exact ⟨hxa, hyb⟩
    · rw [hxa, hyc, hφ_c]; exact hax c (Or.inl rfl)
    · rw [hxa, hye, hφ_e]; exact hax e (Or.inr (Or.inl rfl))
    · rw [hxa, hyu0, hφ_u0]; exact hax u0 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hxa, hyu1, hφ_u1]; exact hax u1 (Or.inr (Or.inr (Or.inr rfl)))
    · exfalso; apply hnot; right; left; exact ⟨hxb, hya⟩
    · rw [hxb, hyb] at hne; exact absurd rfl hne
    · rw [hxb, hyc, hφ_c]; exact hbx c (Or.inl rfl)
    · rw [hxb, hye, hφ_e]; exact hbx e (Or.inr (Or.inl rfl))
    · rw [hxb, hyu0, hφ_u0]; exact hbx u0 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hxb, hyu1, hφ_u1]; exact hbx u1 (Or.inr (Or.inr (Or.inr rfl)))
    · rw [hxc, hya, abs_sub_comm, M.comm, hφ_c]; exact hax c (Or.inl rfl)
    · rw [hxc, hyb, abs_sub_comm, M.comm, hφ_c]; exact hbx c (Or.inl rfl)
    · rw [hxc, hyc] at hne; exact absurd rfl hne
    · exfalso; apply hnot; right; right; left; exact ⟨hxc, hye⟩
    · rw [hxc, hyu0, hφ_c, hφ_u0]; exact hxy_s c u0 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hxc, hyu1, hφ_c, hφ_u1]; exact hxy_s c u1 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
    · rw [hxe, hya, abs_sub_comm, M.comm, hφ_e]; exact hax e (Or.inr (Or.inl rfl))
    · rw [hxe, hyb, abs_sub_comm, M.comm, hφ_e]; exact hbx e (Or.inr (Or.inl rfl))
    · exfalso; apply hnot; right; right; right; left; exact ⟨hxe, hyc⟩
    · rw [hxe, hye] at hne; exact absurd rfl hne
    · rw [hxe, hyu0, hφ_e, hφ_u0]; exact hxy_s e u0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hxe, hyu1, hφ_e, hφ_u1]; exact hxy_s e u1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
    · rw [hxu0, hya, abs_sub_comm, M.comm, hφ_u0]; exact hax u0 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hxu0, hyb, abs_sub_comm, M.comm, hφ_u0]; exact hbx u0 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hxu0, hyc, hφ_u0, hφ_c]; exact hxy_s u0 c (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
    · rw [hxu0, hye, hφ_u0, hφ_e]; exact hxy_s u0 e (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
    · rw [hxu0, hyu0] at hne; exact absurd rfl hne
    · exfalso; apply hnot; right; right; right; right; left; exact ⟨hxu0, hyu1⟩
    · rw [hxu1, hya, abs_sub_comm, M.comm, hφ_u1]; exact hax u1 (Or.inr (Or.inr (Or.inr rfl)))
    · rw [hxu1, hyb, abs_sub_comm, M.comm, hφ_u1]; exact hbx u1 (Or.inr (Or.inr (Or.inr rfl)))
    · rw [hxu1, hyc, hφ_u1, hφ_c]; exact hxy_s u1 c (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
    · rw [hxu1, hye, hφ_u1, hφ_e]; exact hxy_s u1 e (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))
    · exfalso; apply hnot; right; right; right; right; right; exact ⟨hxu1, hyu0⟩
    · rw [hxu1, hyu1] at hne; exact absurd rfl hne

private lemma o3_1d_side (M : Fin6ZeroHyp) (a b c e u0 u1 : Fin 6)
    (heq_max : M.d a c + M.d b e = M.d a e + M.d b c)
    (hL_pos : 0 < M.d a c + M.d b e - M.d a b - M.d c e)
    (hside : M.d a c + M.d b e - M.d a b - M.d c e ≤
        (M.d u0 a + M.d u0 b - M.d a b) - (M.d u0 c + M.d u0 e - M.d c e) ∧
      M.d a c + M.d b e - M.d a b - M.d c e ≤
        (M.d u1 a + M.d u1 b - M.d a b) - (M.d u1 c + M.d u1 e - M.d c e))
    (huniv : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = e ∨ x = u0 ∨ x = u1)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hau0 : a ≠ u0) (hau1 : a ≠ u1)
    (hbc : b ≠ c) (hbe : b ≠ e) (hbu0 : b ≠ u0) (hbu1 : b ≠ u1)
    (hce : c ≠ e) (hcu0 : c ≠ u0) (hcu1 : c ≠ u1)
    (heu0 : e ≠ u0) (heu1 : e ≠ u1) (hu01 : u0 ≠ u1) :
    ∃ φ : Fin 6 → ℝ,
      M.d a b ≤ |φ a - φ b| ∧ M.d c e ≤ |φ c - φ e| ∧ M.d u0 u1 ≤ |φ u0 - φ u1| ∧
      (∀ x y : Fin 6, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = e) ∨ (x = e ∧ y = c) ∨
           (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u0)) →
        |φ x - φ y| ≤ M.d x y) := by
  have h4 := M.hyp c e u0 u1
  rw [le_max_iff] at h4
  rcases h4 with h4 | h4
  · obtain ⟨φ, h1, h2, h3, h5⟩ := o3_1d_side_aux M a b c e u1 u0 heq_max hL_pos ⟨hside.2, hside.1⟩
      (by linarith [M.comm u0 u1])
      (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      hab hac hae hau1 hau0 hbc hbe hbu1 hbu0 hce hcu1 hcu0 heu1 heu0 hu01.symm
    exact ⟨φ, h1, h2, by rwa [M.comm u0 u1, abs_sub_comm], fun x y hne hnot => h5 x y hne
      (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩
  · exact o3_1d_side_aux M a b c e u0 u1 heq_max hL_pos hside h4 huniv
      hab hac hae hau0 hau1 hbc hbe hbu0 hbu1 hce hcu0 hcu1 heu0 heu1 hu01

private lemma o3_1d_u1_diff (M : Fin6ZeroHyp) (a b c e u1 : Fin 6)
    (heq_max : M.d a c + M.d b e = M.d a e + M.d b c)
    (hu1_gt0 : -(M.d a c + M.d b e - M.d a b - M.d c e) <
      (M.d u1 a + M.d u1 b - M.d a b) - (M.d u1 c + M.d u1 e - M.d c e)) :
    M.d u1 b + M.d a e = M.d u1 a + M.d b e := by
  apply le_antisymm
  · have h1 := M.hyp u1 b a e; have h2 := M.hyp u1 b a c; have h3 := M.hyp u1 a c e
    rw [le_max_iff] at h1 h2 h3
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · linarith [h2, heq_max, M.comm a c, M.comm b c]
      · rcases h3 with h3 | h3
        · linarith [h1, h3, hu1_gt0, heq_max, M.comm a b, M.comm c e, M.comm a c, M.comm a e, M.comm b c, M.comm b e]
        · linarith [h2, h3, hu1_gt0, heq_max, M.comm a b, M.comm c e, M.comm a c, M.comm a e, M.comm b c, M.comm b e]
  · have h1 := M.hyp u1 a b e; have h2 := M.hyp u1 a b c; have h3 := M.hyp u1 b c e
    rw [le_max_iff] at h1 h2 h3
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · linarith [h2, heq_max, M.comm a c, M.comm b c]
      · rcases h3 with h3 | h3
        · linarith [h1, h3, hu1_gt0, heq_max, M.comm a b, M.comm c e, M.comm a c, M.comm a e, M.comm b c, M.comm b e]
        · linarith [h2, h3, hu1_gt0, heq_max, M.comm a b, M.comm c e, M.comm a c, M.comm a e, M.comm b c, M.comm b e]

private lemma o3_1d_u0_diff (M : Fin6ZeroHyp) (a b c e u0 : Fin 6)
    (heq_max : M.d a c + M.d b e = M.d a e + M.d b c)
    (hu0_ltL : (M.d u0 a + M.d u0 b - M.d a b) - (M.d u0 c + M.d u0 e - M.d c e) <
      M.d a c + M.d b e - M.d a b - M.d c e) :
    M.d u0 e + M.d a c = M.d u0 c + M.d a e := by
  have h := o3_1d_u1_diff M c e a b u0
    (by linarith [M.comm c a, M.comm e b, M.comm c b, M.comm e a])
    (by linarith [M.comm c a, M.comm e b, M.comm c e, M.comm a b])
  linarith [h, M.comm u0 e, M.comm u0 c, M.comm e a, M.comm a c, M.comm c a, M.comm b e, M.comm c b, M.comm e b, heq_max]

private lemma o3_1d_non3 (M : Fin6ZeroHyp) (a b c e u0 u1 : Fin 6)
    (heq_max : M.d a c + M.d b e = M.d a e + M.d b c)
    (hcoord_le : (M.d u0 a + M.d u0 b - M.d a b) - (M.d u0 c + M.d u0 e - M.d c e) ≤
      (M.d u1 a + M.d u1 b - M.d a b) - (M.d u1 c + M.d u1 e - M.d c e))
    (hnotL : ¬ ((M.d a c + M.d b e - M.d a b - M.d c e) ≤
        (M.d u0 a + M.d u0 b - M.d a b) - (M.d u0 c + M.d u0 e - M.d c e) ∧
      (M.d a c + M.d b e - M.d a b - M.d c e) ≤
        (M.d u1 a + M.d u1 b - M.d a b) - (M.d u1 c + M.d u1 e - M.d c e)))
    (hnot0 : ¬ ((M.d a c + M.d b e - M.d a b - M.d c e) ≤
        (M.d u0 c + M.d u0 e - M.d c e) - (M.d u0 a + M.d u0 b - M.d a b) ∧
      (M.d a c + M.d b e - M.d a b - M.d c e) ≤
        (M.d u1 c + M.d u1 e - M.d c e) - (M.d u1 a + M.d u1 b - M.d a b))) :
    M.d u0 u1 ≤ (M.d u1 a + M.d u1 b - M.d a b) / 2 + (M.d u0 c + M.d u0 e - M.d c e) / 2 -
      (M.d a c + M.d b e - M.d a b - M.d c e) / 2 := by
  have hu0_ltL : (M.d u0 a + M.d u0 b - M.d a b) - (M.d u0 c + M.d u0 e - M.d c e) <
      M.d a c + M.d b e - M.d a b - M.d c e := by
    by_contra h; exact hnotL ⟨by linarith, by linarith⟩
  have hu1_gt0 : -(M.d a c + M.d b e - M.d a b - M.d c e) <
      (M.d u1 a + M.d u1 b - M.d a b) - (M.d u1 c + M.d u1 e - M.d c e) := by
    by_contra h; exact hnot0 ⟨by linarith, by linarith⟩
  have h_u1_eq := o3_1d_u1_diff M a b c e u1 heq_max hu1_gt0
  have h_u0_eq := o3_1d_u0_diff M a b c e u0 heq_max hu0_ltL
  by_contra hmain
  have h_ac := M.hyp u1 u0 a c; have h_be := M.hyp u1 u0 b e
  rw [le_max_iff] at h_ac h_be
  have hc01 := M.comm u0 u1
  rcases h_ac with h1 | h1 <;> rcases h_be with h2 | h2
  · linarith only [h1, h2, hmain, hc01]
  · linarith only [h1, h2, hmain, hc01, h_u1_eq, h_u0_eq, heq_max]
  · linarith only [h1, h2, hmain, hc01, h_u1_eq, h_u0_eq, heq_max]
  · linarith only [h1, h2, hmain, hc01, hcoord_le]

private noncomputable def o3_L (M : Fin6ZeroHyp) (a b c e : Fin 6) : ℝ :=
  (M.d a c + M.d b e - M.d a b - M.d c e) / 2

private noncomputable def o3_dab (M : Fin6ZeroHyp) (a b u : Fin 6) : ℝ :=
  (M.d u a + M.d u b - M.d a b) / 2

private noncomputable def o3_dce (M : Fin6ZeroHyp) (c e u : Fin 6) : ℝ :=
  (M.d u c + M.d u e - M.d c e) / 2

private noncomputable def o3_coord (M : Fin6ZeroHyp) (a b c e u : Fin 6) : ℝ :=
  min (o3_L M a b c e) (max 0 ((o3_L M a b c e + o3_dab M a b u - o3_dce M c e u) / 2))

private noncomputable def o3_r (M : Fin6ZeroHyp) (a b c e u : Fin 6) : ℝ :=
  max 0 (max (o3_dce M c e u - o3_L M a b c e)
    (max (o3_dab M a b u - o3_L M a b c e) ((o3_dab M a b u + o3_dce M c e u - o3_L M a b c e) / 2)))

private lemma o3_1d_disjoint_wlog (M : Fin6ZeroHyp) (a b c e u0 u1 : Fin 6)
    (hdisj : M.d a b + M.d c e < max (M.d a c + M.d b e) (M.d a e + M.d b c))
    (hcoord_le : (M.d u0 a + M.d u0 b - M.d a b) - (M.d u0 c + M.d u0 e - M.d c e) ≤
      (M.d u1 a + M.d u1 b - M.d a b) - (M.d u1 c + M.d u1 e - M.d c e))
    (hu0_ab : M.d u0 a + M.d b c ≤ M.d u0 b + M.d a c) (hu1_ce : M.d u1 c + M.d a e ≤ M.d u1 e + M.d a c)
    (hnotL : ¬ ((M.d a c + M.d b e - M.d a b - M.d c e) ≤
        (M.d u0 a + M.d u0 b - M.d a b) - (M.d u0 c + M.d u0 e - M.d c e) ∧
      (M.d a c + M.d b e - M.d a b - M.d c e) ≤
        (M.d u1 a + M.d u1 b - M.d a b) - (M.d u1 c + M.d u1 e - M.d c e)))
    (hnot0 : ¬ ((M.d a c + M.d b e - M.d a b - M.d c e) ≤
        (M.d u0 c + M.d u0 e - M.d c e) - (M.d u0 a + M.d u0 b - M.d a b) ∧
      (M.d a c + M.d b e - M.d a b - M.d c e) ≤
        (M.d u1 c + M.d u1 e - M.d c e) - (M.d u1 a + M.d u1 b - M.d a b)))
    (huniv : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = e ∨ x = u0 ∨ x = u1)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hau0 : a ≠ u0) (hau1 : a ≠ u1)
    (hbc : b ≠ c) (hbe : b ≠ e) (hbu0 : b ≠ u0) (hbu1 : b ≠ u1)
    (hce : c ≠ e) (hcu0 : c ≠ u0) (hcu1 : c ≠ u1)
    (heu0 : e ≠ u0) (heu1 : e ≠ u1) (hu01 : u0 ≠ u1) :
    ∃ φ : Fin 6 → ℝ,
      M.d a b ≤ |φ a - φ b| ∧ M.d c e ≤ |φ c - φ e| ∧ M.d u0 u1 ≤ |φ u0 - φ u1| ∧
      (∀ x y : Fin 6, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = e) ∨ (x = e ∧ y = c) ∨
           (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u0)) →
        |φ x - φ y| ≤ M.d x y) := by
  have heq_max : M.d a c + M.d b e = M.d a e + M.d b c := by
    have h1 := M.hyp a c b e
    have h2 := M.hyp a e b c
    rw [le_max_iff] at h1 h2
    rw [lt_max_iff] at hdisj
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rcases hdisj with h | h <;> linarith [M.comm e c, M.comm c b, M.comm e b]
    · rcases hdisj with h | h <;> linarith [M.comm e c, M.comm c b, M.comm e b]
    · rcases hdisj with h | h <;> linarith [M.comm e c, M.comm c b, M.comm e b]
    · linarith [M.comm c b, M.comm e b]
  let L : ℝ := (M.d a c + M.d b e - M.d a b - M.d c e) / 2
  have hL_pos : 0 < L := by
    dsimp [L]; rw [lt_max_iff] at hdisj
    rcases hdisj with h | h <;> linarith
  let dab_u : Fin 6 → ℝ := fun u => (M.d u a + M.d u b - M.d a b) / 2
  let dce_u : Fin 6 → ℝ := fun u => (M.d u c + M.d u e - M.d c e) / 2
  have hsum_ge_L : ∀ u, L ≤ dab_u u + dce_u u := fun u => by
    dsimp [L, dab_u, dce_u]
    linarith [M.tri a u c, M.tri b u e, M.comm a u, M.comm b u]
  let coord : Fin 6 → ℝ := fun u => min L (max 0 ((L + dab_u u - dce_u u) / 2))
  let r : Fin 6 → ℝ := fun u => max 0 (max (dce_u u - L) (max (dab_u u - L) ((dab_u u + dce_u u - L) / 2)))
  have hr_nn : ∀ u, 0 ≤ r u := fun u => le_max_left _ _
  have hr_a : r a = dce_u a - L := by
    have h1 : dab_u a = 0 := by dsimp [dab_u]; rw [M.self a, zero_add, sub_self, zero_div]
    have h2 : L ≤ dce_u a := by
      dsimp [L, dce_u]
      linarith [M.tri b a e, M.comm b a]
    dsimp [r]; rw [h1]
    exact le_antisymm (max_le (by linarith [h2]) (max_le le_rfl (max_le (by linarith [h2, hL_pos]) (by linarith [h2]))))
      (le_max_of_le_right (le_max_left _ _))
  have hr_b : r b = dce_u b - L := by
    have h1 : dab_u b = 0 := by dsimp [dab_u]; rw [M.self b, add_zero, M.comm b a, sub_self, zero_div]
    have h2 : L ≤ dce_u b := by
      dsimp [L, dce_u]
      linarith [M.tri a b c, M.comm a b]
    dsimp [r]; rw [h1]
    exact le_antisymm (max_le (by linarith [h2]) (max_le le_rfl (max_le (by linarith [h2, hL_pos]) (by linarith [h2]))))
      (le_max_of_le_right (le_max_left _ _))
  have hr_c : r c = dab_u c - L := by
    have h1 : dce_u c = 0 := by dsimp [dce_u]; rw [M.self c, zero_add, sub_self, zero_div]
    have h2 : L ≤ dab_u c := by
      dsimp [L, dab_u]
      linarith [M.tri e c b, M.comm e c, M.comm e b, M.comm c a, M.comm c b]
    dsimp [r]; rw [h1]
    exact le_antisymm (max_le (by linarith [h2]) (max_le (by linarith [h2, hL_pos]) (max_le le_rfl (by linarith [h2]))))
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hr_e : r e = dab_u e - L := by
    have h1 : dce_u e = 0 := by dsimp [dce_u]; rw [M.self e, add_zero, M.comm e c, sub_self, zero_div]
    have h2 : L ≤ dab_u e := by
      dsimp [L, dab_u]
      linarith [M.tri c e a, M.comm c e, M.comm c a, M.comm e a, M.comm e b]
    dsimp [r]; rw [h1]
    exact le_antisymm (max_le (by linarith [h2]) (max_le (by linarith [h2, hL_pos]) (max_le le_rfl (by linarith [h2]))))
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hab_sum : r a + r b = M.d a b := by
    rw [hr_a, hr_b]; dsimp [dce_u, L]; linarith
  have hce_sum : r c + r e = M.d c e := by
    rw [hr_c, hr_e]; dsimp [dab_u, L]; linarith [M.comm c a, M.comm c b, M.comm e a, M.comm e b]
  let φ : Fin 6 → ℝ := fun x =>
    if x = a then -r a
    else if x = b then r b
    else if x = c then L + r c
    else if x = e then L - r e
    else if x = u0 then coord u0 - r u0
    else coord u1 + r u1
  have hφ_a : φ a = -r a := by simp [φ]
  have hφ_b : φ b = r b := by simp [φ, hab.symm]
  have hφ_c : φ c = L + r c := by simp [φ, hac.symm, hbc.symm]
  have hφ_e : φ e = L - r e := by simp [φ, hae.symm, hbe.symm, hce.symm]
  have hφ_u0 : φ u0 = coord u0 - r u0 := by simp [φ, hau0.symm, hbu0.symm, hcu0.symm, heu0.symm]
  have hφ_u1 : φ u1 = coord u1 + r u1 := by simp [φ, hau1.symm, hbu1.symm, hcu1.symm, heu1.symm, hu01.symm]
  -- Key 0-hyperbolic identity for any `u`: `dab_u u + dce_u u - L ≥ ...`
  -- Wait: for any `u`, `M.d u0 u1 ≤ (coord u1 - coord u0) + r u0 + r u1`!
  -- Let's check: `r x ≥ (dab_u x + dce_u x - L)/2` and `coord x` is clamped to `[0, L]`.
  -- Actually, in `0`-hyperbolic space:
  -- `dab_u u ≤ M.d u a` and `dce_u u ≤ M.d u c`!
  -- Let's check the 4 non-trivial edge bounds for `u0` (and symmetrically `u1`)!
  have h_non1 : M.d a b ≤ |φ a - φ b| := by
    rw [hφ_a, hφ_b, show -r a - r b = -(r a + r b) by ring, abs_neg,
      abs_of_nonneg (by linarith [hr_nn a, hr_nn b]), hab_sum]
  have h_non2 : M.d c e ≤ |φ c - φ e| := by
    rw [hφ_c, hφ_e, show L + r c - (L - r e) = r c + r e by ring,
      abs_of_nonneg (by linarith [hr_nn c, hr_nn e]), hce_sum]
  have hcoord_ge0 : ∀ u, 0 ≤ coord u := fun u => le_min (le_of_lt hL_pos) (le_max_left _ _)
  have hcoord_leL : ∀ u, coord u ≤ L := fun u => min_le_left _ _
  have hr_ge_dce : ∀ u, dce_u u - L ≤ r u := fun u => le_max_of_le_right (le_max_left _ _)
  have hr_ge_dab : ∀ u, dab_u u - L ≤ r u := fun u => le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hr_ge_avg : ∀ u, (dab_u u + dce_u u - L) / 2 ≤ r u := fun u =>
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hdab_le_self : ∀ u x, x = a ∨ x = b → dab_u u ≤ M.d u x := by
    intro u x hx
    dsimp [dab_u]
    rcases hx with hxa | hxb
    · rw [hxa]; linarith [M.tri u a b, M.comm a b]
    · rw [hxb]; linarith [M.tri u b a, M.comm b a]
  have hdce_le_self : ∀ u x, x = c ∨ x = e → dce_u u ≤ M.d u x := by
    intro u x hx
    dsimp [dce_u]
    rcases hx with hxc | hxe
    · rw [hxc]; linarith [M.tri u c e, M.comm c e]
    · rw [hxe]; linarith [M.tri u e c, M.comm e c]
  have hr_minus_coord : ∀ u, dce_u u - L ≤ r u - coord u := by
    intro u
    by_cases h0 : (L + dab_u u - dce_u u) / 2 ≤ 0
    · have hc : coord u = 0 := by dsimp [coord]; rw [max_eq_left h0, min_eq_right (le_of_lt hL_pos)]
      rw [hc, sub_zero]; exact hr_ge_dce u
    · by_cases hL : L ≤ (L + dab_u u - dce_u u) / 2
      · have hc : coord u = L := by dsimp [coord]; rw [max_eq_right (by linarith [hL_pos]), min_eq_left hL]
        rw [hc]; linarith [hr_ge_dab u]
      · have hc : coord u = (L + dab_u u - dce_u u) / 2 := by
          dsimp [coord]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [hc]; linarith [hr_ge_avg u]
  have hcoord_plus_r : ∀ u, dab_u u ≤ coord u + r u := by
    intro u
    by_cases h0 : (L + dab_u u - dce_u u) / 2 ≤ 0
    · have hc : coord u = 0 := by dsimp [coord]; rw [max_eq_left h0, min_eq_right (le_of_lt hL_pos)]
      rw [hc, zero_add]; linarith [hr_ge_dce u]
    · by_cases hL : L ≤ (L + dab_u u - dce_u u) / 2
      · have hc : coord u = L := by dsimp [coord]; rw [max_eq_right (by linarith [hL_pos]), min_eq_left hL]
        rw [hc]; linarith [hr_ge_dab u]
      · have hc : coord u = (L + dab_u u - dce_u u) / 2 := by
          dsimp [coord]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [hc]; linarith [hr_ge_avg u]
  have hr_le_max : ∀ u, r u ≤ max (max (dce_u u - L) (dab_u u - L)) ((dab_u u + dce_u u - L) / 2) := by
    intro u
    have hnn : 0 ≤ (dab_u u + dce_u u - L) / 2 := by linarith [hsum_ge_L u]
    dsimp [r]
    exact max_le (le_trans hnn (le_max_right _ _))
      (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
  have h_u_a : ∀ u, |coord u - r u + r a| ≤ M.d u a := by
    intro u
    rw [abs_le]; constructor
    · have hr_ub : r u - coord u ≤ max (dce_u u - L) (dab_u u - 2 * L) := by
        rcases le_total ((dab_u u + dce_u u - L) / 2) (max (dce_u u - L) (dab_u u - L)) with h1 | h1
        · have h2 : r u ≤ max (dce_u u - L) (dab_u u - L) := by
            have := hr_le_max u; rwa [max_eq_left h1] at this
          rcases le_total (dce_u u - L) (dab_u u - L) with h3 | h3
          · rw [max_eq_right h3] at h2
            have hc : coord u ≥ (L + dab_u u - dce_u u) / 2 ∨ coord u = L := by
              by_cases hL : L ≤ (L + dab_u u - dce_u u) / 2
              · right; dsimp [coord]; rw [max_eq_right (by linarith [hL_pos]), min_eq_left hL]
              · left; dsimp [coord]; rw [min_eq_right (max_le (le_of_lt hL_pos) (le_of_lt (lt_of_not_ge hL)))]
                exact le_max_right _ _
            rcases hc with hc | hc
            · by_cases hL : L ≤ (L + dab_u u - dce_u u) / 2
              · exact le_max_of_le_right (by linarith [hL])
              · exact le_max_of_le_left (by linarith [lt_of_not_ge hL])
            · rw [hc]; exact le_max_of_le_right (by linarith)
          · rw [max_eq_left h3] at h2
            exact le_max_of_le_left (by linarith [hcoord_ge0 u])
        · have h2 : r u ≤ (dab_u u + dce_u u - L) / 2 := by
            have := hr_le_max u; rwa [max_eq_right h1] at this
          have hc1 : (L + dab_u u - dce_u u) / 2 ≤ coord u ∨ L ≤ (L + dab_u u - dce_u u) / 2 := by
            by_cases hL : L ≤ (L + dab_u u - dce_u u) / 2
            · right; exact hL
            · left; dsimp [coord]; rw [min_eq_right (max_le (le_of_lt hL_pos) (le_of_lt (lt_of_not_ge hL)))]
              exact le_max_right _ _
          rcases hc1 with hc1 | hL
          · exact le_max_of_le_left (by linarith)
          · have hc : coord u = L := by dsimp [coord]; rw [max_eq_right (by linarith [hL_pos]), min_eq_left hL]
            rw [hc]; exact le_max_of_le_right (by linarith)
      have h_dce : dce_u u - dce_u a ≤ M.d u a := by
        dsimp [dce_u]; linarith [M.tri u a c, M.tri u a e, M.comm a c, M.comm a e]
      have h_dab : dab_u u - 2 * L - (dce_u a - L) ≤ M.d u a := by
        have hda := hdab_le_self u a (Or.inl rfl)
        have ha_nn : 0 ≤ r a := hr_nn a
        rw [hr_a] at ha_nn
        linarith
      rcases le_max_iff.mp hr_ub with h | h <;> rw [hr_a] <;> linarith
    · have h_dce : dce_u a - dce_u u ≤ M.d u a := by
        dsimp [dce_u]; linarith [M.tri a u c, M.tri a u e, M.comm u a]
      have h_rc : coord u - r u ≤ L - dce_u u := by
        have := hr_minus_coord u; linarith
      rw [hr_a]; linarith
  have h_u_c : ∀ u, |coord u + r u - (L + r c)| ≤ M.d u c := by
    intro u
    rw [abs_le]; constructor
    · have h_dab : dab_u c - dab_u u ≤ M.d u c := by
        dsimp [dab_u]; linarith [M.tri c u a, M.tri c u b, M.comm u c]
      have := hcoord_plus_r u
      rw [hr_c]; linarith
    · have h_dab : dab_u u - dab_u c ≤ M.d u c := by
        dsimp [dab_u]; linarith [M.tri u c a, M.tri u c b, M.comm c a, M.comm c b]
      have h_ub : coord u + r u - L ≤ max (dab_u u - L) (dce_u u - 2 * L) := by
        rcases le_total ((dab_u u + dce_u u - L) / 2) (max (dce_u u - L) (dab_u u - L)) with h1 | h1
        · have h2 : r u ≤ max (dce_u u - L) (dab_u u - L) := by
            have := hr_le_max u; rwa [max_eq_left h1] at this
          rcases le_total (dce_u u - L) (dab_u u - L) with h3 | h3
          · rw [max_eq_right h3] at h2
            exact le_max_of_le_left (by linarith [hcoord_leL u])
          · rw [max_eq_left h3] at h2
            by_cases h0 : (L + dab_u u - dce_u u) / 2 ≤ 0
            · have hc : coord u = 0 := by dsimp [coord]; rw [max_eq_left h0, min_eq_right (le_of_lt hL_pos)]
              rw [hc]; exact le_max_of_le_right (by linarith)
            · have hc : coord u ≤ (L + dab_u u - dce_u u) / 2 := by
                dsimp [coord]; exact le_trans (min_le_right _ _) (max_le (by linarith) le_rfl)
              by_cases h0' : (L + dab_u u - dce_u u) / 2 ≤ 0
              · exact le_max_of_le_right (by linarith [hcoord_ge0 u])
              · exact le_max_of_le_left (by linarith [lt_of_not_ge h0'])
        · have h2 : r u ≤ (dab_u u + dce_u u - L) / 2 := by
            have := hr_le_max u; rwa [max_eq_right h1] at this
          by_cases h0 : (L + dab_u u - dce_u u) / 2 ≤ 0
          · have hc : coord u = 0 := by dsimp [coord]; rw [max_eq_left h0, min_eq_right (le_of_lt hL_pos)]
            rw [hc]; exact le_max_of_le_right (by linarith)
          · have hc : coord u ≤ (L + dab_u u - dce_u u) / 2 := by
              dsimp [coord]; exact le_trans (min_le_right _ _) (max_le (by linarith) le_rfl)
            exact le_max_of_le_left (by linarith)
      have hdc := hdce_le_self u c (Or.inl rfl)
      have hc_nn : 0 ≤ r c := hr_nn c
      rw [hr_c] at hc_nn
      rcases le_max_iff.mp h_ub with h | h <;> rw [hr_c] <;> linarith
  have h_non3' : M.d u0 u1 ≤ |φ u0 - φ u1| := by
    rw [hφ_u0, hφ_u1]
    have hc0 : coord u0 ≤ coord u1 := by
      dsimp [coord]; apply min_le_min le_rfl; apply max_le (le_max_left _ _)
      refine le_trans (by dsimp [dab_u, dce_u]; linarith) (le_max_right 0 _)
    have hmain : M.d u0 u1 ≤ dab_u u1 + dce_u u0 - L :=
      o3_1d_non3 M a b c e u0 u1 heq_max hcoord_le hnotL hnot0
    have hle : M.d u0 u1 ≤ coord u1 + r u1 - (coord u0 - r u0) := by
      linarith [hr_minus_coord u0, hcoord_plus_r u1, hmain]
    rw [abs_of_nonpos (by linarith [hr_nn u0, hr_nn u1, hc0])]
    linarith
  have hu0_ltL : dab_u u0 - dce_u u0 < L := by
    by_contra h
    exact hnotL ⟨by dsimp [dab_u, dce_u, L] at h ⊢; linarith,
      by dsimp [dab_u, dce_u, L] at h ⊢; linarith⟩
  have hu1_gt0 : -L < dab_u u1 - dce_u u1 := by
    by_contra h
    exact hnot0 ⟨by dsimp [dab_u, dce_u, L] at h ⊢; linarith,
      by dsimp [dab_u, dce_u, L] at h ⊢; linarith⟩
  have hr_u0_ub : r u0 - coord u0 ≤ dce_u u0 - L := by
    have h1 : (L + dab_u u0 - dce_u u0) / 2 < L := by linarith [hu0_ltL]
    have hc : coord u0 = max 0 ((L + dab_u u0 - dce_u u0) / 2) := by
      dsimp [coord]; rw [min_eq_right (max_le (le_of_lt hL_pos) (le_of_lt h1))]
    rcases le_total ((dab_u u0 + dce_u u0 - L) / 2) (max (dce_u u0 - L) (dab_u u0 - L)) with h2 | h2
    · have h3 : r u0 ≤ max (dce_u u0 - L) (dab_u u0 - L) := by
        have := hr_le_max u0; rwa [max_eq_left h2] at this
      rcases le_total (dce_u u0 - L) (dab_u u0 - L) with h4 | h4
      · rw [max_eq_right h4] at h3
        have hc2 : (L + dab_u u0 - dce_u u0) / 2 ≤ coord u0 := hc ▸ le_max_right _ _
        linarith
      · rw [max_eq_left h4] at h3; linarith [hcoord_ge0 u0]
    · have h3 : r u0 ≤ (dab_u u0 + dce_u u0 - L) / 2 := by
        have := hr_le_max u0; rwa [max_eq_right h2] at this
      have hc2 : (L + dab_u u0 - dce_u u0) / 2 ≤ coord u0 := hc ▸ le_max_right _ _
      linarith
  have hr_u1_ub : coord u1 + r u1 - L ≤ dab_u u1 - L := by
    have h1 : 0 < (L + dab_u u1 - dce_u u1) / 2 := by linarith [hu1_gt0]
    have hc : coord u1 = min L ((L + dab_u u1 - dce_u u1) / 2) := by
      dsimp [coord]; rw [max_eq_right (le_of_lt h1)]
    rcases le_total ((dab_u u1 + dce_u u1 - L) / 2) (max (dce_u u1 - L) (dab_u u1 - L)) with h2 | h2
    · have h3 : r u1 ≤ max (dce_u u1 - L) (dab_u u1 - L) := by
        have := hr_le_max u1; rwa [max_eq_left h2] at this
      rcases le_total (dce_u u1 - L) (dab_u u1 - L) with h4 | h4
      · rw [max_eq_right h4] at h3; linarith [hcoord_leL u1]
      · rw [max_eq_left h4] at h3
        have hc2 : coord u1 ≤ (L + dab_u u1 - dce_u u1) / 2 := hc ▸ min_le_right _ _
        linarith
    · have h3 : r u1 ≤ (dab_u u1 + dce_u u1 - L) / 2 := by
        have := hr_le_max u1; rwa [max_eq_right h2] at this
      have hc2 : coord u1 ≤ (L + dab_u u1 - dce_u u1) / 2 := hc ▸ min_le_right _ _
      linarith
  have h_ac : |φ a - φ c| ≤ M.d a c := by
    have hac_sum : r a + L + r c = M.d a c := by
      rw [hr_a, hr_c]; dsimp [dab_u, dce_u, L]; linarith [M.comm c a, M.comm c b, M.comm a c]
    rw [hφ_a, hφ_c, abs_le]; constructor <;> linarith [hr_nn a, hr_nn c, hL_pos, hac_sum]
  have h_ae : |φ a - φ e| ≤ M.d a e := by
    have hae_sum : r a + L + r e = M.d a e := by
      rw [hr_a, hr_e]; dsimp [dab_u, dce_u, L]; linarith [M.comm e a, M.comm e b, heq_max]
    rw [hφ_a, hφ_e, abs_le]; constructor <;> linarith [hr_nn a, hr_nn e, hL_pos, hae_sum]
  have h_bc : |φ b - φ c| ≤ M.d b c := by
    have hbc_sum : r b + L + r c = M.d b c := by
      rw [hr_b, hr_c]; dsimp [dab_u, dce_u, L]; linarith [M.comm c a, M.comm c b, heq_max]
    rw [hφ_b, hφ_c, abs_le]; constructor <;> linarith [hr_nn b, hr_nn c, hL_pos, hbc_sum]
  have h_be : |φ b - φ e| ≤ M.d b e := by
    have hbe_sum : r b + L + r e = M.d b e := by
      rw [hr_b, hr_e]; dsimp [dab_u, dce_u, L]; linarith [M.comm e a, M.comm e b]
    rw [hφ_b, hφ_e, abs_le]; constructor <;> linarith [hr_nn b, hr_nn e, hL_pos, hbe_sum]
  have h_u0_a : |φ u0 - φ a| ≤ M.d u0 a := by rw [hφ_u0, hφ_a, sub_neg_eq_add]; exact h_u_a u0
  have h_u0_b : |φ u0 - φ b| ≤ M.d u0 b := by
    rw [hφ_u0, hφ_b, abs_le]; constructor
    · have hu0_diff' : M.d u0 e + M.d a c = M.d u0 c + M.d a e :=
        o3_1d_u0_diff M a b c e u0 heq_max (by dsimp [dab_u, dce_u, L] at hu0_ltL; linarith only [hu0_ltL])
      have h1 : r b + dce_u u0 - L ≤ M.d u0 b := by
        rw [hr_b]; dsimp [dce_u, L]
        have hcab := M.hyp u0 c a b
        rw [le_max_iff] at hcab
        rcases hcab with hcab | hcab
        · linarith only [hcab, hu0_ab, hu0_diff', heq_max, M.comm c a, M.comm c b, M.comm b c]
        · linarith only [hcab, hu0_diff', heq_max, M.comm c a, M.comm c b, M.comm b c]
      dsimp [dab_u, dce_u, L] at h1 hr_u0_ub; linarith only [h1, hr_u0_ub]
    · have h2 := abs_le.mp (h_u_a u0)
      linarith only [h2.2, hab_sum, M.tri u0 b a, M.comm b a]
  have hu0_diff : M.d u0 e + M.d a c = M.d u0 c + M.d a e :=
    o3_1d_u0_diff M a b c e u0 heq_max (by dsimp [dab_u, dce_u, L] at hu0_ltL; linarith only [hu0_ltL])
  have hu1_diff : M.d u1 b + M.d a e = M.d u1 a + M.d b e :=
    o3_1d_u1_diff M a b c e u1 heq_max (by dsimp [dab_u, dce_u, L] at hu1_gt0; linarith only [hu1_gt0])
  have h_u0_c : |φ u0 - φ c| ≤ M.d u0 c := by
    rw [hφ_u0, hφ_c, abs_le]; constructor
    · have h1 : dab_u c + dce_u u0 - L ≤ M.d u0 c := by
        dsimp [dab_u, dce_u, L]; linarith only [hu0_diff, heq_max, M.comm c a, M.comm c b, M.comm b c]
      rw [hr_c]; dsimp [dab_u, dce_u, L] at h1 hr_u0_ub ⊢; linarith only [h1, hr_u0_ub]
    · linarith only [hcoord_leL u0, hr_nn u0, hr_nn c, fin6_nonneg M u0 c]
  have h_u0_e : |φ u0 - φ e| ≤ M.d u0 e := by
    rw [hφ_u0, hφ_e, abs_le]; constructor
    · have h1 := (abs_le.mp h_u0_c).1
      rw [hφ_u0, hφ_c] at h1
      linarith only [h1, hce_sum, M.tri u0 e c, M.comm e u0, M.comm c e, M.comm u0 c, M.comm e c]
    · have h1 : coord u0 - r u0 ≤ L - dce_u u0 := by linarith only [hr_minus_coord u0]
      have h3 : r e - dce_u u0 ≤ M.d u0 e := by
        rw [hr_e]; dsimp [dab_u, dce_u, L]
        linarith only [hu0_diff, heq_max, M.tri c u0 e, M.comm c u0, M.comm u0 e, M.comm e a, M.comm e b, M.comm e c]
      linarith only [h1, h3]
  have h_u1_c : |φ u1 - φ c| ≤ M.d u1 c := by rw [hφ_u1, hφ_c]; exact h_u_c u1
  have h_u1_e : |φ u1 - φ e| ≤ M.d u1 e := by
    rw [hφ_u1, hφ_e, abs_le]; constructor
    · have h1 := (abs_le.mp h_u1_c).1
      rw [hφ_u1, hφ_c] at h1
      linarith only [h1, hce_sum, M.tri u1 e c, M.comm e u1, M.comm c e, M.comm u1 c, M.comm e c]
    · have h3 : dab_u u1 + (dab_u e - L) - L ≤ M.d u1 e := by
        dsimp [dab_u, L]
        have hace := M.hyp u1 a c e
        rw [le_max_iff] at hace
        rcases hace with hace | hace
        · linarith only [hace, hu1_diff, hu1_ce, heq_max, M.comm e a, M.comm e b, M.comm c e]
        · linarith only [hace, hu1_diff, heq_max, M.comm e a, M.comm e b, M.comm c e]
      rw [hr_e]; dsimp [dab_u, dce_u, L] at h3 hr_u1_ub ⊢; linarith only [h3, hr_u1_ub]
  have h_u1_a : |φ u1 - φ a| ≤ M.d u1 a := by
    rw [hφ_u1, hφ_a, abs_le]; constructor
    · linarith only [hcoord_ge0 u1, hr_nn u1, hr_nn a, fin6_nonneg M u1 a]
    · have h1 : dab_u u1 + (dce_u a - L) ≤ M.d u1 a := by
        dsimp [dab_u, dce_u, L]; linarith only [hu1_diff]
      rw [hr_a]; dsimp [dab_u, dce_u, L] at h1 hr_u1_ub ⊢; linarith only [h1, hr_u1_ub]
  have h_u1_b : |φ u1 - φ b| ≤ M.d u1 b := by
    rw [hφ_u1, hφ_b, abs_le]; constructor
    · have h1 : coord u1 + r u1 ≥ dab_u u1 := hcoord_plus_r u1
      have h2 : r b - dab_u u1 ≤ M.d u1 b := by
        rw [hr_b]; dsimp [dce_u, dab_u, L] at hu1_gt0 ⊢
        linarith only [hu1_gt0, M.tri b u1 c, M.tri b u1 e, M.comm b c, M.comm b e, M.comm u1 b]
      linarith only [h1, h2]
    · have h1 : dab_u u1 - (dce_u b - L) ≤ M.d u1 b := by
        dsimp [dab_u, dce_u, L]; linarith only [hu1_diff, heq_max, M.tri a b e, M.comm b e, M.comm b c]
      rw [hr_b]; dsimp [dab_u, dce_u, L] at h1 hr_u1_ub ⊢; linarith only [h1, hr_u1_ub]
  refine ⟨φ, h_non1, h_non2, h_non3', ?_⟩
  intro x y hne hnot
  rcases huniv x with hxa | hxb | hxc | hxe | hxu0 | hxu1 <;>
    rcases huniv y with hya | hyb | hyc | hye | hyu0 | hyu1
  · rw [hxa, hya] at hne; exact absurd rfl hne
  · exfalso; apply hnot; left; exact ⟨hxa, hyb⟩
  · rw [hxa, hyc]; exact h_ac
  · rw [hxa, hye]; exact h_ae
  · rw [hxa, hyu0, abs_sub_comm, M.comm]; exact h_u0_a
  · rw [hxa, hyu1, abs_sub_comm, M.comm]; exact h_u1_a
  · exfalso; apply hnot; right; left; exact ⟨hxb, hya⟩
  · rw [hxb, hyb] at hne; exact absurd rfl hne
  · rw [hxb, hyc]; exact h_bc
  · rw [hxb, hye]; exact h_be
  · rw [hxb, hyu0, abs_sub_comm, M.comm]; exact h_u0_b
  · rw [hxb, hyu1, abs_sub_comm, M.comm]; exact h_u1_b
  · rw [hxc, hya, abs_sub_comm, M.comm]; exact h_ac
  · rw [hxc, hyb, abs_sub_comm, M.comm]; exact h_bc
  · rw [hxc, hyc] at hne; exact absurd rfl hne
  · exfalso; apply hnot; right; right; left; exact ⟨hxc, hye⟩
  · rw [hxc, hyu0, abs_sub_comm, M.comm]; exact h_u0_c
  · rw [hxc, hyu1, abs_sub_comm, M.comm]; exact h_u1_c
  · rw [hxe, hya, abs_sub_comm, M.comm]; exact h_ae
  · rw [hxe, hyb, abs_sub_comm, M.comm]; exact h_be
  · exfalso; apply hnot; right; right; right; left; exact ⟨hxe, hyc⟩
  · rw [hxe, hye] at hne; exact absurd rfl hne
  · rw [hxe, hyu0, abs_sub_comm, M.comm]; exact h_u0_e
  · rw [hxe, hyu1, abs_sub_comm, M.comm]; exact h_u1_e
  · rw [hxu0, hya]; exact h_u0_a
  · rw [hxu0, hyb]; exact h_u0_b
  · rw [hxu0, hyc]; exact h_u0_c
  · rw [hxu0, hye]; exact h_u0_e
  · rw [hxu0, hyu0] at hne; exact absurd rfl hne
  · exfalso; apply hnot; right; right; right; right; left; exact ⟨hxu0, hyu1⟩
  · rw [hxu1, hya]; exact h_u1_a
  · rw [hxu1, hyb]; exact h_u1_b
  · rw [hxu1, hyc]; exact h_u1_c
  · rw [hxu1, hye]; exact h_u1_e
  · exfalso; apply hnot; right; right; right; right; right; exact ⟨hxu1, hyu0⟩
  · rw [hxu1, hyu1] at hne; exact absurd rfl hne

/-- Disjoint-pair 1D realization for `O_3`: if two non-edge pairs `(a, b)` and `(c, e)`
are disjoint in `M : Fin6ZeroHyp`, then `O_3` embeds in `ℝ` (`1D`). -/
private lemma o3_1d_disjoint (M : Fin6ZeroHyp) (a b c e u0 u1 : Fin 6)
    (huniv : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = e ∨ x = u0 ∨ x = u1)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hau0 : a ≠ u0) (hau1 : a ≠ u1)
    (hbc : b ≠ c) (hbe : b ≠ e) (hbu0 : b ≠ u0) (hbu1 : b ≠ u1)
    (hce : c ≠ e) (hcu0 : c ≠ u0) (hcu1 : c ≠ u1)
    (heu0 : e ≠ u0) (heu1 : e ≠ u1) (hu01 : u0 ≠ u1)
    (hdisj : M.d a b + M.d c e < max (M.d a c + M.d b e) (M.d a e + M.d b c)) :
    ∃ φ : Fin 6 → ℝ,
      M.d a b ≤ |φ a - φ b| ∧ M.d c e ≤ |φ c - φ e| ∧ M.d u0 u1 ≤ |φ u0 - φ u1| ∧
      (∀ x y : Fin 6, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = e) ∨ (x = e ∧ y = c) ∨
           (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u0)) →
        |φ x - φ y| ≤ M.d x y) := by
  have heq_max : M.d a c + M.d b e = M.d a e + M.d b c := by
    have h1 := M.hyp a c b e; have h2 := M.hyp a e b c
    rw [le_max_iff] at h1 h2; rw [lt_max_iff] at hdisj
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rcases hdisj with h | h <;> linarith [M.comm e c, M.comm c b, M.comm e b]
    · rcases hdisj with h | h <;> linarith [M.comm e c, M.comm c b, M.comm e b]
    · rcases hdisj with h | h <;> linarith [M.comm e c, M.comm c b, M.comm e b]
    · linarith [M.comm c b, M.comm e b]
  have hL_pos : 0 < M.d a c + M.d b e - M.d a b - M.d c e := by
    rw [lt_max_iff] at hdisj; rcases hdisj with h | h <;> linarith
  let c_fun : Fin 6 → ℝ := fun u => (M.d u a + M.d u b - M.d a b) - (M.d u c + M.d u e - M.d c e)
  by_cases hsideL : (M.d a c + M.d b e - M.d a b - M.d c e) ≤ c_fun u0 ∧
      (M.d a c + M.d b e - M.d a b - M.d c e) ≤ c_fun u1
  · exact o3_1d_side M a b c e u0 u1 heq_max hL_pos hsideL huniv
      hab hac hae hau0 hau1 hbc hbe hbu0 hbu1 hce hcu0 hcu1 heu0 heu1 hu01
  by_cases hside0 : (M.d a c + M.d b e - M.d a b - M.d c e) ≤ -c_fun u0 ∧
      (M.d a c + M.d b e - M.d a b - M.d c e) ≤ -c_fun u1
  · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_side M c e a b u0 u1
      (by linarith [M.comm c a, M.comm e b, M.comm c b, M.comm e a])
      (by linarith [M.comm c a, M.comm e b, M.comm c e, M.comm a b])
      ⟨by dsimp [c_fun] at hside0; linarith [M.comm c a, M.comm e b],
       by dsimp [c_fun] at hside0; linarith [M.comm c a, M.comm e b]⟩
      (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      hce hac.symm hbc.symm hcu0 hcu1 hae.symm hbe.symm heu0 heu1 hab hau0 hau1 hbu0 hbu1 hu01
    exact ⟨φ, h2, h1, h3, fun x y hne hnot => h4 x y hne
      (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩
  by_cases hcu : c_fun u0 ≤ c_fun u1
  · by_cases hab_u : M.d u0 a + M.d b c ≤ M.d u0 b + M.d a c
    · by_cases hce_u : M.d u1 c + M.d a e ≤ M.d u1 e + M.d a c
      · exact o3_1d_disjoint_wlog M a b c e u0 u1 hdisj hcu hab_u hce_u
          (by dsimp [c_fun] at hsideL; exact hsideL) (by dsimp [c_fun] at hside0; simpa only [neg_sub] using hside0)
          huniv hab hac hae hau0 hau1 hbc hbe hbu0 hbu1 hce hcu0 hcu1 heu0 heu1 hu01
      · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint_wlog M a b e c u0 u1
          (by simpa only [M.comm e c, max_comm] using hdisj)
          (by dsimp only [c_fun] at hcu; linarith [M.comm c e])
          (by linarith [hab_u, heq_max]) (le_of_not_ge hce_u)
          (by intro ⟨hA, hB⟩; apply hsideL; refine ⟨by dsimp [c_fun] at hA ⊢; linarith [M.comm e c, heq_max], by dsimp [c_fun] at hB ⊢; linarith [M.comm e c, heq_max]⟩)
          (by intro ⟨hA, hB⟩; apply hside0; refine ⟨by dsimp [c_fun] at hA ⊢; linarith [M.comm e c, heq_max], by dsimp [c_fun] at hB ⊢; linarith [M.comm e c, heq_max]⟩)
          (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          hab hae hac hau0 hau1 hbe hbc hbu0 hbu1 hce.symm heu0 heu1 hcu0 hcu1 hu01
        exact ⟨φ, h1, by rwa [M.comm c e, abs_sub_comm], h3, fun x y hne hnot => h4 x y hne (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩
    · by_cases hce_u : M.d u1 c + M.d a e ≤ M.d u1 e + M.d a c
      · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint_wlog M b a c e u0 u1
          (by rw [lt_max_iff] at hdisj ⊢; rcases hdisj with h | h <;> [right; left] <;> linarith [M.comm b a, M.comm a c, M.comm b e, M.comm a e, M.comm b c])
          (by dsimp only [c_fun] at hcu; linarith [M.comm b a])
          (le_of_not_ge hab_u) (by linarith [hce_u, heq_max])
          (by intro ⟨hA, hB⟩; apply hsideL; refine ⟨by dsimp [c_fun] at hA ⊢; linarith [M.comm b a, M.comm b e, M.comm b c, M.hyp a c b e], by dsimp [c_fun] at hB ⊢; linarith [M.comm b a, M.comm b e, M.comm b c, M.hyp a c b e]⟩)
          (by intro ⟨hA, hB⟩; apply hside0; refine ⟨by dsimp [c_fun] at hA ⊢; linarith [M.comm b a, M.comm b e, M.comm b c, M.hyp a c b e], by dsimp [c_fun] at hB ⊢; linarith [M.comm b a, M.comm b e, M.comm b c, M.hyp a c b e]⟩)
          (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          hab.symm hbc hbe hbu0 hbu1 hac hae hau0 hau1 hce hcu0 hcu1 heu0 heu1 hu01
        exact ⟨φ, by rwa [M.comm a b, abs_sub_comm], h2, h3, fun x y hne hnot => h4 x y hne (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩
      · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint_wlog M b a e c u0 u1
          (by rw [lt_max_iff] at hdisj ⊢; rcases hdisj with h | h <;> [left; right] <;> linarith [M.comm b a, M.comm c e, M.comm a c, M.comm b e, M.comm a e, M.comm b c])
          (by dsimp only [c_fun] at hcu; linarith [M.comm b a, M.comm c e])
          (by linarith [le_of_not_ge hab_u, heq_max]) (by linarith [le_of_not_ge hce_u, heq_max])
          (by intro ⟨hA, hB⟩; apply hsideL; refine ⟨by dsimp [c_fun] at hA ⊢; linarith [M.comm b a, M.comm c e], by dsimp [c_fun] at hB ⊢; linarith [M.comm b a, M.comm c e]⟩)
          (by intro ⟨hA, hB⟩; apply hside0; refine ⟨by dsimp [c_fun] at hA ⊢; linarith [M.comm b a, M.comm c e], by dsimp [c_fun] at hB ⊢; linarith [M.comm b a, M.comm c e]⟩)
          (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          hab.symm hbe hbc hbu0 hbu1 hae hac hau0 hau1 hce.symm heu0 heu1 hcu0 hcu1 hu01
        exact ⟨φ, by rwa [M.comm a b, abs_sub_comm], by rwa [M.comm c e, abs_sub_comm], h3, fun x y hne hnot => h4 x y hne (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩
  · have hcu' : c_fun u1 ≤ c_fun u0 := le_of_not_ge hcu
    by_cases hab_u : M.d u1 a + M.d b c ≤ M.d u1 b + M.d a c
    · by_cases hce_u : M.d u0 c + M.d a e ≤ M.d u0 e + M.d a c
      · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint_wlog M a b c e u1 u0 hdisj hcu' hab_u hce_u
          (by dsimp [c_fun] at hsideL; exact fun ⟨hA, hB⟩ => hsideL ⟨hB, hA⟩)
          (by dsimp [c_fun] at hside0; exact fun ⟨hA, hB⟩ => hside0 (by simpa only [neg_sub] using And.intro hB hA))
          (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          hab hac hae hau1 hau0 hbc hbe hbu1 hbu0 hce hcu1 hcu0 heu1 heu0 hu01.symm
        exact ⟨φ, h1, h2, by rwa [M.comm u0 u1, abs_sub_comm], fun x y hne hnot => h4 x y hne (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩
      · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint_wlog M a b e c u1 u0
          (by simpa only [M.comm e c, max_comm] using hdisj)
          (by dsimp only [c_fun] at hcu'; linarith [M.comm c e])
          (by linarith [hab_u, heq_max]) (le_of_not_ge hce_u)
          (by intro ⟨hA, hB⟩; apply hsideL; refine ⟨by dsimp [c_fun] at hB ⊢; linarith [M.comm e c, heq_max], by dsimp [c_fun] at hA ⊢; linarith [M.comm e c, heq_max]⟩)
          (by intro ⟨hA, hB⟩; apply hside0; refine ⟨by dsimp [c_fun] at hB ⊢; linarith [M.comm e c, heq_max], by dsimp [c_fun] at hA ⊢; linarith [M.comm e c, heq_max]⟩)
          (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          hab hae hac hau1 hau0 hbe hbc hbu1 hbu0 hce.symm heu1 heu0 hcu1 hcu0 hu01.symm
        exact ⟨φ, h1, by rwa [M.comm c e, abs_sub_comm], by rwa [M.comm u0 u1, abs_sub_comm], fun x y hne hnot => h4 x y hne (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩
    · by_cases hce_u : M.d u0 c + M.d a e ≤ M.d u0 e + M.d a c
      · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint_wlog M b a c e u1 u0
          (by rw [lt_max_iff] at hdisj ⊢; rcases hdisj with h | h <;> [right; left] <;> linarith [M.comm b a, M.comm a c, M.comm b e, M.comm a e, M.comm b c])
          (by dsimp only [c_fun] at hcu'; linarith [M.comm b a])
          (le_of_not_ge hab_u) (by linarith [hce_u, heq_max])
          (by intro ⟨hA, hB⟩; apply hsideL; refine ⟨by dsimp [c_fun] at hB ⊢; linarith [M.comm b a, M.comm b e, M.comm b c, M.hyp a c b e], by dsimp [c_fun] at hA ⊢; linarith [M.comm b a, M.comm b e, M.comm b c, M.hyp a c b e]⟩)
          (by intro ⟨hA, hB⟩; apply hside0; refine ⟨by dsimp [c_fun] at hB ⊢; linarith [M.comm b a, M.comm b e, M.comm b c, M.hyp a c b e], by dsimp [c_fun] at hA ⊢; linarith [M.comm b a, M.comm b e, M.comm b c, M.hyp a c b e]⟩)
          (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          hab.symm hbc hbe hbu1 hbu0 hac hae hau1 hau0 hce hcu1 hcu0 heu1 heu0 hu01.symm
        exact ⟨φ, by rwa [M.comm a b, abs_sub_comm], h2, by rwa [M.comm u0 u1, abs_sub_comm], fun x y hne hnot => h4 x y hne (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩
      · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint_wlog M b a e c u1 u0
          (by rw [lt_max_iff] at hdisj ⊢; rcases hdisj with h | h <;> [left; right] <;> linarith [M.comm b a, M.comm c e, M.comm a c, M.comm b e, M.comm a e, M.comm b c])
          (by dsimp only [c_fun] at hcu'; linarith [M.comm b a, M.comm c e])
          (by linarith [le_of_not_ge hab_u, heq_max]) (by linarith [le_of_not_ge hce_u, heq_max])
          (by intro ⟨hA, hB⟩; apply hsideL; refine ⟨by dsimp [c_fun] at hB ⊢; linarith [M.comm b a, M.comm c e], by dsimp [c_fun] at hA ⊢; linarith [M.comm b a, M.comm c e]⟩)
          (by intro ⟨hA, hB⟩; apply hside0; refine ⟨by dsimp [c_fun] at hB ⊢; linarith [M.comm b a, M.comm c e], by dsimp [c_fun] at hA ⊢; linarith [M.comm b a, M.comm c e]⟩)
          (fun x => by rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          hab.symm hbe hbc hbu1 hbu0 hae hac hau1 hau0 hce.symm heu1 heu0 hcu1 hcu0 hu01.symm
        exact ⟨φ, by rwa [M.comm a b, abs_sub_comm], by rwa [M.comm c e, abs_sub_comm], by rwa [M.comm u0 u1, abs_sub_comm], fun x y hne hnot => h4 x y hne (fun h => hnot (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))⟩

private noncomputable def o3_helly_p (M : Fin6ZeroHyp) (u : Fin 6) : ℝ :=
  (M.d 0 1 + M.d 0 u - M.d 1 u) / 2

private noncomputable def o3_helly_t (M : Fin6ZeroHyp) : ℝ :=
  (max (min (o3_helly_p M 2) (o3_helly_p M 3)) (min (o3_helly_p M 4) (o3_helly_p M 5)) +
   min (max (o3_helly_p M 2) (o3_helly_p M 3)) (max (o3_helly_p M 4) (o3_helly_p M 5))) / 2

private noncomputable def o3_helly_r (M : Fin6ZeroHyp) (u : Fin 6) : ℝ :=
  max (M.d u 0 - o3_helly_t M) (M.d u 1 - (M.d 0 1 - o3_helly_t M))

set_option maxHeartbeats 800000 in
private lemma o3_all_intersect_comb (sb : Fin 6 → Fin 6 → Prop)
    (hsymm : ∀ x y, sb x y → sb y x)
    (htrans : ∀ x y z, sb x y → sb y z → sb x z)
    (h01 : ¬ sb 0 1) (h23 : ¬ sb 2 3) (h45 : ¬ sb 4 5)
    (h0_23 : ¬ (sb 0 2 ∧ sb 0 3)) (h1_23 : ¬ (sb 1 2 ∧ sb 1 3))
    (h0_45 : ¬ (sb 0 4 ∧ sb 0 5)) (h1_45 : ¬ (sb 1 4 ∧ sb 1 5)) :
    (¬ sb 0 3 ∧ ¬ sb 0 5 ∧ ¬ sb 2 1 ∧ ¬ sb 2 5 ∧ ¬ sb 4 1 ∧ ¬ sb 4 3) ∨
    (¬ sb 0 3 ∧ ¬ sb 0 4 ∧ ¬ sb 2 1 ∧ ¬ sb 2 4 ∧ ¬ sb 5 1 ∧ ¬ sb 5 3) ∨
    (¬ sb 0 2 ∧ ¬ sb 0 5 ∧ ¬ sb 3 1 ∧ ¬ sb 3 5 ∧ ¬ sb 4 1 ∧ ¬ sb 4 2) ∨
    (¬ sb 0 2 ∧ ¬ sb 0 4 ∧ ¬ sb 3 1 ∧ ¬ sb 3 4 ∧ ¬ sb 5 1 ∧ ¬ sb 5 2) ∨
    (¬ sb 0 2 ∧ ¬ sb 1 3 ∧ ¬ sb 0 4 ∧ ¬ sb 5 1 ∧ ¬ sb 5 2 ∧ ¬ sb 1 4 ∧ ¬ sb 2 4 ∧ ¬ sb 3 0 ∧ ¬ sb 3 5) ∨
    (¬ sb 0 2 ∧ ¬ sb 1 3 ∧ ¬ sb 0 5 ∧ ¬ sb 4 1 ∧ ¬ sb 4 2 ∧ ¬ sb 1 5 ∧ ¬ sb 2 5 ∧ ¬ sb 3 0 ∧ ¬ sb 3 4) ∨
    (¬ sb 0 3 ∧ ¬ sb 1 2 ∧ ¬ sb 0 4 ∧ ¬ sb 5 1 ∧ ¬ sb 5 3 ∧ ¬ sb 1 4 ∧ ¬ sb 3 4 ∧ ¬ sb 2 0 ∧ ¬ sb 2 5) ∨
    (¬ sb 0 3 ∧ ¬ sb 1 2 ∧ ¬ sb 0 5 ∧ ¬ sb 4 1 ∧ ¬ sb 4 3 ∧ ¬ sb 1 5 ∧ ¬ sb 3 5 ∧ ¬ sb 2 0 ∧ ¬ sb 2 4) ∨
    (¬ sb 0 5 ∧ ¬ sb 1 2 ∧ ¬ sb 0 4 ∧ ¬ sb 3 1 ∧ ¬ sb 3 5 ∧ ¬ sb 1 4 ∧ ¬ sb 5 2 ∧ ¬ sb 2 0 ∧ ¬ sb 4 3) ∨
    (¬ sb 0 4 ∧ ¬ sb 1 2 ∧ ¬ sb 0 5 ∧ ¬ sb 3 1 ∧ ¬ sb 3 4 ∧ ¬ sb 1 5 ∧ ¬ sb 4 2 ∧ ¬ sb 2 0 ∧ ¬ sb 5 3) ∨
    (¬ sb 0 5 ∧ ¬ sb 1 3 ∧ ¬ sb 0 4 ∧ ¬ sb 2 1 ∧ ¬ sb 2 5 ∧ ¬ sb 1 4 ∧ ¬ sb 5 3 ∧ ¬ sb 3 0 ∧ ¬ sb 4 2) ∨
    (¬ sb 0 4 ∧ ¬ sb 1 3 ∧ ¬ sb 0 5 ∧ ¬ sb 2 1 ∧ ¬ sb 2 4 ∧ ¬ sb 1 5 ∧ ¬ sb 4 3 ∧ ¬ sb 3 0 ∧ ¬ sb 5 2) := by
  by_contra h
  have h10 : ¬ sb 1 0 := fun x => h01 (hsymm _ _ x)
  have h32 : ¬ sb 3 2 := fun x => h23 (hsymm _ _ x)
  have h54 : ¬ sb 5 4 := fun x => h45 (hsymm _ _ x)
  have sym : ∀ {a b : Fin 6}, ¬ sb a b → ¬ sb b a := fun hab hba => hab (hsymm _ _ hba)
  by_cases h02 : sb 0 2 <;> by_cases h03 : sb 0 3
  · exact h0_23 ⟨h02, h03⟩
  all_goals by_cases h12 : sb 1 2 <;> by_cases h13 : sb 1 3
  all_goals try exact h1_23 ⟨h12, h13⟩
  all_goals try exact h01 (htrans 0 2 1 h02 (hsymm _ _ h12))
  all_goals try exact h01 (htrans 0 3 1 h03 (hsymm _ _ h13))
  all_goals by_cases h04 : sb 0 4 <;> by_cases h05 : sb 0 5
  all_goals try exact h0_45 ⟨h04, h05⟩
  all_goals by_cases h14 : sb 1 4 <;> by_cases h15 : sb 1 5
  all_goals try exact h1_45 ⟨h14, h15⟩
  all_goals try exact h01 (htrans 0 4 1 h04 (hsymm _ _ h14))
  all_goals try exact h01 (htrans 0 5 1 h05 (hsymm _ _ h15))
  all_goals by_cases h24 : sb 2 4 <;> by_cases h25 : sb 2 5
  all_goals try exact h45 (htrans 4 2 5 (hsymm _ _ h24) h25)
  all_goals by_cases h34 : sb 3 4 <;> by_cases h35 : sb 3 5
  all_goals try exact h45 (htrans 4 3 5 (hsymm _ _ h34) h35)
  all_goals try exact h23 (htrans 2 4 3 h24 (hsymm _ _ h34))
  all_goals try exact h23 (htrans 2 5 3 h25 (hsymm _ _ h35))
  all_goals try exact h01 (htrans 0 2 1 h02 (htrans 2 4 1 h24 (hsymm _ _ h14)))
  all_goals try exact h01 (htrans 0 2 1 h02 (htrans 2 5 1 h25 (hsymm _ _ h15)))
  all_goals try exact h01 (htrans 0 3 1 h03 (htrans 3 4 1 h34 (hsymm _ _ h14)))
  all_goals try exact h01 (htrans 0 3 1 h03 (htrans 3 5 1 h35 (hsymm _ _ h15)))
  all_goals try exact h01 (htrans 0 4 1 h04 (htrans 4 2 1 (hsymm _ _ h24) (hsymm _ _ h12)))
  all_goals try exact h01 (htrans 0 4 1 h04 (htrans 4 3 1 (hsymm _ _ h34) (hsymm _ _ h13)))
  all_goals try exact h01 (htrans 0 5 1 h05 (htrans 5 2 1 (hsymm _ _ h25) (hsymm _ _ h12)))
  all_goals try exact h01 (htrans 0 5 1 h05 (htrans 5 3 1 (hsymm _ _ h35) (hsymm _ _ h13)))
  all_goals try exact h0_23 ⟨h02, htrans 0 4 3 h04 (hsymm _ _ h34)⟩
  all_goals try exact h0_23 ⟨h02, htrans 0 5 3 h05 (hsymm _ _ h35)⟩
  all_goals try exact h0_23 ⟨htrans 0 4 2 h04 (hsymm _ _ h24), h03⟩
  all_goals try exact h0_23 ⟨htrans 0 5 2 h05 (hsymm _ _ h25), h03⟩
  all_goals try exact h1_23 ⟨h12, htrans 1 4 3 h14 (hsymm _ _ h34)⟩
  all_goals try exact h1_23 ⟨h12, htrans 1 5 3 h15 (hsymm _ _ h35)⟩
  all_goals try exact h1_23 ⟨htrans 1 4 2 h14 (hsymm _ _ h24), h13⟩
  all_goals try exact h1_23 ⟨htrans 1 5 2 h15 (hsymm _ _ h25), h13⟩
  all_goals try exact h0_45 ⟨h04, htrans 0 2 5 h02 h25⟩
  all_goals try exact h0_45 ⟨h04, htrans 0 3 5 h03 h35⟩
  all_goals try exact h0_45 ⟨htrans 0 2 4 h02 h24, h05⟩
  all_goals try exact h0_45 ⟨htrans 0 3 4 h03 h34, h05⟩
  all_goals try exact h1_45 ⟨h14, htrans 1 2 5 h12 h25⟩
  all_goals try exact h1_45 ⟨h14, htrans 1 3 5 h13 h35⟩
  all_goals try exact h1_45 ⟨htrans 1 2 4 h12 h24, h15⟩
  all_goals try exact h1_45 ⟨htrans 1 3 4 h13 h34, h15⟩
  all_goals first
    | exact (h (Or.inl ⟨h03, h05, sym h12, h25, sym h14, sym h34⟩)).elim
    | exact (h (Or.inr (Or.inl ⟨h03, h04, sym h12, h24, sym h15, sym h35⟩))).elim
    | exact (h (Or.inr (Or.inr (Or.inl ⟨h02, h05, sym h13, h35, sym h14, sym h24⟩)))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inl ⟨h02, h04, sym h13, h34, sym h15, sym h25⟩))))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h02, h13, h04, sym h15, sym h25, h14, h24, sym h03, h35⟩)))))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h02, h13, h05, sym h14, sym h24, h15, h25, sym h03, h34⟩))))))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h03, h12, h04, sym h15, sym h35, h14, h34, sym h02, h25⟩)))))))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h03, h12, h05, sym h14, sym h34, h15, h35, sym h02, h24⟩))))))))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h05, h12, h04, sym h13, h35, h14, sym h25, sym h02, sym h34⟩)))))))))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h04, h12, h05, sym h13, h34, h15, sym h24, sym h02, sym h35⟩))))))))))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h05, h13, h04, sym h12, h25, h14, sym h35, sym h03, sym h24⟩)))))))))))).elim
    | exact (h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h04, h13, h05, sym h12, h24, h15, sym h34, sym h03, sym h25⟩)))))))))))).elim

set_option maxHeartbeats 400000 in
private lemma o3_1d_check_aux (M : Fin6ZeroHyp) (r : Fin 6 → ℝ) (sb : Fin 6 → Fin 6 → Prop)
    (hsb_symm : ∀ x y, sb x y → sb y x)
    (hr_nn : ∀ x, 0 ≤ r x)
    (hr_lip : ∀ x y, |r x - r y| ≤ M.d x y)
    (nsb_le : ∀ x y, ¬ sb x y → r x + r y ≤ M.d x y)
    (s2 s4 : ℝ) (i2 j2 i4 j4 : Fin 6)
    (hs2 : s2 = 1 ∧ i2 = 2 ∧ j2 = 3 ∨ s2 = -1 ∧ i2 = 3 ∧ j2 = 2)
    (hs4 : s4 = 1 ∧ i4 = 4 ∧ j4 = 5 ∨ s4 = -1 ∧ i4 = 5 ∧ j4 = 4)
    (hA : ¬ sb 0 j2) (hB : ¬ sb 0 j4) (hC : ¬ sb i2 1)
    (hD : ¬ sb i2 j4) (hE : ¬ sb i4 1) (hF : ¬ sb i4 j2) :
    ∀ x y : Fin 6, x ≠ y →
      ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
         (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) →
      |![r 0, -r 1, s2 * r 2, -s2 * r 3, s4 * r 4, -s4 * r 5] x -
        ![r 0, -r 1, s2 * r 2, -s2 * r 3, s4 * r 4, -s4 * r 5] y| ≤ M.d x y := by
  let sgn : Fin 6 → ℝ := fun z => if z = 0 ∨ z = i2 ∨ z = i4 then 1 else -1
  have hsgn_mul : ∀ z : Fin 6,
      ![r 0, -r 1, s2 * r 2, -s2 * r 3, s4 * r 4, -s4 * r 5] z = sgn z * r z := by
    intro z
    rcases hs2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hs4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases z <;>
      simp [sgn, Fin.isValue]
  have hopp : ∀ a b, ¬ sb a b → |r a + r b| ≤ M.d a b := fun a b h => by
    rw [abs_of_nonneg (add_nonneg (hr_nn a) (hr_nn b))]; exact nsb_le a b h
  have hopp' : ∀ a b, ¬ sb a b → |-(r a + r b)| ≤ M.d a b := fun a b h => by
    rw [abs_neg]; exact hopp a b h
  have hA' : ¬ sb j2 0 := fun z => hA (hsb_symm _ _ z)
  have hB' : ¬ sb j4 0 := fun z => hB (hsb_symm _ _ z)
  have hC' : ¬ sb 1 i2 := fun z => hC (hsb_symm _ _ z)
  have hD' : ¬ sb j4 i2 := fun z => hD (hsb_symm _ _ z)
  have hE' : ¬ sb 1 i4 := fun z => hE (hsb_symm _ _ z)
  have hF' : ¬ sb j2 i4 := fun z => hF (hsb_symm _ _ z)
  intro x y _ hnot
  rw [hsgn_mul x, hsgn_mul y]
  by_cases hx : x = 0 ∨ x = i2 ∨ x = i4 <;> by_cases hy : y = 0 ∨ y = i2 ∨ y = i4
  · have hx1 : sgn x = 1 := if_pos hx
    have hy1 : sgn y = 1 := if_pos hy
    rw [hx1, hy1, one_mul, one_mul]; exact hr_lip x y
  · have hx1 : sgn x = 1 := if_pos hx
    have hy1 : sgn y = -1 := if_neg hy
    rw [hx1, hy1, one_mul, neg_one_mul, sub_neg_eq_add]
    have hy' : y = 1 ∨ y = j2 ∨ y = j4 := by
      rcases hs2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases hs4 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        fin_cases y <;> simp at hy ⊢
    rcases hx with hx0 | hx2 | hx4 <;> rcases hy' with hy1 | hy2 | hy4
    · rw [hx0, hy1] at hnot; exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
    · rw [hx0, hy2]; exact hopp 0 j2 hA
    · rw [hx0, hy4]; exact hopp 0 j4 hB
    · rw [hx2, hy1]; exact hopp i2 1 hC
    · rw [hx2, hy2] at hnot; exact absurd (by rcases hs2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp) hnot
    · rw [hx2, hy4]; exact hopp i2 j4 hD
    · rw [hx4, hy1]; exact hopp i4 1 hE
    · rw [hx4, hy2]; exact hopp i4 j2 hF
    · rw [hx4, hy4] at hnot; exact absurd (by rcases hs4 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp) hnot
  · have hx1 : sgn x = -1 := if_neg hx
    have hy1 : sgn y = 1 := if_pos hy
    rw [hx1, hy1, one_mul, neg_one_mul, show -r x - r y = -(r x + r y) by ring]
    have hx' : x = 1 ∨ x = j2 ∨ x = j4 := by
      rcases hs2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases hs4 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        fin_cases x <;> simp at hx ⊢
    rcases hy with hy0 | hy2 | hy4 <;> rcases hx' with hx1' | hx2 | hx4
    · rw [hx1', hy0] at hnot; exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hnot
    · rw [hx2, hy0]; exact hopp' j2 0 hA'
    · rw [hx4, hy0]; exact hopp' j4 0 hB'
    · rw [hx1', hy2]; exact hopp' 1 i2 hC'
    · rw [hx2, hy2] at hnot; exact absurd (by rcases hs2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp) hnot
    · rw [hx4, hy2]; exact hopp' j4 i2 hD'
    · rw [hx1', hy4]; exact hopp' 1 i4 hE'
    · rw [hx2, hy4]; exact hopp' j2 i4 hF'
    · rw [hx4, hy4] at hnot; exact absurd (by rcases hs4 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp) hnot
  · have hx1 : sgn x = -1 := if_neg hx
    have hy1 : sgn y = -1 := if_neg hy
    rw [hx1, hy1, neg_one_mul, neg_one_mul, show -r x - -r y = -(r x - r y) by ring, abs_neg]
    exact hr_lip x y

set_option maxHeartbeats 2400000 in
private lemma o3_all_intersect (M : Fin6ZeroHyp)
    (h01 : M.d 0 1 + M.d 2 3 ≥ max (M.d 0 2 + M.d 1 3) (M.d 0 3 + M.d 1 2))
    (h02 : M.d 0 1 + M.d 4 5 ≥ max (M.d 0 4 + M.d 1 5) (M.d 0 5 + M.d 1 4))
    (h12 : M.d 2 3 + M.d 4 5 ≥ max (M.d 2 4 + M.d 3 5) (M.d 2 5 + M.d 3 4)) :
    ∃ P : Fin 6 → ℝ × ℝ,
      M.d 0 1 ^ 2 ≤ ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 ∧
      M.d 2 3 ^ 2 ≤ ((P 2).1 - (P 3).1) ^ 2 + ((P 2).2 - (P 3).2) ^ 2 ∧
      M.d 4 5 ^ 2 ≤ ((P 4).1 - (P 5).1) ^ 2 + ((P 4).2 - (P 5).2) ^ 2 ∧
      (∀ x y : Fin 6, x ≠ y →
        ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
           (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) →
        ((P x).1 - (P y).1) ^ 2 + ((P x).2 - (P y).2) ^ 2 ≤ M.d x y ^ 2) := by
  let p := o3_helly_p M
  let t := o3_helly_t M
  let r := o3_helly_r M
  have hp_bounds : ∀ u, 0 ≤ p u ∧ p u ≤ M.d 0 1 := fun u => by
    dsimp [p, o3_helly_p]
    constructor
    · linarith [M.tri 1 0 u, M.comm 0 1]
    · linarith [M.tri 0 1 u]
  have hlo_le_hi : max (min (p 2) (p 3)) (min (p 4) (p 5)) ≤
      min (max (p 2) (p 3)) (max (p 4) (p 5)) := by
    have h2345 : min (p 2) (p 3) ≤ max (p 4) (p 5) := by
      by_contra hlt; push_neg at hlt
      have hp2 : p 4 < p 2 ∧ p 5 < p 2 := ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_left _ _)),
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_left _ _))⟩
      have hp3 : p 4 < p 3 ∧ p 5 < p 3 := ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_right _ _)),
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_right _ _))⟩
      have h0124 := M.hyp 2 4 0 1; have h0135 := M.hyp 3 5 0 1
      have h0125 := M.hyp 2 5 0 1; have h0134 := M.hyp 3 4 0 1
      rw [le_max_iff] at h0124 h0135 h0125 h0134
      dsimp [p, o3_helly_p] at hp2 hp3
      have h_24 : M.d 2 4 + M.d 0 1 ≤ M.d 2 0 + M.d 4 1 := by
        rcases h0124 with h | h <;> [exact h; linarith [M.comm 0 2, M.comm 1 4, M.comm 1 2, M.comm 0 4]]
      have h_35 : M.d 3 5 + M.d 0 1 ≤ M.d 3 0 + M.d 5 1 := by
        rcases h0135 with h | h <;> [exact h; linarith [M.comm 0 3, M.comm 1 5, M.comm 1 3, M.comm 0 5]]
      have h_25 : M.d 2 5 + M.d 0 1 ≤ M.d 2 0 + M.d 5 1 := by
        rcases h0125 with h | h <;> [exact h; linarith [M.comm 0 2, M.comm 1 5, M.comm 1 2, M.comm 0 5]]
      have h_34 : M.d 3 4 + M.d 0 1 ≤ M.d 3 0 + M.d 4 1 := by
        rcases h0134 with h | h <;> [exact h; linarith [M.comm 0 3, M.comm 1 4, M.comm 1 3, M.comm 0 4]]
      have h23 : M.d 2 3 ≤ M.d 2 0 + M.d 3 1 - M.d 0 1 ∨ M.d 2 3 ≤ M.d 2 1 + M.d 3 0 - M.d 0 1 := by
        have h := M.hyp 2 3 0 1; rw [le_max_iff] at h; rcases h with h | h <;> [left; right] <;> linarith
      have h23 : M.d 2 3 ≤ M.d 2 0 + M.d 3 1 - M.d 0 1 ∨ M.d 2 3 ≤ M.d 2 1 + M.d 3 0 - M.d 0 1 := by
        have h := M.hyp 2 3 0 1; rw [le_max_iff] at h; rcases h with h | h <;> [left; right] <;> linarith
      have h45 : M.d 4 5 ≤ M.d 4 0 + M.d 5 1 - M.d 0 1 ∨ M.d 4 5 ≤ M.d 4 1 + M.d 5 0 - M.d 0 1 := by
        have h := M.hyp 4 5 0 1; rw [le_max_iff] at h; rcases h with h | h <;> [left; right] <;> linarith
      have h24_eq : M.d 2 4 + M.d 0 1 = M.d 2 0 + M.d 4 1 := by
        have h := M.hyp 2 0 4 1; rw [le_max_iff] at h
        rcases h with h | h
        · linarith [h_24, M.comm 0 2, M.comm 0 4, M.comm 1 4, M.comm 2 4]
        · linarith [hp2.1, M.comm 0 2, M.comm 0 4, M.comm 1 2, M.comm 1 4, M.comm 2 0, M.comm 4 1]
      have h35_eq : M.d 3 5 + M.d 0 1 = M.d 3 0 + M.d 5 1 := by
        have h := M.hyp 3 0 5 1; rw [le_max_iff] at h
        rcases h with h | h
        · linarith [h_35, M.comm 0 3, M.comm 0 5, M.comm 1 5, M.comm 3 5]
        · linarith [hp3.2, M.comm 0 3, M.comm 0 5, M.comm 1 3, M.comm 1 5, M.comm 3 0, M.comm 5 1]
      have h25_eq : M.d 2 5 + M.d 0 1 = M.d 2 0 + M.d 5 1 := by
        have h := M.hyp 2 0 5 1; rw [le_max_iff] at h
        rcases h with h | h
        · linarith [h_25, M.comm 0 2, M.comm 0 5, M.comm 1 5, M.comm 2 5]
        · linarith [hp2.2, M.comm 0 2, M.comm 0 5, M.comm 1 2, M.comm 1 5, M.comm 2 0, M.comm 5 1]
      have h34_eq : M.d 3 4 + M.d 0 1 = M.d 3 0 + M.d 4 1 := by
        have h := M.hyp 3 0 4 1; rw [le_max_iff] at h
        rcases h with h | h
        · linarith [h_34, M.comm 0 3, M.comm 0 4, M.comm 1 4, M.comm 3 4]
        · linarith [hp3.1, M.comm 0 3, M.comm 0 4, M.comm 1 3, M.comm 1 4, M.comm 3 0, M.comm 4 1]
      rw [ge_iff_le, max_le_iff] at h12
      rcases h23 with h23 | h23 <;> rcases h45 with h45 | h45
      · linarith [h12.1, h24_eq, h35_eq, hp3.1, hp2.2, M.comm 0 2, M.comm 0 3, M.comm 0 4, M.comm 0 5, M.comm 1 2, M.comm 1 3, M.comm 1 4, M.comm 1 5]
      · linarith [h12.2, h25_eq, h34_eq, hp3.2, hp2.1, M.comm 0 2, M.comm 0 3, M.comm 0 4, M.comm 0 5, M.comm 1 2, M.comm 1 3, M.comm 1 4, M.comm 1 5]
      · linarith [h12.2, h25_eq, h34_eq, hp2.1, hp3.2, M.comm 0 2, M.comm 0 3, M.comm 0 4, M.comm 0 5, M.comm 1 2, M.comm 1 3, M.comm 1 4, M.comm 1 5]
      · linarith [h12.1, h24_eq, h35_eq, hp2.2, hp3.1, M.comm 0 2, M.comm 0 3, M.comm 0 4, M.comm 0 5, M.comm 1 2, M.comm 1 3, M.comm 1 4, M.comm 1 5]
    have h4523 : min (p 4) (p 5) ≤ max (p 2) (p 3) := by
      by_contra hlt; push_neg at hlt
      have hp4 : p 2 < p 4 ∧ p 3 < p 4 := ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_left _ _)),
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_left _ _))⟩
      have hp5 : p 2 < p 5 ∧ p 3 < p 5 := ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_right _ _)),
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_right _ _))⟩
      have h0142 := M.hyp 4 2 0 1; have h0153 := M.hyp 5 3 0 1
      have h0143 := M.hyp 4 3 0 1; have h0152 := M.hyp 5 2 0 1
      rw [le_max_iff] at h0142 h0153 h0143 h0152
      dsimp [p, o3_helly_p] at hp4 hp5
      have h_42 : M.d 4 2 + M.d 0 1 ≤ M.d 4 0 + M.d 2 1 := by
        rcases h0142 with h | h <;> [exact h; linarith [M.comm 0 4, M.comm 1 2, M.comm 1 4, M.comm 0 2]]
      have h_53 : M.d 5 3 + M.d 0 1 ≤ M.d 5 0 + M.d 3 1 := by
        rcases h0153 with h | h <;> [exact h; linarith [M.comm 0 5, M.comm 1 3, M.comm 1 5, M.comm 0 3]]
      have h_43 : M.d 4 3 + M.d 0 1 ≤ M.d 4 0 + M.d 3 1 := by
        rcases h0143 with h | h <;> [exact h; linarith [M.comm 0 4, M.comm 1 3, M.comm 1 4, M.comm 0 3]]
      have h_52 : M.d 5 2 + M.d 0 1 ≤ M.d 5 0 + M.d 2 1 := by
        rcases h0152 with h | h <;> [exact h; linarith [M.comm 0 5, M.comm 1 2, M.comm 1 5, M.comm 0 2]]
      have h23 : M.d 2 3 ≤ M.d 2 0 + M.d 3 1 - M.d 0 1 ∨ M.d 2 3 ≤ M.d 2 1 + M.d 3 0 - M.d 0 1 := by
        have h := M.hyp 2 3 0 1; rw [le_max_iff] at h; rcases h with h | h <;> [left; right] <;> linarith
      have h45 : M.d 4 5 ≤ M.d 4 0 + M.d 5 1 - M.d 0 1 ∨ M.d 4 5 ≤ M.d 4 1 + M.d 5 0 - M.d 0 1 := by
        have h := M.hyp 4 5 0 1; rw [le_max_iff] at h; rcases h with h | h <;> [left; right] <;> linarith
      have h42_eq : M.d 4 2 + M.d 0 1 = M.d 4 0 + M.d 2 1 := by
        have h := M.hyp 4 0 2 1; rw [le_max_iff] at h
        rcases h with h | h
        · linarith [h_42, M.comm 0 4, M.comm 0 2, M.comm 1 2, M.comm 4 2]
        · linarith [hp4.1, M.comm 0 4, M.comm 0 2, M.comm 1 4, M.comm 1 2]
      have h53_eq : M.d 5 3 + M.d 0 1 = M.d 5 0 + M.d 3 1 := by
        have h := M.hyp 5 0 3 1; rw [le_max_iff] at h
        rcases h with h | h
        · linarith [h_53, M.comm 0 5, M.comm 0 3, M.comm 1 3, M.comm 5 3]
        · linarith [hp5.2, M.comm 0 5, M.comm 0 3, M.comm 1 5, M.comm 1 3]
      have h43_eq : M.d 4 3 + M.d 0 1 = M.d 4 0 + M.d 3 1 := by
        have h := M.hyp 4 0 3 1; rw [le_max_iff] at h
        rcases h with h | h
        · linarith [h_43, M.comm 0 4, M.comm 0 3, M.comm 1 3, M.comm 4 3]
        · linarith [hp4.2, M.comm 0 4, M.comm 0 3, M.comm 1 4, M.comm 1 3]
      have h52_eq : M.d 5 2 + M.d 0 1 = M.d 5 0 + M.d 2 1 := by
        have h := M.hyp 5 0 2 1; rw [le_max_iff] at h
        rcases h with h | h
        · linarith [h_52, M.comm 0 5, M.comm 0 2, M.comm 1 2, M.comm 5 2]
        · linarith [hp5.1, M.comm 0 5, M.comm 0 2, M.comm 1 5, M.comm 1 2]
      rw [ge_iff_le, max_le_iff] at h12
      rcases h23 with h23 | h23 <;> rcases h45 with h45 | h45
      · linarith [h12.1, h42_eq, h53_eq, hp4.1, hp5.2, M.comm 2 4, M.comm 3 5, M.comm 0 2, M.comm 0 3, M.comm 0 4, M.comm 0 5, M.comm 1 2, M.comm 1 3, M.comm 1 4, M.comm 1 5]
      · linarith [h12.2, h43_eq, h52_eq, hp4.2, hp5.1, M.comm 2 5, M.comm 3 4, M.comm 0 2, M.comm 0 3, M.comm 0 4, M.comm 0 5, M.comm 1 2, M.comm 1 3, M.comm 1 4, M.comm 1 5]
      · linarith [h12.2, h43_eq, h52_eq, hp5.1, hp4.2, M.comm 2 5, M.comm 3 4, M.comm 0 2, M.comm 0 3, M.comm 0 4, M.comm 0 5, M.comm 1 2, M.comm 1 3, M.comm 1 4, M.comm 1 5]
      · linarith [h12.1, h42_eq, h53_eq, hp5.2, hp4.1, M.comm 2 4, M.comm 3 5, M.comm 0 2, M.comm 0 3, M.comm 0 4, M.comm 0 5, M.comm 1 2, M.comm 1 3, M.comm 1 4, M.comm 1 5]
    exact max_le (le_min min_le_max h2345) (le_min h4523 min_le_max)
  have ht_bounds : 0 ≤ t ∧ t ≤ M.d 0 1 := by
    have hlo_ge : 0 ≤ max (min (p 2) (p 3)) (min (p 4) (p 5)) :=
      le_max_of_le_left (le_min (hp_bounds 2).1 (hp_bounds 3).1)
    have hhi_le : min (max (p 2) (p 3)) (max (p 4) (p 5)) ≤ M.d 0 1 :=
      le_trans (min_le_left _ _) (max_le (hp_bounds 2).2 (hp_bounds 3).2)
    dsimp [t, o3_helly_t]; constructor <;> linarith [hlo_le_hi, hlo_ge, hhi_le]
  have hr_nn : ∀ u, 0 ≤ r u := fun u => by
    dsimp [r, o3_helly_r]
    rcases le_total (M.d u 0 - o3_helly_t M) (M.d u 1 - (M.d 0 1 - o3_helly_t M)) with h | h
    · rw [max_eq_right h]; linarith [M.tri 0 u 1, M.comm 0 u, M.comm 0 1, M.comm u 1]
    · rw [max_eq_left h]; linarith [M.tri 0 u 1, M.comm 0 u, M.comm 0 1, M.comm u 1]
  have hr_01 : r 0 + r 1 = M.d 0 1 := by
    dsimp [r, o3_helly_r]
    rw [M.self 0, M.self 1, M.comm 1 0]
    have h0 : max (0 - o3_helly_t M) (M.d 0 1 - (M.d 0 1 - o3_helly_t M)) = o3_helly_t M := by
      rw [max_eq_right (by linarith [ht_bounds.1])]; ring
    have h1 : max (M.d 0 1 - o3_helly_t M) (0 - (M.d 0 1 - o3_helly_t M)) = M.d 0 1 - o3_helly_t M := by
      rw [max_eq_left (by linarith [ht_bounds.2])]
    rw [h0, h1]; ring
  have hr_tri : ∀ u v, M.d u v ≤ r u + r v := by
    intro u v
    have h := M.hyp u v 0 1
    rw [le_max_iff] at h
    have hu0 : M.d u 0 - t ≤ r u := le_max_left _ _
    have hu1 : M.d u 1 - (M.d 0 1 - t) ≤ r u := le_max_right _ _
    have hv0 : M.d v 0 - t ≤ r v := le_max_left _ _
    have hv1 : M.d v 1 - (M.d 0 1 - t) ≤ r v := le_max_right _ _
    rcases h with h | h <;> linarith [h, hu0, hu1, hv0, hv1]
  have hr_lip : ∀ u v, |r u - r v| ≤ M.d u v := by
    intro u v
    have h1 : r u ≤ r v + M.d u v := by
      dsimp [r, o3_helly_r]
      apply max_le
      · exact le_trans (by linarith [M.tri u v 0]) (add_le_add (le_max_left _ _) le_rfl)
      · exact le_trans (by linarith [M.tri u v 1]) (add_le_add (le_max_right _ _) le_rfl)
    have h2 : r v ≤ r u + M.d u v := by
      dsimp [r, o3_helly_r]
      apply max_le
      · exact le_trans (by linarith [M.tri v u 0, M.comm v u]) (add_le_add (le_max_left _ _) le_rfl)
      · exact le_trans (by linarith [M.tri v u 1, M.comm v u]) (add_le_add (le_max_right _ _) le_rfl)
    rw [abs_le]; constructor <;> linarith
  have hr_trans : ∀ x y z, M.d x y < r x + r y → M.d y z < r y + r z → M.d x z < r x + r z := by
    intro x y z hxy hyz
    by_contra hxz
    have hxz_eq : M.d x z = r x + r z := le_antisymm (hr_tri x z) (le_of_not_gt hxz)
    have hx0 : M.d x 0 - t ≤ r x := le_max_left _ _
    have hx1 : M.d x 1 - (M.d 0 1 - t) ≤ r x := le_max_right _ _
    have hz0 : M.d z 0 - t ≤ r z := le_max_left _ _
    have hz1 : M.d z 1 - (M.d 0 1 - t) ≤ r z := le_max_right _ _
    rcases le_total (M.d y 0 - t) (M.d y 1 - (M.d 0 1 - t)) with hy | hy
    · have hry : r y = M.d y 1 - (M.d 0 1 - t) := max_eq_right hy
      have h := M.hyp x z y 1
      rw [le_max_iff] at h
      rcases h with h | h <;> linarith [h, hxz_eq, hry, hx1, hz1, hxy, hyz, M.comm y z, M.comm z y]
    · have hry : r y = M.d y 0 - t := max_eq_left hy
      have h := M.hyp x z y 0
      rw [le_max_iff] at h
      rcases h with h | h <;> linarith [h, hxz_eq, hry, hx0, hz0, hxy, hyz, M.comm y z, M.comm z y]
  have hsb0_lt : ∀ u, M.d 0 u < r 0 + r u → p u < t := by
    intro u hu
    have hr0 : r 0 = t := by
      dsimp [r, o3_helly_r]; rw [M.self 0, M.comm 0 1, max_eq_right (by linarith [ht_bounds.1])]; ring
    rw [hr0] at hu
    rcases le_total (M.d u 0 - t) (M.d u 1 - (M.d 0 1 - t)) with h | h
    · have hru : r u = M.d u 1 - (M.d 0 1 - t) := max_eq_right h
      dsimp [p, o3_helly_p]; linarith [M.comm u 0, M.comm u 1]
    · have hru : r u = M.d u 0 - t := max_eq_left h
      linarith [M.comm 0 u]
  have hsb1_gt : ∀ u, M.d 1 u < r 1 + r u → t < p u := by
    intro u hu
    have hr1 : r 1 = M.d 0 1 - t := by
      dsimp [r, o3_helly_r]; rw [M.self 1, M.comm 1 0, max_eq_left (by linarith [ht_bounds.2])]
    rw [hr1] at hu
    rcases le_total (M.d u 0 - t) (M.d u 1 - (M.d 0 1 - t)) with h | h
    · have hru : r u = M.d u 1 - (M.d 0 1 - t) := max_eq_right h
      linarith [M.comm 1 u]
    · have hru : r u = M.d u 0 - t := max_eq_left h
      dsimp [p, o3_helly_p]; linarith [M.comm u 0, M.comm u 1]
  have h0_23 : ¬ (M.d 0 2 < r 0 + r 2 ∧ M.d 0 3 < r 0 + r 3) := by
    intro ⟨h2, h3⟩
    have hp2 := hsb0_lt 2 h2; have hp3 := hsb0_lt 3 h3
    have ht_le : t ≤ max (p 2) (p 3) := by
      dsimp [t, o3_helly_t]
      linarith [hlo_le_hi, min_le_left (max (p 2) (p 3)) (max (p 4) (p 5))]
    have hlt : max (p 2) (p 3) < t := max_lt hp2 hp3
    linarith
  have h1_23 : ¬ (M.d 1 2 < r 1 + r 2 ∧ M.d 1 3 < r 1 + r 3) := by
    intro ⟨h2, h3⟩
    have hp2 := hsb1_gt 2 h2; have hp3 := hsb1_gt 3 h3
    have ht_ge : min (p 2) (p 3) ≤ t := by
      dsimp [t, o3_helly_t]
      linarith [hlo_le_hi, le_max_left (min (p 2) (p 3)) (min (p 4) (p 5))]
    have hlt : t < min (p 2) (p 3) := lt_min hp2 hp3
    linarith
  have h0_45 : ¬ (M.d 0 4 < r 0 + r 4 ∧ M.d 0 5 < r 0 + r 5) := by
    intro ⟨h4, h5⟩
    have hp4 := hsb0_lt 4 h4; have hp5 := hsb0_lt 5 h5
    have ht_le : t ≤ max (p 4) (p 5) := by
      dsimp [t, o3_helly_t]
      linarith [hlo_le_hi, min_le_right (max (p 2) (p 3)) (max (p 4) (p 5))]
    have hlt : max (p 4) (p 5) < t := max_lt hp4 hp5
    linarith
  have h1_45 : ¬ (M.d 1 4 < r 1 + r 4 ∧ M.d 1 5 < r 1 + r 5) := by
    intro ⟨h4, h5⟩
    have hp4 := hsb1_gt 4 h4; have hp5 := hsb1_gt 5 h5
    have ht_ge : min (p 4) (p 5) ≤ t := by
      dsimp [t, o3_helly_t]
      linarith [hlo_le_hi, le_max_right (min (p 2) (p 3)) (min (p 4) (p 5))]
    have hlt : t < min (p 4) (p 5) := lt_min hp4 hp5
    linarith
  have h0_not1 : ¬ (M.d 0 1 < r 0 + r 1) := by linarith [hr_01]
  have h1d_lift : ∀ s2 s4 : ℝ, (s2 = 1 ∨ s2 = -1) → (s4 = 1 ∨ s4 = -1) →
      (let φ : Fin 6 → ℝ := ![r 0, -r 1, s2 * r 2, -s2 * r 3, s4 * r 4, -s4 * r 5]
       ∀ x y : Fin 6, x ≠ y →
        ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
           (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) → |φ x - φ y| ≤ M.d x y) →
      ∃ P : Fin 6 → ℝ × ℝ,
        M.d 0 1 ^ 2 ≤ ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 ∧
        M.d 2 3 ^ 2 ≤ ((P 2).1 - (P 3).1) ^ 2 + ((P 2).2 - (P 3).2) ^ 2 ∧
        M.d 4 5 ^ 2 ≤ ((P 4).1 - (P 5).1) ^ 2 + ((P 4).2 - (P 5).2) ^ 2 ∧
        (∀ x y : Fin 6, x ≠ y →
          ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
             (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) →
          ((P x).1 - (P y).1) ^ 2 + ((P x).2 - (P y).2) ^ 2 ≤ M.d x y ^ 2) := by
    intro s2 s4 hs2 hs4 hlip
    let φ : Fin 6 → ℝ := ![r 0, -r 1, s2 * r 2, -s2 * r 3, s4 * r 4, -s4 * r 5]
    refine ⟨fun u => (φ u, 0), ?_, ?_, ?_, ?_⟩
    · simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sq, zero_mul, add_zero]
      have h := hr_tri 0 1; nlinarith [hr_nn 0, hr_nn 1, fin6_nonneg M 0 1]
    · have h1 : (φ 2 - φ 3) ^ 2 = (r 2 + r 3) ^ 2 := by
        dsimp [φ]; rcases hs2 with rfl | rfl <;> ring
      simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at *
      rw [h1]; nlinarith [hr_tri 2 3, hr_nn 2, hr_nn 3, fin6_nonneg M 2 3]
    · have h1 : (φ 4 - φ 5) ^ 2 = (r 4 + r 5) ^ 2 := by
        dsimp [φ]; rcases hs4 with rfl | rfl <;> ring
      simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at *
      rw [h1]; nlinarith [hr_tri 4 5, hr_nn 4, hr_nn 5, fin6_nonneg M 4 5]
    · intro x y hne hnot
      have h := hlip x y hne hnot
      simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have hsq : (φ x - φ y) ^ 2 = |φ x - φ y| ^ 2 := (sq_abs _).symm
      rw [hsq]
      nlinarith [abs_nonneg (φ x - φ y), fin6_nonneg M x y]
  -- Helper: given a valid 3-cluster Soddy assignment `(c, e) ∈ {(2,3),(3,2)}`, `(u0, u1) ∈ {(4,5),(5,4)}`
  -- where all 9 cross-edges between `{0, u1}`, `{1, c}`, `{e, u0}` satisfy `r x + r y ≤ M.d x y`:
  let soddy_lift : ∀ c e u0 u1 : Fin 6,
      ((c = 2 ∧ e = 3 ∨ c = 3 ∧ e = 2) ∧ (u0 = 4 ∧ u1 = 5 ∨ u0 = 5 ∧ u1 = 4)) ∨
      ((c = 4 ∧ e = 5 ∨ c = 5 ∧ e = 4) ∧ (u0 = 2 ∧ u1 = 3 ∨ u0 = 3 ∧ u1 = 2)) →
      (∀ x ∈ ({0, u1} : Finset (Fin 6)), ∀ y ∈ ({1, c} : Finset (Fin 6)), x ≠ 0 ∨ y ≠ 1 → r x + r y ≤ M.d x y) →
      (∀ x ∈ ({1, c} : Finset (Fin 6)), ∀ y ∈ ({e, u0} : Finset (Fin 6)), x ≠ c ∨ y ≠ e → r x + r y ≤ M.d x y) →
      (∀ x ∈ ({e, u0} : Finset (Fin 6)), ∀ y ∈ ({0, u1} : Finset (Fin 6)), x ≠ u0 ∨ y ≠ u1 → r x + r y ≤ M.d x y) →
      ∃ P : Fin 6 → ℝ × ℝ,
        M.d 0 1 ^ 2 ≤ ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 ∧
        M.d 2 3 ^ 2 ≤ ((P 2).1 - (P 3).1) ^ 2 + ((P 2).2 - (P 3).2) ^ 2 ∧
        M.d 4 5 ^ 2 ≤ ((P 4).1 - (P 5).1) ^ 2 + ((P 4).2 - (P 5).2) ^ 2 ∧
        (∀ x y : Fin 6, x ≠ y →
          ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
             (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) →
          ((P x).1 - (P y).1) ^ 2 + ((P x).2 - (P y).2) ^ 2 ≤ M.d x y ^ 2) := by
    intro c e u0 u1 hcfg hAB hBC hCA
    obtain ⟨Q, hQ01, hQ23, hQ45, hQ05, hQ12, hQ34, hQAB, hQBC, hQCA⟩ :=
      o3_soddy (r 0) (r 1) (r c) (r e) (r u0) (r u1)
        (hr_nn 0) (hr_nn 1) (hr_nn c) (hr_nn e) (hr_nn u0) (hr_nn u1)
    let P : Fin 6 → ℝ × ℝ := fun x =>
      if x = 0 then Q 0
      else if x = 1 then Q 1
      else if x = c then Q 2
      else if x = e then Q 3
      else if x = u0 then Q 4
      else Q 5
    have hne_0c : (0 : Fin 6) ≠ c := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    have hne_1c : (1 : Fin 6) ≠ c := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    have hne_0e : (0 : Fin 6) ≠ e := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    have hne_1e : (1 : Fin 6) ≠ e := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    have hne_ce : c ≠ e := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    have hne_0u0 : (0 : Fin 6) ≠ u0 := by rcases hcfg with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hne_1u0 : (1 : Fin 6) ≠ u0 := by rcases hcfg with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hne_cu0 : c ≠ u0 := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hne_eu0 : e ≠ u0 := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hne_0u1 : (0 : Fin 6) ≠ u1 := by rcases hcfg with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hne_1u1 : (1 : Fin 6) ≠ u1 := by rcases hcfg with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hne_cu1 : c ≠ u1 := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hne_eu1 : e ≠ u1 := by rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hne_u01 : u0 ≠ u1 := by rcases hcfg with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
    have hP0 : P 0 = Q 0 := by simp [P]
    have hP1 : P 1 = Q 1 := by simp [P]
    have hPc : P c = Q 2 := by simp [P, hne_0c.symm, hne_1c.symm]
    have hPe : P e = Q 3 := by simp [P, hne_0e.symm, hne_1e.symm, hne_ce.symm]
    have hPu0 : P u0 = Q 4 := by simp [P, hne_0u0.symm, hne_1u0.symm, hne_cu0.symm, hne_eu0.symm]
    have hPu1 : P u1 = Q 5 := by simp [P, hne_0u1.symm, hne_1u1.symm, hne_cu1.symm, hne_eu1.symm, hne_u01.symm]
    have hsq_le : ∀ (a b : Fin 6) (sa sb : ℝ),
        ((P a).1 - (P b).1) ^ 2 + ((P a).2 - (P b).2) ^ 2 ≤ (sa - sb) ^ 2 →
        |sa - sb| ≤ M.d a b →
        ((P a).1 - (P b).1) ^ 2 + ((P a).2 - (P b).2) ^ 2 ≤ M.d a b ^ 2 := by
      intro a b sa sb h1 h2
      have h3 : (sa - sb) ^ 2 ≤ M.d a b ^ 2 := by
        rw [← sq_abs (sa - sb)]
        nlinarith [abs_nonneg (sa - sb), fin6_nonneg M a b]
      linarith
    have hsq_add_le : ∀ (a b : Fin 6),
        ((P a).1 - (P b).1) ^ 2 + ((P a).2 - (P b).2) ^ 2 ≤ (r a + r b) ^ 2 →
        r a + r b ≤ M.d a b →
        ((P a).1 - (P b).1) ^ 2 + ((P a).2 - (P b).2) ^ 2 ≤ M.d a b ^ 2 := by
      intro a b h1 h2
      have h3 : (r a + r b) ^ 2 ≤ M.d a b ^ 2 := by
        nlinarith [hr_nn a, hr_nn b, fin6_nonneg M a b]
      linarith
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · rw [hP0, hP1]; exact le_trans (by nlinarith [hr_tri 0 1, hr_nn 0, hr_nn 1, fin6_nonneg M 0 1]) hQ01
    · rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hPc, hPe]; exact le_trans (by nlinarith [hr_tri 2 3, hr_nn 2, hr_nn 3, fin6_nonneg M 2 3]) hQ23
      · rw [hPc, hPe, show ((Q 3).1 - (Q 2).1) ^ 2 + ((Q 3).2 - (Q 2).2) ^ 2 =
            ((Q 2).1 - (Q 3).1) ^ 2 + ((Q 2).2 - (Q 3).2) ^ 2 by ring]
        exact le_trans (by nlinarith [hr_tri 3 2, hr_nn 3, hr_nn 2, fin6_nonneg M 3 2, M.comm 2 3]) hQ23
      · rw [hPu0, hPu1]; exact le_trans (by nlinarith [hr_tri 2 3, hr_nn 2, hr_nn 3, fin6_nonneg M 2 3]) hQ45
      · rw [hPu0, hPu1, show ((Q 5).1 - (Q 4).1) ^ 2 + ((Q 5).2 - (Q 4).2) ^ 2 =
            ((Q 4).1 - (Q 5).1) ^ 2 + ((Q 4).2 - (Q 5).2) ^ 2 by ring]
        exact le_trans (by nlinarith [hr_tri 3 2, hr_nn 3, hr_nn 2, fin6_nonneg M 3 2, M.comm 2 3]) hQ45
    · have h_le45 : M.d 4 5 ^ 2 ≤ (r 4 + r 5) ^ 2 := by
        nlinarith [hr_tri 4 5, hr_nn 4, hr_nn 5, fin6_nonneg M 4 5]
      have h_le54 : M.d 4 5 ^ 2 ≤ (r 5 + r 4) ^ 2 := by rw [add_comm]; exact h_le45
      rcases hcfg with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · rw [hPu0, hPu1]; exact le_trans h_le45 hQ45
      · rw [hPu0, hPu1, show ((Q 5).1 - (Q 4).1) ^ 2 + ((Q 5).2 - (Q 4).2) ^ 2 =
            ((Q 4).1 - (Q 5).1) ^ 2 + ((Q 4).2 - (Q 5).2) ^ 2 by ring]
        exact le_trans h_le54 hQ45
      · rw [hPc, hPe]; exact le_trans h_le45 hQ23
      · rw [hPc, hPe, show ((Q 3).1 - (Q 2).1) ^ 2 + ((Q 3).2 - (Q 2).2) ^ 2 =
            ((Q 2).1 - (Q 3).1) ^ 2 + ((Q 2).2 - (Q 3).2) ^ 2 by ring]
        exact le_trans h_le54 hQ23
    · intro x y hne hnot
      -- Check all 12 cross-edges via fin_cases after matching c, e, u0, u1!
      have hc_0u1 : ((P 0).1 - (P u1).1) ^ 2 + ((P 0).2 - (P u1).2) ^ 2 ≤ M.d 0 u1 ^ 2 :=
        hsq_le 0 u1 (r 0) (r u1) (by rw [hP0, hPu1]; exact hQ05) (hr_lip 0 u1)
      have hc_1c : ((P 1).1 - (P c).1) ^ 2 + ((P 1).2 - (P c).2) ^ 2 ≤ M.d 1 c ^ 2 :=
        hsq_le 1 c (r 1) (r c) (by rw [hP1, hPc]; exact hQ12) (hr_lip 1 c)
      have hc_eu0 : ((P e).1 - (P u0).1) ^ 2 + ((P e).2 - (P u0).2) ^ 2 ≤ M.d e u0 ^ 2 :=
        hsq_le e u0 (r e) (r u0) (by rw [hPe, hPu0]; exact hQ34) (hr_lip e u0)
      have hc_0c : ((P 0).1 - (P c).1) ^ 2 + ((P 0).2 - (P c).2) ^ 2 ≤ M.d 0 c ^ 2 :=
        hsq_add_le 0 c (by rw [hP0, hPc]; simpa using hQAB 0 (by simp) 2 (by simp)) (hAB 0 (by simp) c (by simp) (Or.inr hne_1c.symm))
      have hc_u11 : ((P u1).1 - (P 1).1) ^ 2 + ((P u1).2 - (P 1).2) ^ 2 ≤ M.d u1 1 ^ 2 :=
        hsq_add_le u1 1 (by rw [hPu1, hP1]; simpa using hQAB 5 (by simp) 1 (by simp)) (hAB u1 (by simp) 1 (by simp) (Or.inl hne_0u1.symm))
      have hc_u1c : ((P u1).1 - (P c).1) ^ 2 + ((P u1).2 - (P c).2) ^ 2 ≤ M.d u1 c ^ 2 :=
        hsq_add_le u1 c (by rw [hPu1, hPc]; simpa using hQAB 5 (by simp) 2 (by simp)) (hAB u1 (by simp) c (by simp) (Or.inl hne_0u1.symm))
      have hc_1e : ((P 1).1 - (P e).1) ^ 2 + ((P 1).2 - (P e).2) ^ 2 ≤ M.d 1 e ^ 2 :=
        hsq_add_le 1 e (by rw [hP1, hPe]; simpa using hQBC 1 (by simp) 3 (by simp)) (hBC 1 (by simp) e (by simp) (Or.inl hne_1c))
      have hc_1u0 : ((P 1).1 - (P u0).1) ^ 2 + ((P 1).2 - (P u0).2) ^ 2 ≤ M.d 1 u0 ^ 2 :=
        hsq_add_le 1 u0 (by rw [hP1, hPu0]; simpa using hQBC 1 (by simp) 4 (by simp)) (hBC 1 (by simp) u0 (by simp) (Or.inl hne_1c))
      have hc_cu0 : ((P c).1 - (P u0).1) ^ 2 + ((P c).2 - (P u0).2) ^ 2 ≤ M.d c u0 ^ 2 :=
        hsq_add_le c u0 (by rw [hPc, hPu0]; simpa using hQBC 2 (by simp) 4 (by simp)) (hBC c (by simp) u0 (by simp) (Or.inr hne_eu0.symm))
      have hc_e0 : ((P e).1 - (P 0).1) ^ 2 + ((P e).2 - (P 0).2) ^ 2 ≤ M.d e 0 ^ 2 :=
        hsq_add_le e 0 (by rw [hPe, hP0]; simpa using hQCA 3 (by simp) 0 (by simp)) (hCA e (by simp) 0 (by simp) (Or.inl hne_eu0))
      have hc_eu1 : ((P e).1 - (P u1).1) ^ 2 + ((P e).2 - (P u1).2) ^ 2 ≤ M.d e u1 ^ 2 :=
        hsq_add_le e u1 (by rw [hPe, hPu1]; simpa using hQCA 3 (by simp) 5 (by simp)) (hCA e (by simp) u1 (by simp) (Or.inl hne_eu0))
      have hc_u00 : ((P u0).1 - (P 0).1) ^ 2 + ((P u0).2 - (P 0).2) ^ 2 ≤ M.d u0 0 ^ 2 :=
        hsq_add_le u0 0 (by rw [hPu0, hP0]; simpa using hQCA 4 (by simp) 0 (by simp)) (hCA u0 (by simp) 0 (by simp) (Or.inr hne_0u1))
      have huniv : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = c ∨ z = e ∨ z = u0 ∨ z = u1 := by
        intro z; rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> fin_cases z <;> simp
      have hswap : ∀ a b : Fin 6, ((P a).1 - (P b).1) ^ 2 + ((P a).2 - (P b).2) ^ 2 ≤ M.d a b ^ 2 →
          ((P b).1 - (P a).1) ^ 2 + ((P b).2 - (P a).2) ^ 2 ≤ M.d b a ^ 2 := by
        intro a b h; rw [M.comm b a, show ((P b).1 - (P a).1) ^ 2 + ((P b).2 - (P a).2) ^ 2 =
          ((P a).1 - (P b).1) ^ 2 + ((P a).2 - (P b).2) ^ 2 by ring]; exact h
      rcases huniv x with hxa | hxb | hxc | hxe | hxu0 | hxu1 <;>
        rcases huniv y with hya | hyb | hyc | hye | hyu0 | hyu1
      · rw [hxa, hya] at hne; exact absurd rfl hne
      · exfalso; apply hnot; left; exact ⟨hxa, hyb⟩
      · rw [hxa, hyc]; exact hc_0c
      · rw [hxa, hye]; exact hswap _ _ hc_e0
      · rw [hxa, hyu0]; exact hswap _ _ hc_u00
      · rw [hxa, hyu1]; exact hc_0u1
      · exfalso; apply hnot; right; left; exact ⟨hxb, hya⟩
      · rw [hxb, hyb] at hne; exact absurd rfl hne
      · rw [hxb, hyc]; exact hc_1c
      · rw [hxb, hye]; exact hc_1e
      · rw [hxb, hyu0]; exact hc_1u0
      · rw [hxb, hyu1]; exact hswap _ _ hc_u11
      · rw [hxc, hya]; exact hswap _ _ hc_0c
      · rw [hxc, hyb]; exact hswap _ _ hc_1c
      · rw [hxc, hyc] at hne; exact absurd rfl hne
      · exfalso; apply hnot; rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> simp [hxc, hye]
      · rw [hxc, hyu0]; exact hc_cu0
      · rw [hxc, hyu1]; exact hswap _ _ hc_u1c
      · rw [hxe, hya]; exact hc_e0
      · rw [hxe, hyb]; exact hswap _ _ hc_1e
      · exfalso; apply hnot; rcases hcfg with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> simp [hxe, hyc]
      · rw [hxe, hye] at hne; exact absurd rfl hne
      · rw [hxe, hyu0]; exact hc_eu0
      · rw [hxe, hyu1]; exact hc_eu1
      · rw [hxu0, hya]; exact hc_u00
      · rw [hxu0, hyb]; exact hswap _ _ hc_1u0
      · rw [hxu0, hyc]; exact hswap _ _ hc_cu0
      · rw [hxu0, hye]; exact hswap _ _ hc_eu0
      · rw [hxu0, hyu0] at hne; exact absurd rfl hne
      · exfalso; apply hnot; rcases hcfg with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [hxu0, hyu1]
      · rw [hxu1, hya]; exact hswap _ _ hc_0u1
      · rw [hxu1, hyb]; exact hc_u11
      · rw [hxu1, hyc]; exact hc_u1c
      · rw [hxu1, hye]; exact hswap _ _ hc_eu1
      · exfalso; apply hnot; rcases hcfg with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [hxu1, hyu0]
      · rw [hxu1, hyu1] at hne; exact absurd rfl hne
  have ht_eq : o3_helly_t M = t := rfl
  have h2_not3 : ¬ (M.d 2 3 < r 2 + r 3) := by
    have hlo23 : min (p 2) (p 3) ≤ t := by
      dsimp [t, o3_helly_t]; linarith [hlo_le_hi, le_max_left (min (p 2) (p 3)) (min (p 4) (p 5))]
    have hhi23 : t ≤ max (p 2) (p 3) := by
      dsimp [t, o3_helly_t]; linarith [hlo_le_hi, min_le_left (max (p 2) (p 3)) (max (p 4) (p 5))]
    have hr_le : r 2 + r 3 ≤ M.d 2 3 := by
      rcases le_total (p 2) (p 3) with h23 | h23
      · have hp2 : p 2 ≤ t := by rwa [min_eq_left h23] at hlo23
        have hp3 : t ≤ p 3 := by rwa [max_eq_right h23] at hhi23
        have hr2 : r 2 = M.d 2 1 - (M.d 0 1 - t) := by
          dsimp [r, o3_helly_r]; rw [ht_eq]; apply max_eq_right
          dsimp [p, o3_helly_p] at hp2; linarith [M.comm 0 2, M.comm 1 2]
        have hr3 : r 3 = M.d 3 0 - t := by
          dsimp [r, o3_helly_r]; rw [ht_eq]; apply max_eq_left
          dsimp [p, o3_helly_p] at hp3; linarith [M.comm 0 3, M.comm 1 3]
        rw [hr2, hr3]
        have hmx := le_trans (le_max_right (M.d 0 2 + M.d 1 3) (M.d 0 3 + M.d 1 2)) h01
        linarith [M.comm 0 3, M.comm 1 2]
      · have hp3 : p 3 ≤ t := by rwa [min_eq_right h23] at hlo23
        have hp2 : t ≤ p 2 := by rwa [max_eq_left h23] at hhi23
        have hr2 : r 2 = M.d 2 0 - t := by
          dsimp [r, o3_helly_r]; rw [ht_eq]; apply max_eq_left
          dsimp [p, o3_helly_p] at hp2; linarith [M.comm 0 2, M.comm 1 2]
        have hr3 : r 3 = M.d 3 1 - (M.d 0 1 - t) := by
          dsimp [r, o3_helly_r]; rw [ht_eq]; apply max_eq_right
          dsimp [p, o3_helly_p] at hp3; linarith [M.comm 0 3, M.comm 1 3]
        rw [hr2, hr3]
        have hmx := le_trans (le_max_left (M.d 0 2 + M.d 1 3) (M.d 0 3 + M.d 1 2)) h01
        linarith [M.comm 0 2, M.comm 1 3]
    linarith
  have h4_not5 : ¬ (M.d 4 5 < r 4 + r 5) := by
    have hlo45 : min (p 4) (p 5) ≤ t := by
      dsimp [t, o3_helly_t]; linarith [hlo_le_hi, le_max_right (min (p 2) (p 3)) (min (p 4) (p 5))]
    have hhi45 : t ≤ max (p 4) (p 5) := by
      dsimp [t, o3_helly_t]; linarith [hlo_le_hi, min_le_right (max (p 2) (p 3)) (max (p 4) (p 5))]
    have hr_le : r 4 + r 5 ≤ M.d 4 5 := by
      rcases le_total (p 4) (p 5) with h45 | h45
      · have hp4 : p 4 ≤ t := by rwa [min_eq_left h45] at hlo45
        have hp5 : t ≤ p 5 := by rwa [max_eq_right h45] at hhi45
        have hr4 : r 4 = M.d 4 1 - (M.d 0 1 - t) := by
          dsimp [r, o3_helly_r]; rw [ht_eq]; apply max_eq_right
          dsimp [p, o3_helly_p] at hp4; linarith [M.comm 0 4, M.comm 1 4]
        have hr5 : r 5 = M.d 5 0 - t := by
          dsimp [r, o3_helly_r]; rw [ht_eq]; apply max_eq_left
          dsimp [p, o3_helly_p] at hp5; linarith [M.comm 0 5, M.comm 1 5]
        rw [hr4, hr5]
        have hmx := le_trans (le_max_right (M.d 0 4 + M.d 1 5) (M.d 0 5 + M.d 1 4)) h02
        linarith [M.comm 0 5, M.comm 1 4]
      · have hp5 : p 5 ≤ t := by rwa [min_eq_right h45] at hlo45
        have hp4 : t ≤ p 4 := by rwa [max_eq_left h45] at hhi45
        have hr4 : r 4 = M.d 4 0 - t := by
          dsimp [r, o3_helly_r]; rw [ht_eq]; apply max_eq_left
          dsimp [p, o3_helly_p] at hp4; linarith [M.comm 0 4, M.comm 1 4]
        have hr5 : r 5 = M.d 5 1 - (M.d 0 1 - t) := by
          dsimp [r, o3_helly_r]; rw [ht_eq]; apply max_eq_right
          dsimp [p, o3_helly_p] at hp5; linarith [M.comm 0 5, M.comm 1 5]
        rw [hr4, hr5]
        have hmx := le_trans (le_max_left (M.d 0 4 + M.d 1 5) (M.d 0 5 + M.d 1 4)) h02
        linarith [M.comm 0 4, M.comm 1 5]
    linarith
  let sb : Fin 6 → Fin 6 → Prop := fun x y => M.d x y < r x + r y
  have hsb_symm : ∀ x y, sb x y → sb y x := fun x y h => by dsimp [sb] at *; rw [M.comm y x, add_comm]; exact h
  have hcomb := o3_all_intersect_comb sb hsb_symm hr_trans h0_not1 h2_not3 h4_not5 h0_23 h1_23 h0_45 h1_45
  have nsb_le : ∀ x y, ¬ sb x y → r x + r y ≤ M.d x y := fun x y h => not_lt.mp h
  have h1d_check : ∀ (s2 s4 : ℝ) (i2 j2 i4 j4 : Fin 6),
      (s2 = 1 ∧ i2 = 2 ∧ j2 = 3 ∨ s2 = -1 ∧ i2 = 3 ∧ j2 = 2) →
      (s4 = 1 ∧ i4 = 4 ∧ j4 = 5 ∨ s4 = -1 ∧ i4 = 5 ∧ j4 = 4) →
      ¬ sb 0 j2 → ¬ sb 0 j4 → ¬ sb i2 1 → ¬ sb i2 j4 → ¬ sb i4 1 → ¬ sb i4 j2 →
      ∃ P : Fin 6 → ℝ × ℝ,
        M.d 0 1 ^ 2 ≤ ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 ∧
        M.d 2 3 ^ 2 ≤ ((P 2).1 - (P 3).1) ^ 2 + ((P 2).2 - (P 3).2) ^ 2 ∧
        M.d 4 5 ^ 2 ≤ ((P 4).1 - (P 5).1) ^ 2 + ((P 4).2 - (P 5).2) ^ 2 ∧
        (∀ x y : Fin 6, x ≠ y →
          ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
             (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) →
          ((P x).1 - (P y).1) ^ 2 + ((P x).2 - (P y).2) ^ 2 ≤ M.d x y ^ 2) := by
    intro s2 s4 i2 j2 i4 j4 hs2 hs4 hA hB hC hD hE hF
    have hs2' : s2 = 1 ∨ s2 = -1 := by rcases hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [left; right] <;> rfl
    have hs4' : s4 = 1 ∨ s4 = -1 := by rcases hs4 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [left; right] <;> rfl
    exact h1d_lift s2 s4 hs2' hs4'
      (o3_1d_check_aux M r sb hsb_symm hr_nn hr_lip nsb_le s2 s4 i2 j2 i4 j4 hs2 hs4 hA hB hC hD hE hF)
  rcases hcomb with ⟨hA, hB, hC, hD, hE, hF⟩ | ⟨hA, hB, hC, hD, hE, hF⟩ | ⟨hA, hB, hC, hD, hE, hF⟩ | ⟨hA, hB, hC, hD, hE, hF⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact h1d_check 1 1 2 3 4 5 (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) hA hB hC hD hE hF
  · exact h1d_check 1 (-1) 2 3 5 4 (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩) hA hB hC hD hE hF
  · exact h1d_check (-1) 1 3 2 4 5 (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) hA hB hC hD hE hF
  · exact h1d_check (-1) (-1) 3 2 5 4 (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩) hA hB hC hD hE hF
  · refine soddy_lift 2 3 4 5 (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩) ?_ ?_ ?_
    all_goals
      intro x hx y hy hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne') | exact nsb_le _ _ h1 | exact nsb_le _ _ h2 | exact nsb_le _ _ h3 | exact nsb_le _ _ h4 |
        exact nsb_le _ _ h5 | exact nsb_le _ _ h6 | exact nsb_le _ _ h7 | exact nsb_le _ _ h8 | exact nsb_le _ _ h9 |
        exact nsb_le _ _ (fun z => h1 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h2 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h3 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h4 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h5 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h6 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h7 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h8 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h9 (hsb_symm _ _ z))
  · refine soddy_lift 2 3 5 4 (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩) ?_ ?_ ?_
    all_goals
      intro x hx y hy hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne') | exact nsb_le _ _ h1 | exact nsb_le _ _ h2 | exact nsb_le _ _ h3 | exact nsb_le _ _ h4 |
        exact nsb_le _ _ h5 | exact nsb_le _ _ h6 | exact nsb_le _ _ h7 | exact nsb_le _ _ h8 | exact nsb_le _ _ h9 |
        exact nsb_le _ _ (fun z => h1 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h2 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h3 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h4 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h5 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h6 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h7 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h8 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h9 (hsb_symm _ _ z))
  · refine soddy_lift 3 2 4 5 (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩) ?_ ?_ ?_
    all_goals
      intro x hx y hy hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne') | exact nsb_le _ _ h1 | exact nsb_le _ _ h2 | exact nsb_le _ _ h3 | exact nsb_le _ _ h4 |
        exact nsb_le _ _ h5 | exact nsb_le _ _ h6 | exact nsb_le _ _ h7 | exact nsb_le _ _ h8 | exact nsb_le _ _ h9 |
        exact nsb_le _ _ (fun z => h1 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h2 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h3 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h4 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h5 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h6 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h7 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h8 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h9 (hsb_symm _ _ z))
  · refine soddy_lift 3 2 5 4 (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩) ?_ ?_ ?_
    all_goals
      intro x hx y hy hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne') | exact nsb_le _ _ h1 | exact nsb_le _ _ h2 | exact nsb_le _ _ h3 | exact nsb_le _ _ h4 |
        exact nsb_le _ _ h5 | exact nsb_le _ _ h6 | exact nsb_le _ _ h7 | exact nsb_le _ _ h8 | exact nsb_le _ _ h9 |
        exact nsb_le _ _ (fun z => h1 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h2 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h3 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h4 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h5 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h6 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h7 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h8 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h9 (hsb_symm _ _ z))
  · refine soddy_lift 5 4 2 3 (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩) ?_ ?_ ?_
    all_goals
      intro x hx y hy hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne') | exact nsb_le _ _ h1 | exact nsb_le _ _ h2 | exact nsb_le _ _ h3 | exact nsb_le _ _ h4 |
        exact nsb_le _ _ h5 | exact nsb_le _ _ h6 | exact nsb_le _ _ h7 | exact nsb_le _ _ h8 | exact nsb_le _ _ h9 |
        exact nsb_le _ _ (fun z => h1 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h2 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h3 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h4 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h5 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h6 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h7 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h8 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h9 (hsb_symm _ _ z))
  · refine soddy_lift 4 5 2 3 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩) ?_ ?_ ?_
    all_goals
      intro x hx y hy hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne') | exact nsb_le _ _ h1 | exact nsb_le _ _ h2 | exact nsb_le _ _ h3 | exact nsb_le _ _ h4 |
        exact nsb_le _ _ h5 | exact nsb_le _ _ h6 | exact nsb_le _ _ h7 | exact nsb_le _ _ h8 | exact nsb_le _ _ h9 |
        exact nsb_le _ _ (fun z => h1 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h2 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h3 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h4 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h5 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h6 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h7 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h8 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h9 (hsb_symm _ _ z))
  · refine soddy_lift 5 4 3 2 (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩) ?_ ?_ ?_
    all_goals
      intro x hx y hy hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne') | exact nsb_le _ _ h1 | exact nsb_le _ _ h2 | exact nsb_le _ _ h3 | exact nsb_le _ _ h4 |
        exact nsb_le _ _ h5 | exact nsb_le _ _ h6 | exact nsb_le _ _ h7 | exact nsb_le _ _ h8 | exact nsb_le _ _ h9 |
        exact nsb_le _ _ (fun z => h1 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h2 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h3 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h4 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h5 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h6 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h7 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h8 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h9 (hsb_symm _ _ z))
  · refine soddy_lift 4 5 3 2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩) ?_ ?_ ?_
    all_goals
      intro x hx y hy hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne') | exact nsb_le _ _ h1 | exact nsb_le _ _ h2 | exact nsb_le _ _ h3 | exact nsb_le _ _ h4 |
        exact nsb_le _ _ h5 | exact nsb_le _ _ h6 | exact nsb_le _ _ h7 | exact nsb_le _ _ h8 | exact nsb_le _ _ h9 |
        exact nsb_le _ _ (fun z => h1 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h2 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h3 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h4 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h5 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h6 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h7 (hsb_symm _ _ z)) | exact nsb_le _ _ (fun z => h8 (hsb_symm _ _ z)) |
        exact nsb_le _ _ (fun z => h9 (hsb_symm _ _ z))

private lemma fin6_o3_realize (M : Fin6ZeroHyp) :
    ∃ P : Fin 6 → ℝ × ℝ,
      M.d 0 1 ^ 2 ≤ ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 ∧
      M.d 2 3 ^ 2 ≤ ((P 2).1 - (P 3).1) ^ 2 + ((P 2).2 - (P 3).2) ^ 2 ∧
      M.d 4 5 ^ 2 ≤ ((P 4).1 - (P 5).1) ^ 2 + ((P 4).2 - (P 5).2) ^ 2 ∧
      (∀ x y : Fin 6, x ≠ y →
        ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
           (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) →
        ((P x).1 - (P y).1) ^ 2 + ((P x).2 - (P y).2) ^ 2 ≤ M.d x y ^ 2) := by
  have lift1d : ∀ φ : Fin 6 → ℝ,
      M.d 0 1 ≤ |φ 0 - φ 1| → M.d 2 3 ≤ |φ 2 - φ 3| → M.d 4 5 ≤ |φ 4 - φ 5| →
      (∀ x y : Fin 6, x ≠ y →
        ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
           (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) → |φ x - φ y| ≤ M.d x y) →
      ∃ P : Fin 6 → ℝ × ℝ,
        M.d 0 1 ^ 2 ≤ ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 ∧
        M.d 2 3 ^ 2 ≤ ((P 2).1 - (P 3).1) ^ 2 + ((P 2).2 - (P 3).2) ^ 2 ∧
        M.d 4 5 ^ 2 ≤ ((P 4).1 - (P 5).1) ^ 2 + ((P 4).2 - (P 5).2) ^ 2 ∧
        (∀ x y : Fin 6, x ≠ y →
          ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
             (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) →
          ((P x).1 - (P y).1) ^ 2 + ((P x).2 - (P y).2) ^ 2 ≤ M.d x y ^ 2) := by
    intro φ h01 h23 h45 hlip
    refine ⟨fun x => (φ x, 0), ?_, ?_, ?_, ?_⟩
    · simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [← sq_abs (φ 0 - φ 1)]; nlinarith [fin6_nonneg M 0 1, abs_nonneg (φ 0 - φ 1)]
    · simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [← sq_abs (φ 2 - φ 3)]; nlinarith [fin6_nonneg M 2 3, abs_nonneg (φ 2 - φ 3)]
    · simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [← sq_abs (φ 4 - φ 5)]; nlinarith [fin6_nonneg M 4 5, abs_nonneg (φ 4 - φ 5)]
    · intro x y hne hnot
      simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [← sq_abs (φ x - φ y)]
      have h := hlip x y hne hnot
      nlinarith [fin6_nonneg M x y, abs_nonneg (φ x - φ y)]
  by_cases h01 : M.d 0 1 + M.d 2 3 < max (M.d 0 2 + M.d 1 3) (M.d 0 3 + M.d 1 2)
  · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint M 0 1 2 3 4 5
      (fun x => by fin_cases x <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h01
    exact lift1d φ h1 h2 h3 h4
  · by_cases h02 : M.d 0 1 + M.d 4 5 < max (M.d 0 4 + M.d 1 5) (M.d 0 5 + M.d 1 4)
    · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint M 0 1 4 5 2 3
        (fun x => by fin_cases x <;> simp)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h02
      exact lift1d φ h1 h3 h2 (fun x y hne hnot => h4 x y hne (fun h => hnot (by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)))
    · by_cases h12 : M.d 2 3 + M.d 4 5 < max (M.d 2 4 + M.d 3 5) (M.d 2 5 + M.d 3 4)
      · obtain ⟨φ, h1, h2, h3, h4⟩ := o3_1d_disjoint M 2 3 4 5 0 1
          (fun x => by fin_cases x <;> simp)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) h12
        exact lift1d φ h3 h1 h2 (fun x y hne hnot => h4 x y hne (fun h => hnot (by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)))
      · exact o3_all_intersect M (le_of_not_gt h01) (le_of_not_gt h02) (le_of_not_gt h12)

/-- Class (E): `octahedron 3` satisfies `MeetsComparison` for every `0`-hyperbolic space `X`. -/
theorem meetsComparison_of_octahedron3 {X : Type*} [PseudoMetricSpace X]
    (hX : IsZeroHyperbolic X) : MeetsComparison (octahedron 3) X := by
  intro f
  let idx : Fin 3 × Fin 2 → Fin 6 := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
  let inv : Fin 6 → Fin 3 × Fin 2 := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  have hinv : ∀ p, inv (idx p) = p := fun p => by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    ext <;> simp [idx, inv] <;> omega
  have hidx : ∀ k, idx (inv k) = k := fun k => by
    rcases k with ⟨k, hk⟩
    ext; simp [idx, inv]; omega
  let M : Fin6ZeroHyp :=
    { d := fun x y => dist (f (inv x)) (f (inv y))
      self := fun _ => dist_self _
      comm := fun _ _ => dist_comm _ _
      tri := fun _ _ _ => dist_triangle _ _ _
      hyp := fun _ _ _ _ => hX _ _ _ _ }
  obtain ⟨P, hP01, hP23, hP45, hPedge⟩ := fin6_o3_realize M
  refine meetsComparison_of_prod2 (fun p => P (idx p)) ?_ ?_
  · intro u v huv
    have hne : idx u ≠ idx v := fun h => huv (congrArg Prod.fst (by rw [← hinv u, ← hinv v, h]))
    have hnot : ¬ ((idx u = 0 ∧ idx v = 1) ∨ (idx u = 1 ∧ idx v = 0) ∨
        (idx u = 2 ∧ idx v = 3) ∨ (idx u = 3 ∧ idx v = 2) ∨
        (idx u = 4 ∧ idx v = 5) ∨ (idx u = 5 ∧ idx v = 4)) := by
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
        (try exact absurd rfl huv) <;> simp [idx]
    have h := hPedge (idx u) (idx v) hne hnot
    simpa [M, hinv] using h
  · intro u v hne hnon
    have h1 : u.1 = v.1 := by simpa [octahedron] using hnon
    have h2 : u.2 ≠ v.2 := fun h => hne (Prod.ext h1 h)
    have hcases : (idx u = 0 ∧ idx v = 1) ∨ (idx u = 1 ∧ idx v = 0) ∨
        (idx u = 2 ∧ idx v = 3) ∨ (idx u = 3 ∧ idx v = 2) ∨
        (idx u = 4 ∧ idx v = 5) ∨ (idx u = 5 ∧ idx v = 4) := by
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
        simp [idx] at h1 h2 ⊢
    have hswap : ∀ a b : Fin 6, M.d a b ^ 2 ≤ ((P a).1 - (P b).1) ^ 2 + ((P a).2 - (P b).2) ^ 2 →
        M.d b a ^ 2 ≤ ((P b).1 - (P a).1) ^ 2 + ((P b).2 - (P a).2) ^ 2 := by
      intro a b h; rw [M.comm b a, show ((P b).1 - (P a).1) ^ 2 + ((P b).2 - (P a).2) ^ 2 =
        ((P a).1 - (P b).1) ^ 2 + ((P a).2 - (P b).2) ^ 2 by ring]; exact h
    rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simpa [M, hu, hv, show inv 0 = u from by rw [← hu, hinv], show inv 1 = v from by rw [← hv, hinv]] using hP01
    · simpa [M, hu, hv, show inv 1 = u from by rw [← hu, hinv], show inv 0 = v from by rw [← hv, hinv]] using hswap 0 1 hP01
    · simpa [M, hu, hv, show inv 2 = u from by rw [← hu, hinv], show inv 3 = v from by rw [← hv, hinv]] using hP23
    · simpa [M, hu, hv, show inv 3 = u from by rw [← hu, hinv], show inv 2 = v from by rw [← hv, hinv]] using hswap 2 3 hP23
    · simpa [M, hu, hv, show inv 4 = u from by rw [← hu, hinv], show inv 5 = v from by rw [← hv, hinv]] using hP45
    · simpa [M, hu, hv, show inv 5 = u from by rw [← hu, hinv], show inv 4 = v from by rw [← hv, hinv]] using hswap 4 5 hP45

/-- Class (E): Every `IsOctahedron3 Γ` satisfies `MeetsComparison Γ X` for every `0`-hyperbolic `X`. -/
theorem meetsComparison_of_isOctahedron3 {V : Type*} {Γ : SimpleGraph V}
    (hE : IsOctahedron3 Γ) {X : Type*} [PseudoMetricSpace X] (hX : IsZeroHyperbolic X) :
    MeetsComparison Γ X := by
  obtain ⟨e⟩ := hE
  exact meetsComparison_iso e (meetsComparison_of_octahedron3 hX)

end ClassE_Octahedron3
