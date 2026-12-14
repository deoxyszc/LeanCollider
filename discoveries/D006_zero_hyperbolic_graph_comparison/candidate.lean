import HelperBase
import HelperGraph
import HelperGraphClass
import HelperGraphC4
import HelperGraphChordal
import HelperGeom
import HelperGeomE
import HelperCycleTripod
import HelperCycleStrict
import HelperCycleFlatten
import Mathlib.Tactic

/-!
# Complete Classification of Graph Comparisons for 0-Hyperbolic Spaces

Main results:
1. `complete_five_way_equivalence`: For every finite nonempty connected simple graph `Γ`,
   the following five conditions are pairwise equivalent:
   - (ZeroHypComp) Every `0`-hyperbolic pseudometric space meets `Γ`-comparison;
   - (L2ProdComp) Every finite `ℓ₂`-product of `0`-hyperbolic spaces meets `Γ`-comparison;
   - (TripodComp) `UnitTripod` meets `Γ`-comparison;
   - (NoT3Minor) `¬ HasFusionMinor tripodGraph Γ`;
   - (FiveClasses) `Γ` belongs to one of the five explicit classes (A) trivial multipaths,
     (B) cycles `C_n` (`n ≥ 4`), (C) `K_m ∨ C_4` (`m ≥ 1`), (D) `\overline{K_2 ⊔ K_{1,m}}`
     (`m ≥ 2`), or (E) the octahedron `O_3`.
2. `zeroHyperbolic_iff_kmJoinC4_1D`: `IsZeroHyperbolic X ↔ ∀ m, MeetsComparison1D (kmJoinC4 m) X`.
3. `octahedron_sharp_threshold`: `O_3` holds on all `0`-hyperbolic spaces and their `ℓ₂`-products,
   while `K_1 ∨ O_3` and `O_k` (`k ≥ 4`) fail `UnitTripod`-comparison and contain `T_3`-minors.
-/

section ClassB_ZeroHyperbolic

local instance : Sub (ℝ × ℝ) := ⟨fun a b => (a.1 - b.1, a.2 - b.2)⟩
local instance : Neg (ℝ × ℝ) := ⟨fun a => (-a.1, -a.2)⟩
local instance : Zero (ℝ × ℝ) := ⟨(0, 0)⟩

private noncomputable def pdist2 (u v : ℝ × ℝ) : ℝ :=
  Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2)

private lemma pdist2_nonneg (u v : ℝ × ℝ) : 0 ≤ pdist2 u v :=
  Real.sqrt_nonneg _

private lemma pdist2_self (u : ℝ × ℝ) : pdist2 u u = 0 := by
  simp [pdist2]

private lemma pdist2_comm (u v : ℝ × ℝ) : pdist2 u v = pdist2 v u := by
  simp only [pdist2]; congr 1; ring

private lemma sq_pdist2 (u v : ℝ × ℝ) : pdist2 u v ^ 2 = (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma pdist2_triangle (u v w : ℝ × ℝ) : pdist2 u w ≤ pdist2 u v + pdist2 v w := by
  have hsq : ((u.1 - w.1) ^ 2 + (u.2 - w.2) ^ 2) ≤ (pdist2 u v + pdist2 v w) ^ 2 := by
    have h1 := sq_pdist2 u v
    have h2 := sq_pdist2 v w
    have hcs : (u.1 - v.1) * (v.1 - w.1) + (u.2 - v.2) * (v.2 - w.2) ≤ pdist2 u v * pdist2 v w := by
      have hpos : 0 ≤ pdist2 u v * pdist2 v w := mul_nonneg (pdist2_nonneg _ _) (pdist2_nonneg _ _)
      nlinarith [sq_nonneg ((u.1 - v.1) * (v.2 - w.2) - (u.2 - v.2) * (v.1 - w.1)),
        sq_nonneg (pdist2 u v * pdist2 v w - ((u.1 - v.1) * (v.1 - w.1) + (u.2 - v.2) * (v.2 - w.2)))]
    nlinarith [show (u.1 - w.1) ^ 2 + (u.2 - w.2) ^ 2 =
      ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) + ((v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2) +
      2 * ((u.1 - v.1) * (v.1 - w.1) + (u.2 - v.2) * (v.2 - w.2)) by ring]
  exact Real.sqrt_le_iff.mpr ⟨by linarith [pdist2_nonneg u v, pdist2_nonneg v w], hsq⟩

private def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private def IsConvexPoly {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → cross2 (P j - P i) (P k - P i) ≤ 0

private lemma isConvexPoly_rigid {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : IsConvexPoly P)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (t : ℝ × ℝ) :
    IsConvexPoly (fun i => (c * (P i).1 - s * (P i).2 + t.1, s * (P i).1 + c * (P i).2 + t.2)) := by
  intro i j k hij hjk
  have h := hP i j k hij hjk
  dsimp [cross2] at h ⊢
  have hid : (c * (P j).1 - s * (P j).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) *
      (s * (P k).1 + c * (P k).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) -
      (s * (P j).1 + c * (P j).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) *
      (c * (P k).1 - s * (P k).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) =
      (c ^ 2 + s ^ 2) * (((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P i).1)) := by ring
  rw [hid, hcs, one_mul]; exact h

private lemma pdist2_rigid {a b : ℝ × ℝ} (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (t : ℝ × ℝ) :
    pdist2 (c * a.1 - s * a.2 + t.1, s * a.1 + c * a.2 + t.2)
      (c * b.1 - s * b.2 + t.1, s * b.1 + c * b.2 + t.2) = pdist2 a b := by
  dsimp [pdist2]
  congr 1
  have hid : (c * a.1 - s * a.2 + t.1 - (c * b.1 - s * b.2 + t.1)) ^ 2 +
      (s * a.1 + c * a.2 + t.2 - (s * b.1 + c * b.2 + t.2)) ^ 2 =
      (c ^ 2 + s ^ 2) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by ring
  rw [hid, hcs, one_mul]

/-- Place a triangle in `ℝ × ℝ` with `P 0 = (0, 0)`, `P 2 = (L, 0)`, `P 1` in `y ≥ 0`
and exact edge lengths `a, b, L`. -/
private lemma exists_triangle_upper {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (h1 : L ≤ a + b) (h2 : a ≤ L + b) (h3 : b ≤ L + a) :
    ∃ x y : ℝ, 0 ≤ y ∧ pdist2 (0, 0) (x, y) = a ∧ pdist2 (L, 0) (x, y) = b := by
  by_cases hL0 : L = 0
  · subst hL0
    have hab : a = b := by linarith
    subst hab
    refine ⟨0, a, ha, ?_, ?_⟩ <;> simp [pdist2, Real.sqrt_sq ha]
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    let x := (a ^ 2 + L ^ 2 - b ^ 2) / (2 * L)
    have hx_le : x ^ 2 ≤ a ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hfac : (2 * L) ^ 2 * a ^ 2 - (a ^ 2 + L ^ 2 - b ^ 2) ^ 2 =
          (a + b + L) * (a + b - L) * (L + a - b) * (L + b - a) := by ring
      have hprod : 0 ≤ (a + b + L) * (a + b - L) * (L + a - b) * (L + b - a) := by
        refine mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
      linarith
    let y := Real.sqrt (a ^ 2 - x ^ 2)
    refine ⟨x, y, Real.sqrt_nonneg _, ?_, ?_⟩
    · simp only [pdist2, zero_sub, neg_sq]
      rw [show x ^ 2 + y ^ 2 = a ^ 2 by dsimp [y]; rw [Real.sq_sqrt (by linarith)]; ring]
      exact Real.sqrt_sq ha
    · simp only [pdist2, zero_sub, neg_sq]
      have hsq : (L - x) ^ 2 + y ^ 2 = b ^ 2 := by
        dsimp [y]; rw [Real.sq_sqrt (by linarith)]
        have hxl : x * (2 * L) = a ^ 2 + L ^ 2 - b ^ 2 := by dsimp [x]; field_simp
        nlinarith
      rw [hsq]; exact Real.sqrt_sq hb

/-- For a `0`-hyperbolic metric `d`, any `Q` and `C` with `pdist2 Q (0,0) ≥ d(j, 0)`,
`pdist2 Q (L,0) ≥ d(j, n-2)`, `pdist2 C (0,0) = d(0, n-1)`, `pdist2 C (L,0) = d(n-2, n-1)`,
and `L ≤ d(0, n-2)` satisfy `pdist2 Q (t,0) + pdist2 (t,0) C ≥ d(j, n-1)` for all `t ∈ [0, L]`. -/
private lemma glued_segment_ge {X : Type*} [PseudoMetricSpace X] (hX : IsZeroHyperbolic X)
    {x0 xj xnm2 xnm1 : X} {L : ℝ} (hL : L ≤ dist x0 xnm2)
    {Q C : ℝ × ℝ}
    (hQ0 : dist xj x0 ≤ pdist2 Q (0, 0))
    (hQL : dist xj xnm2 ≤ pdist2 Q (L, 0))
    (hC0 : dist x0 xnm1 ≤ pdist2 (0, 0) C)
    (hCL : dist xnm2 xnm1 ≤ pdist2 (L, 0) C)
    {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ L) :
    dist xj xnm1 ≤ pdist2 Q (t, 0) + pdist2 (t, 0) C := by
  have ht_left : pdist2 (0, 0) (t, 0) = t := by simp [pdist2, Real.sqrt_sq ht0]
  have ht_right : pdist2 (t, 0) (L, 0) = L - t := by
    simp only [pdist2, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [show (t - L) ^ 2 = (L - t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have htri1 := pdist2_triangle Q (t, 0) (0, 0)
  have htri2 := pdist2_triangle (L, 0) (t, 0) C
  have htri3 := pdist2_triangle Q (t, 0) (L, 0)
  have htri4 := pdist2_triangle (0, 0) (t, 0) C
  rw [pdist2_comm (t, 0) (0, 0), ht_left] at htri1
  rw [ht_left] at htri4
  rw [pdist2_comm (L, 0) (t, 0), ht_right] at htri2
  rw [ht_right] at htri3
  have hs1 : dist xj x0 + dist xnm2 xnm1 ≤ pdist2 Q (t, 0) + pdist2 (t, 0) C + dist x0 xnm2 := by
    linarith
  have hs2 : dist xj xnm2 + dist x0 xnm1 ≤ pdist2 Q (t, 0) + pdist2 (t, 0) C + dist x0 xnm2 := by
    linarith
  have h4 := hX xj xnm1 x0 xnm2
  rw [le_max_iff] at h4
  rcases h4 with h | h
  · linarith [dist_comm xnm1 xnm2]
  · linarith [dist_comm xnm1 x0]

private lemma crossing_segment_eq {Q C : ℝ × ℝ} {L : ℝ} (hL : 0 ≤ L) (hQ : 0 ≤ Q.2) (hC : C.2 ≤ 0)
    (hleft : 0 ≤ cross2 (0 - Q) (C - Q))
    (hright : cross2 ((L, 0) - Q) (C - Q) ≤ 0)
    (hnon_same : ¬ (Q.2 = 0 ∧ C.2 = 0 ∧ ((Q.1 < 0 ∧ C.1 < 0) ∨ (L < Q.1 ∧ L < C.1)))) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧ pdist2 Q C = pdist2 Q (t, 0) + pdist2 (t, 0) C := by
  by_cases hQC : Q.2 - C.2 = 0
  · have hQ0 : Q.2 = 0 := by linarith
    have hC0 : C.2 = 0 := by linarith
    by_cases hQ_in : 0 ≤ Q.1 ∧ Q.1 ≤ L
    · refine ⟨Q.1, hQ_in.1, hQ_in.2, ?_⟩
      have hQQ : (Q.1, (0 : ℝ)) = Q := Prod.ext rfl hQ0.symm
      rw [hQQ, pdist2_self, zero_add]
    · by_cases hC_in : 0 ≤ C.1 ∧ C.1 ≤ L
      · refine ⟨C.1, hC_in.1, hC_in.2, ?_⟩
        have hCC : (C.1, (0 : ℝ)) = C := Prod.ext rfl hC0.symm
        rw [hCC, pdist2_self, add_zero]
      · by_cases h0_bet : (Q.1 ≤ 0 ∧ 0 ≤ C.1) ∨ (C.1 ≤ 0 ∧ 0 ≤ Q.1)
        · refine ⟨0, le_rfl, hL, ?_⟩
          simp only [pdist2, hQ0, hC0, sub_zero, zero_sub, neg_sq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          rcases h0_bet with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [show (Q.1 - C.1) ^ 2 = (C.1 - Q.1) ^ 2 by ring, Real.sqrt_sq (by linarith),
              show Q.1 ^ 2 = (-Q.1) ^ 2 by ring, Real.sqrt_sq (by linarith), Real.sqrt_sq h2]; ring
          · rw [Real.sqrt_sq (by linarith), Real.sqrt_sq h2,
              show C.1 ^ 2 = (-C.1) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
        · exfalso; apply hnon_same; refine ⟨hQ0, hC0, ?_⟩
          have h1 : 0 ≤ Q.1 ∨ Q.1 < 0 := le_or_gt 0 Q.1
          have h2 : 0 ≤ C.1 ∨ C.1 < 0 := le_or_gt 0 C.1
          have h3 : Q.1 ≤ L ∨ L < Q.1 := le_or_gt Q.1 L
          have h4 : C.1 ≤ L ∨ L < C.1 := le_or_gt C.1 L
          rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
          · exact (hQ_in ⟨h1, h3⟩).elim
          · rcases h2 with h2 | h2
            · rcases h4 with h4 | h4
              · exact (hC_in ⟨h2, h4⟩).elim
              · exact Or.inr ⟨h3, h4⟩
            · exact (h0_bet (Or.inr ⟨le_of_lt h2, h1⟩)).elim
          · rcases h2 with h2 | h2
            · exact (h0_bet (Or.inl ⟨le_of_lt h1, h2⟩)).elim
            · exact Or.inl ⟨h1, h2⟩
          · rcases h2 with h2 | h2
            · exact (h0_bet (Or.inl ⟨le_of_lt h1, h2⟩)).elim
            · exact Or.inl ⟨h1, h2⟩
  · have hpos : 0 < Q.2 - C.2 := lt_of_le_of_ne (by linarith) (Ne.symm hQC)
    let s : ℝ := Q.2 / (Q.2 - C.2)
    have hs0 : 0 ≤ s := div_nonneg hQ (le_of_lt hpos)
    have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
    let t : ℝ := Q.1 + s * (C.1 - Q.1)
    have ht_eq : t * (Q.2 - C.2) = Q.1 * (-C.2) + C.1 * Q.2 := by
      dsimp [t, s]; field_simp; ring
    have ht0 : 0 ≤ t := by
      dsimp [cross2] at hleft
      have hmul : 0 ≤ Q.1 * (-C.2) + C.1 * Q.2 := by linarith
      nlinarith
    have htL : t ≤ L := by
      dsimp [cross2] at hright
      have hmul : Q.1 * (-C.2) + C.1 * Q.2 ≤ L * (Q.2 - C.2) := by linarith
      nlinarith
    refine ⟨t, ht0, htL, ?_⟩
    have ht_col : (t, (0 : ℝ)) = (Q.1 + s * (C.1 - Q.1), Q.2 + s * (C.2 - Q.2)) := by
      ext
      · rfl
      · dsimp [s]; field_simp; ring
    rw [ht_col]
    simp only [pdist2]
    have h1 : (Q.1 - (Q.1 + s * (C.1 - Q.1))) ^ 2 + (Q.2 - (Q.2 + s * (C.2 - Q.2))) ^ 2 =
        s ^ 2 * ((Q.1 - C.1) ^ 2 + (Q.2 - C.2) ^ 2) := by ring
    have h2 : (Q.1 + s * (C.1 - Q.1) - C.1) ^ 2 + (Q.2 + s * (C.2 - Q.2) - C.2) ^ 2 =
        (1 - s) ^ 2 * ((Q.1 - C.1) ^ 2 + (Q.2 - C.2) ^ 2) := by ring
    rw [h1, h2, Real.sqrt_mul (sq_nonneg s), Real.sqrt_mul (sq_nonneg (1 - s)),
      Real.sqrt_sq hs0, Real.sqrt_sq (by linarith)]
    ring

private def IsGoodConvex {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  IsConvexPoly P ∧
  (4 ≤ n → ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
    cross2 (P j - P i) (P k - P i) = 0 → P i ≠ P k →
    0 ≤ (P j - P i).1 * (P k - P j).1 + (P j - P i).2 * (P k - P j).2)

private lemma isGoodConvex_rigid {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : IsGoodConvex P)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (t : ℝ × ℝ) :
    IsGoodConvex (fun i => (c * (P i).1 - s * (P i).2 + t.1, s * (P i).1 + c * (P i).2 + t.2)) := by
  refine ⟨isConvexPoly_rigid hP.1 c s hcs t, fun hn i j k hij hjk hcr hne => ?_⟩
  have hcr0 : cross2 (P j - P i) (P k - P i) = 0 := by
    dsimp [cross2] at hcr ⊢
    have hid : (c * (P j).1 - s * (P j).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) *
        (s * (P k).1 + c * (P k).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) -
        (s * (P j).1 + c * (P j).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) *
        (c * (P k).1 - s * (P k).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) =
        (c ^ 2 + s ^ 2) * (((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
          ((P j).2 - (P i).2) * ((P k).1 - (P i).1)) := by ring
    rw [hid, hcs, one_mul] at hcr
    exact hcr
  have hne0 : P i ≠ P k := fun heq => hne (by simp [heq])
  have hdot := hP.2 hn i j k hij hjk hcr0 hne0
  have hid2 : (c * (P j).1 - s * (P j).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) *
      (c * (P k).1 - s * (P k).2 + t.1 - (c * (P j).1 - s * (P j).2 + t.1)) +
      (s * (P j).1 + c * (P j).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) *
      (s * (P k).1 + c * (P k).2 + t.2 - (s * (P j).1 + c * (P j).2 + t.2)) =
      (c ^ 2 + s ^ 2) * (((P j).1 - (P i).1) * ((P k).1 - (P j).1) +
        ((P j).2 - (P i).2) * ((P k).2 - (P j).2)) := by ring
  dsimp at *; rw [hid2, hcs, one_mul]; exact hdot

private lemma normalize_upper {m : ℕ} [NeZero m] (hm : 3 ≤ m) {P : Fin m → ℝ × ℝ} (hP : IsGoodConvex P) :
    ∃ (c s : ℝ) (t : ℝ × ℝ), c ^ 2 + s ^ 2 = 1 ∧
      let Q := fun i => (c * (P i).1 - s * (P i).2 + t.1, s * (P i).1 + c * (P i).2 + t.2)
      Q 0 = (0, 0) ∧
      (Q ⟨m - 1, by omega⟩).2 = 0 ∧
      0 ≤ (Q ⟨m - 1, by omega⟩).1 ∧
      (Q ⟨m - 1, by omega⟩).1 = pdist2 (P 0) (P ⟨m - 1, by omega⟩) ∧
      (∀ i : Fin m, 0 ≤ (Q i).2) := by
  let L := pdist2 (P 0) (P ⟨m - 1, by omega⟩)
  by_cases hL0 : L = 0
  · -- `P 0 = P (m - 1)`
    have hsq0 : ((P 0).1 - (P ⟨m - 1, by omega⟩).1) ^ 2 + ((P 0).2 - (P ⟨m - 1, by omega⟩).2) ^ 2 = 0 := by
      have := sq_pdist2 (P 0) (P ⟨m - 1, by omega⟩)
      dsimp [L] at hL0; rw [hL0, zero_pow (by norm_num)] at this; exact this.symm
    have heq0 : P 0 = P ⟨m - 1, by omega⟩ := by
      ext <;> nlinarith [sq_nonneg ((P 0).1 - (P ⟨m - 1, by omega⟩).1), sq_nonneg ((P 0).2 - (P ⟨m - 1, by omega⟩).2)]
    by_cases hall : ∀ i : Fin m, P i = P 0
    · refine ⟨1, 0, (-(P 0).1, -(P 0).2), by norm_num, ?_⟩
      dsimp; refine ⟨by ext <;> simp, ?_, ?_, ?_, ?_⟩
      · simp [hall ⟨m - 1, by omega⟩]
      · simp [hall ⟨m - 1, by omega⟩]
      · simp [L, hall ⟨m - 1, by omega⟩, pdist2_self]
      · intro i; simp [hall i]
    · push Not at hall
      let S := Finset.univ.filter (fun i : Fin m => P i ≠ P 0)
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hall; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let j0 := S.max' hSne
      have hj0_mem : j0 ∈ S := Finset.max'_mem S hSne
      have hj0_ne : P j0 ≠ P 0 := (Finset.mem_filter.mp hj0_mem).2
      let r := pdist2 (P 0) (P j0)
      have hr_pos : 0 < r := by
        by_contra hr0
        have hr_eq : r = 0 := le_antisymm (not_lt.mp hr0) (pdist2_nonneg _ _)
        have hsq : ((P 0).1 - (P j0).1) ^ 2 + ((P 0).2 - (P j0).2) ^ 2 = 0 := by
          have := sq_pdist2 (P 0) (P j0); dsimp [r] at hr_eq; rw [hr_eq, zero_pow (by norm_num)] at this; exact this.symm
        exact hj0_ne (by ext <;> nlinarith [sq_nonneg ((P 0).1 - (P j0).1), sq_nonneg ((P 0).2 - (P j0).2)])
      let dx := (P j0).1 - (P 0).1
      let dy := (P j0).2 - (P 0).2
      let c := dx / r
      let s := -dy / r
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp [c, s]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
        have := sq_pdist2 (P 0) (P j0)
        dsimp [r, dx, dy] at *; linarith
      let t := (-(c * (P 0).1 - s * (P 0).2), -(s * (P 0).1 + c * (P 0).2))
      refine ⟨c, s, t, hcs, ?_⟩
      dsimp
      have hQ0 : (c * (P 0).1 - s * (P 0).2 + t.1, s * (P 0).1 + c * (P 0).2 + t.2) = (0, 0) := by
        ext <;> simp [t]
      have hQm : (c * (P ⟨m - 1, by omega⟩).1 - s * (P ⟨m - 1, by omega⟩).2 + t.1,
                  s * (P ⟨m - 1, by omega⟩).1 + c * (P ⟨m - 1, by omega⟩).2 + t.2) = (0, 0) := by
        rw [← heq0]; exact hQ0
      refine ⟨hQ0, congrArg Prod.snd hQm, le_of_eq (congrArg Prod.fst hQm).symm,
        (congrArg Prod.fst hQm).trans hL0.symm, fun i => ?_⟩
      by_cases hi : i = 0
      · subst hi; exact le_of_eq (congrArg Prod.snd hQ0).symm
      · by_cases hij0 : j0 < i
        · have hi_not : i ∉ S := fun hm => absurd (Finset.le_max' S i hm) (not_le_of_gt hij0)
          have hi_eq : P i = P 0 := by
            by_contra hne; exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [hi_eq]; exact le_of_eq (congrArg Prod.snd hQ0).symm
        · rcases eq_or_lt_of_le (not_lt.mp hij0) with rfl | hij0_lt
          · dsimp [t]
            rw [show s * (P j0).1 + c * (P j0).2 + -(s * (P 0).1 + c * (P 0).2) =
                s * dx + c * dy by dsimp [dx, dy]; ring]
            dsimp [c, s]; ring_nf; exact le_rfl
          · have hi0 : (0 : Fin m) < i := Fin.pos_iff_ne_zero.mpr hi
            have hcr := (isGoodConvex_rigid hP c s hcs t).1 0 i j0 hi0 hij0_lt
            have hQj0_2 : s * (P j0).1 + c * (P j0).2 + t.2 = 0 := by
              dsimp [t]
              rw [show s * (P j0).1 + c * (P j0).2 + -(s * (P 0).1 + c * (P 0).2) =
                  s * dx + c * dy by dsimp [dx, dy]; ring]
              dsimp [c, s]; ring
            have hQj0_1 : c * (P j0).1 - s * (P j0).2 + t.1 = r := by
              dsimp [t]
              rw [show c * (P j0).1 - s * (P j0).2 + -(c * (P 0).1 - s * (P 0).2) =
                  c * dx - s * dy by dsimp [dx, dy]; ring]
              dsimp [c, s]; field_simp
              have := sq_pdist2 (P 0) (P j0); dsimp [r, dx, dy] at *; linarith
            dsimp [cross2] at hcr
            have hQ0_1 : c * (P 0).1 - s * (P 0).2 + t.1 = 0 := congrArg Prod.fst hQ0
            have hQ0_2 : s * (P 0).1 + c * (P 0).2 + t.2 = 0 := congrArg Prod.snd hQ0
            rw [hQ0_1, hQ0_2, hQj0_1, hQj0_2] at hcr
            simp only [sub_zero, mul_zero, zero_sub] at hcr
            nlinarith
  · have hL_pos : 0 < L := lt_of_le_of_ne (pdist2_nonneg _ _) (Ne.symm hL0)
    let dx := (P ⟨m - 1, by omega⟩).1 - (P 0).1
    let dy := (P ⟨m - 1, by omega⟩).2 - (P 0).2
    let c := dx / L
    let s := -dy / L
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
      have := sq_pdist2 (P 0) (P ⟨m - 1, by omega⟩); dsimp [L, dx, dy] at *; linarith
    let t := (-(c * (P 0).1 - s * (P 0).2), -(s * (P 0).1 + c * (P 0).2))
    refine ⟨c, s, t, hcs, ?_⟩
    dsimp
    have hQ0 : (c * (P 0).1 - s * (P 0).2 + t.1, s * (P 0).1 + c * (P 0).2 + t.2) = (0, 0) := by
      ext <;> simp [t]
    have hQm1 : c * (P ⟨m - 1, by omega⟩).1 - s * (P ⟨m - 1, by omega⟩).2 + t.1 = L := by
      dsimp [t]
      rw [show c * (P ⟨m - 1, by omega⟩).1 - s * (P ⟨m - 1, by omega⟩).2 + -(c * (P 0).1 - s * (P 0).2) =
          c * dx - s * dy by dsimp [dx, dy]; ring]
      dsimp [c, s]; field_simp
      have := sq_pdist2 (P 0) (P ⟨m - 1, by omega⟩); dsimp [L, dx, dy] at *; linarith
    have hQm2 : s * (P ⟨m - 1, by omega⟩).1 + c * (P ⟨m - 1, by omega⟩).2 + t.2 = 0 := by
      dsimp [t]
      rw [show s * (P ⟨m - 1, by omega⟩).1 + c * (P ⟨m - 1, by omega⟩).2 + -(s * (P 0).1 + c * (P 0).2) =
          s * dx + c * dy by dsimp [dx, dy]; ring]
      dsimp [c, s]; ring
    refine ⟨hQ0, hQm2, by rw [hQm1]; exact le_of_lt hL_pos, hQm1, fun i => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0; exact le_of_eq (congrArg Prod.snd hQ0).symm
    · by_cases him : i = ⟨m - 1, by omega⟩
      · subst him; rw [hQm2]
      · have h1 : (0 : Fin m) < i := Fin.pos_iff_ne_zero.mpr hi0
        have h2 : i < ⟨m - 1, by omega⟩ := lt_of_le_of_ne (Nat.le_pred_of_lt i.isLt) him
        have hcr := (isGoodConvex_rigid hP c s hcs t).1 0 i ⟨m - 1, by omega⟩ h1 h2
        dsimp [cross2] at hcr
        have hQ0_1 : c * (P 0).1 - s * (P 0).2 + t.1 = 0 := congrArg Prod.fst hQ0
        have hQ0_2 : s * (P 0).1 + c * (P 0).2 + t.2 = 0 := congrArg Prod.snd hQ0
        rw [hQ0_1, hQ0_2, hQm1, hQm2] at hcr
        simp only [sub_zero, mul_zero, zero_sub] at hcr
        nlinarith

private lemma cross2_sub_eq (A B C : ℝ × ℝ) :
    cross2 (B - A) (C - A) = cross2 (B - A) (C - B) := by
  dsimp [cross2]; ring

private lemma cross2_neg_left (u v : ℝ × ℝ) : cross2 (-u) v = -cross2 u v := by
  dsimp [cross2]; ring

private lemma cross2_anticomm (u v : ℝ × ℝ) : cross2 u v = -cross2 v u := by
  dsimp [cross2]; ring

private def IsConvexAtZero {m : ℕ} [NeZero m] (hm : 4 ≤ m) (P : Fin m → ℝ × ℝ) : Prop :=
  cross2 (P ⟨1, by omega⟩ - P 0) (P ⟨m - 1, by omega⟩ - P 0) ≤ 0 ∧
  (cross2 (P ⟨1, by omega⟩ - P 0) (P ⟨m - 1, by omega⟩ - P 0) = 0 →
    P ⟨1, by omega⟩ = P 0 ∨ P ⟨m - 1, by omega⟩ = P 0 ∨
    (P ⟨1, by omega⟩ - P 0).1 * (P ⟨m - 1, by omega⟩ - P 0).1 +
    (P ⟨1, by omega⟩ - P 0).2 * (P ⟨m - 1, by omega⟩ - P 0).2 ≤ 0)

private def IsConvexAtLast {m : ℕ} [NeZero m] (hm : 4 ≤ m) (P : Fin m → ℝ × ℝ) : Prop :=
  cross2 (P ⟨m - 1, by omega⟩ - P ⟨m - 2, by omega⟩) (P ⟨m - 3, by omega⟩ - P ⟨m - 2, by omega⟩) ≤ 0 ∧
  (cross2 (P ⟨m - 1, by omega⟩ - P ⟨m - 2, by omega⟩) (P ⟨m - 3, by omega⟩ - P ⟨m - 2, by omega⟩) = 0 →
    P ⟨m - 1, by omega⟩ = P ⟨m - 2, by omega⟩ ∨ P ⟨m - 3, by omega⟩ = P ⟨m - 2, by omega⟩ ∨
    (P ⟨m - 1, by omega⟩ - P ⟨m - 2, by omega⟩).1 * (P ⟨m - 3, by omega⟩ - P ⟨m - 2, by omega⟩).1 +
    (P ⟨m - 1, by omega⟩ - P ⟨m - 2, by omega⟩).2 * (P ⟨m - 3, by omega⟩ - P ⟨m - 2, by omega⟩).2 ≤ 0)

/-- If `P₀, ..., P_{m-2}` is `IsGoodConvex` in `y ≥ 0` with `P 0 = (0,0)`, `P (m-2) = (L, 0)`,
`C = P (m-1)` is in `y ≤ 0`, and `P` is convex at `0` and `m-2`, then `P` is `IsGoodConvex`
and every `P j — C` (`0 < j < m-2`) crosses `[(0,0), (L,0)]`. -/
private lemma isGoodConvex_y0_mono {m : ℕ} [NeZero m] {P : Fin m → ℝ × ℝ} (hP : IsGoodConvex P)
    (hm2 : 4 ≤ m) (h0 : P 0 = (0, 0)) (h1y : (P ⟨1, by omega⟩).2 = 0) (h1x : 0 < (P ⟨1, by omega⟩).1)
    (hupper : ∀ i : Fin m, 0 ≤ (P i).2)
    (hne : ∀ k : ℕ, (hk : k + 1 < m) → P ⟨k, by omega⟩ ≠ P ⟨k + 1, hk⟩)
    (hno_ret : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 < m) → P ⟨k - 1, by omega⟩ ≠ P ⟨k + 1, hk⟩) :
    ∀ i : Fin m, 1 ≤ i.val → (P i).2 = 0 ∧ (P ⟨1, by omega⟩).1 ≤ (P i).1 ∧
      ∀ j : Fin m, j ≤ i → (P j).1 ≤ (P i).1 := by
  intro i hi1
  suffices h : ∀ k : ℕ, 1 ≤ k → (hk : k < m) →
      (P ⟨k, hk⟩).2 = 0 ∧ (P ⟨1, by omega⟩).1 ≤ (P ⟨k, hk⟩).1 ∧
      ∀ j : ℕ, (hj : j < k) → (P ⟨j, by omega⟩).1 ≤ (P ⟨k, hk⟩).1 by
    have := h i.val hi1 i.isLt
    refine ⟨this.1, this.2.1, fun j hj => ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · exact this.2.2 j.val hlt
  intro k hk1 hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt
    · refine ⟨h1y, le_rfl, fun j hj => ?_⟩
      have : j = 0 := by omega
      subst this
      have h0_eq : (⟨0, by omega⟩ : Fin m) = 0 := rfl
      rw [h0_eq, h0]; exact le_of_lt h1x
    · have hk1_pos : 1 ≤ k - 1 := by omega
      obtain ⟨hky, hk1x, hk_prev⟩ := ih (k - 1) (by omega) hk1_pos (by omega)
      have hk_eq : k - 1 + 1 = k := by omega
      have hcr : cross2 (P ⟨k - 1, by omega⟩ - P 0) (P ⟨k, hk⟩ - P 0) ≤ 0 :=
        hP.1 0 ⟨k - 1, by omega⟩ ⟨k, hk⟩
          (Fin.pos_iff_ne_zero.mpr (by intro h; have := congrArg Fin.val h; simp at this; omega))
          (Fin.lt_def.mpr (by dsimp; omega))
      have h0_1 := congrArg Prod.fst h0
      have h0_2 := congrArg Prod.snd h0
      dsimp [cross2] at hcr; rw [h0_1, h0_2, hky] at hcr
      have hkx_pos : 0 < (P ⟨k - 1, by omega⟩).1 := lt_of_lt_of_le h1x hk1x
      have hkp1_y : (P ⟨k, hk⟩).2 = 0 := by
        have : (P ⟨k - 1, by omega⟩).1 * (P ⟨k, hk⟩).2 ≤ 0 := by linarith
        exact le_antisymm (nonpos_of_mul_nonpos_right this hkx_pos) (hupper ⟨k, hk⟩)
      have hkm1_y : (P ⟨k - 2, by omega⟩).2 = 0 := by
        by_cases hk1' : k - 2 = 0
        · have hidx : (⟨k - 2, by omega⟩ : Fin m) = 0 := Fin.ext (by simp [hk1'])
          rw [hidx, h0]
        · exact (ih (k - 2) (by omega) (by omega) (by omega)).1
      have hcr_consec : cross2 (P ⟨k - 1, by omega⟩ - P ⟨k - 2, by omega⟩) (P ⟨k, hk⟩ - P ⟨k - 2, by omega⟩) = 0 := by
        dsimp [cross2]; rw [hky, hkp1_y, hkm1_y]; try ring
      have hdot := hP.2 hm2 ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ ⟨k, hk⟩
        (by dsimp; omega) (by dsimp; omega) hcr_consec (by
          have := hno_ret (k - 1) hk1_pos (by omega)
          rwa [show (⟨k - 1 - 1, by omega⟩ : Fin m) = ⟨k - 2, by omega⟩ by ext; simp; omega,
               show (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hk⟩ by ext; simp; omega] at this)
      dsimp at hdot; rw [hky, hkp1_y, hkm1_y] at hdot
      simp only [sub_zero, mul_zero, add_zero] at hdot
      have hkm1_le : (P ⟨k - 2, by omega⟩).1 ≤ (P ⟨k - 1, by omega⟩).1 := hk_prev (k - 2) (by omega)
      have hkm1_ne : (P ⟨k - 2, by omega⟩).1 ≠ (P ⟨k - 1, by omega⟩).1 := by
        intro heq
        apply hne (k - 2) (by omega)
        have h_idx1 : (⟨k - 2 + 1, by omega⟩ : Fin m) = ⟨k - 1, by omega⟩ := by ext; simp; omega
        rw [h_idx1]
        ext; exact heq; rw [hkm1_y, hky]
      have hkm1_lt : 0 < (P ⟨k - 1, by omega⟩).1 - (P ⟨k - 2, by omega⟩).1 :=
        sub_pos.mpr (lt_of_le_of_ne hkm1_le hkm1_ne)
      have hk_le_kp1 : (P ⟨k - 1, by omega⟩).1 ≤ (P ⟨k, hk⟩).1 := by nlinarith
      refine ⟨hkp1_y, le_trans hk1x hk_le_kp1, fun j hj => ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : j < (k - 1) + 1)) with rfl | hjk
      · exact hk_le_kp1
      · exact le_trans (hk_prev j hjk) hk_le_kp1

private lemma isGoodConvex_rev_reflect {m : ℕ} {P : Fin m → ℝ × ℝ} (hP : IsGoodConvex P) (L : ℝ) :
    IsGoodConvex (fun i : Fin m => (L - (P ⟨m - 1 - i.val, by omega⟩).1, (P ⟨m - 1 - i.val, by omega⟩).2)) := by
  refine ⟨fun i j k hij hjk => ?_, fun hm4 i j k hij hjk hcr hne => ?_⟩
  · let a : Fin m := ⟨m - 1 - k.val, by omega⟩
    let b : Fin m := ⟨m - 1 - j.val, by omega⟩
    let c : Fin m := ⟨m - 1 - i.val, by omega⟩
    have hab : a < b := by change m - 1 - k.val < m - 1 - j.val; have := j.isLt; have := k.isLt; omega
    have hbc : b < c := by change m - 1 - j.val < m - 1 - i.val; have := i.isLt; have := j.isLt; omega
    have h := hP.1 a b c hab hbc
    dsimp [cross2] at h ⊢
    change ((L - (P b).1) - (L - (P c).1)) * ((P a).2 - (P c).2) -
      ((P b).2 - (P c).2) * ((L - (P a).1) - (L - (P c).1)) ≤ 0
    have heq : ((L - (P b).1) - (L - (P c).1)) * ((P a).2 - (P c).2) -
        ((P b).2 - (P c).2) * ((L - (P a).1) - (L - (P c).1)) =
        ((P b).1 - (P a).1) * ((P c).2 - (P a).2) - ((P b).2 - (P a).2) * ((P c).1 - (P a).1) := by ring
    rw [heq]; exact h
  · let a : Fin m := ⟨m - 1 - k.val, by omega⟩
    let b : Fin m := ⟨m - 1 - j.val, by omega⟩
    let c : Fin m := ⟨m - 1 - i.val, by omega⟩
    have hab : b.val = a.val + 1 := by dsimp [a, b]; have := k.isLt; omega
    have hbc : c.val = b.val + 1 := by dsimp [b, c]; have := j.isLt; omega
    have hcr0 : cross2 (P b - P a) (P c - P a) = 0 := by
      dsimp [cross2] at hcr ⊢
      change ((P b).1 - (P a).1) * ((P c).2 - (P a).2) - ((P b).2 - (P a).2) * ((P c).1 - (P a).1) = 0
      have heq : ((P b).1 - (P a).1) * ((P c).2 - (P a).2) - ((P b).2 - (P a).2) * ((P c).1 - (P a).1) =
          ((L - (P b).1) - (L - (P c).1)) * ((P a).2 - (P c).2) -
          ((P b).2 - (P c).2) * ((L - (P a).1) - (L - (P c).1)) := by ring
      rw [heq]; exact hcr
    have hne0 : P a ≠ P c := by
      intro heq; apply hne; ext
      · change L - (P c).1 = L - (P a).1; rw [heq]
      · change (P c).2 = (P a).2; rw [heq]
    have hdot := hP.2 hm4 a b c hab hbc hcr0 hne0
    dsimp at hdot ⊢
    change 0 ≤ ((L - (P b).1) - (L - (P c).1)) * ((L - (P a).1) - (L - (P b).1)) +
      ((P b).2 - (P c).2) * ((P a).2 - (P b).2)
    have heq : ((L - (P b).1) - (L - (P c).1)) * ((L - (P a).1) - (L - (P b).1)) +
        ((P b).2 - (P c).2) * ((P a).2 - (P b).2) =
        ((P b).1 - (P a).1) * ((P c).1 - (P b).1) + ((P b).2 - (P a).2) * ((P c).2 - (P b).2) := by ring
    rw [heq]; exact hdot

set_option maxHeartbeats 800000 in
private lemma glued_convex_of_ends {m : ℕ} [NeZero m] (hm : 5 ≤ m) {P : Fin m → ℝ × ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hP1 : IsGoodConvex (fun i : Fin (m - 1) => P ⟨i.val, by omega⟩))
    (h0 : P 0 = (0, 0)) (hB : P ⟨m - 2, by omega⟩ = (L, 0))
    (hupper : ∀ i : Fin (m - 1), 0 ≤ (P ⟨i.val, by omega⟩).2)
    (hC : (P ⟨m - 1, by omega⟩).2 ≤ 0)
    (hne : ∀ k : ℕ, (hk : k + 1 < m - 1) → P ⟨k, by omega⟩ ≠ P ⟨k + 1, by omega⟩)
    (hno_ret : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 < m - 1) → P ⟨k - 1, by omega⟩ ≠ P ⟨k + 1, by omega⟩)
    (hc0 : IsConvexAtZero (by omega : 4 ≤ m) P) (hcB : IsConvexAtLast (by omega : 4 ≤ m) P) :
    IsGoodConvex P ∧
    ∀ j : Fin (m - 1), ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧
      pdist2 (P ⟨j.val, by omega⟩) (P ⟨m - 1, by omega⟩) =
        pdist2 (P ⟨j.val, by omega⟩) (t, 0) + pdist2 (t, 0) (P ⟨m - 1, by omega⟩) := by
  let C := P ⟨m - 1, by omega⟩
  have hP01 : P ⟨1, by omega⟩ ≠ P 0 := (hne 0 (by omega)).symm
  have hPBm : P ⟨m - 3, by omega⟩ ≠ P ⟨m - 2, by omega⟩ := by
    have := hne (m - 3) (by omega)
    rwa [show (⟨m - 3 + 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ by ext; simp; omega] at this
  have : NeZero (m - 1) := ⟨by omega⟩
  have hmono_y0 : (P ⟨1, by omega⟩).2 = 0 → 0 < (P ⟨1, by omega⟩).1 →
      ∀ i : Fin (m - 1), 1 ≤ i.val → (P ⟨i.val, by omega⟩).2 = 0 ∧ (P ⟨1, by omega⟩).1 ≤ (P ⟨i.val, by omega⟩).1 ∧
        ∀ j : Fin (m - 1), j ≤ i → (P ⟨j.val, by omega⟩).1 ≤ (P ⟨i.val, by omega⟩).1 := by
    intro h1y h1x i hi1
    exact isGoodConvex_y0_mono hP1 (by omega) h0 h1y h1x hupper
      (fun k hk => hne k hk) (fun k hk1 hk2 => hno_ret k hk1 hk2) i hi1
  have hanti_y0 : (P ⟨m - 3, by omega⟩).2 = 0 → (P ⟨m - 3, by omega⟩).1 < L →
      ∀ i : Fin (m - 1), i.val ≤ m - 3 → (P ⟨i.val, by omega⟩).2 = 0 ∧ (P ⟨i.val, by omega⟩).1 ≤ (P ⟨m - 3, by omega⟩).1 ∧
        ∀ j : Fin (m - 1), i ≤ j → j.val ≤ m - 2 → (P ⟨i.val, by omega⟩).1 ≤ (P ⟨j.val, by omega⟩).1 := by
    intro hmy hmx i him
    let P_rev : Fin (m - 1) → ℝ × ℝ := fun j =>
      (L - (P ⟨m - 1 - 1 - j.val, by omega⟩).1, (P ⟨m - 1 - 1 - j.val, by omega⟩).2)
    have hP_rev : IsGoodConvex P_rev := isGoodConvex_rev_reflect hP1 L
    have h0_rev : P_rev 0 = (0, 0) := by
      dsimp [P_rev]; have : (⟨m - 1 - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by ext; simp; omega
      rw [this, hB]; ext <;> simp
    have h1y_rev : (P_rev ⟨1, by omega⟩).2 = 0 := by
      dsimp [P_rev]; have : (⟨m - 1 - 1 - 1, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := by ext; simp; omega
      rw [this]; exact hmy
    have h1x_rev : 0 < (P_rev ⟨1, by omega⟩).1 := by
      dsimp [P_rev]; have : (⟨m - 1 - 1 - 1, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := by ext; simp; omega
      rw [this]; linarith
    have hupper_rev : ∀ j : Fin (m - 1), 0 ≤ (P_rev j).2 := fun j =>
      hupper ⟨m - 1 - 1 - j.val, by omega⟩
    have hne_rev : ∀ k : ℕ, (hk : k + 1 < m - 1) → P_rev ⟨k, by omega⟩ ≠ P_rev ⟨k + 1, by omega⟩ := by
      intro k hk heq
      apply hne (m - 2 - (k + 1)) (by omega)
      have h1 : (⟨m - 1 - 1 - (k + 1), by omega⟩ : Fin m) = ⟨m - 2 - (k + 1), by omega⟩ := by ext; simp; omega
      have h2 : (⟨m - 1 - 1 - k, by omega⟩ : Fin m) = ⟨m - 2 - (k + 1) + 1, by omega⟩ := by ext; simp; omega
      dsimp [P_rev] at heq; rw [h1, h2] at heq
      ext
      · have := congrArg Prod.fst heq; linarith
      · exact (congrArg Prod.snd heq).symm
    have hno_ret_rev : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 < m - 1) → P_rev ⟨k - 1, by omega⟩ ≠ P_rev ⟨k + 1, by omega⟩ := by
      intro k hk1 hk heq
      apply hno_ret (m - 2 - k) (by omega) (by omega)
      have h1 : (⟨m - 1 - 1 - (k + 1), by omega⟩ : Fin m) = ⟨m - 2 - k - 1, by omega⟩ := by ext; simp; omega
      have h2 : (⟨m - 1 - 1 - (k - 1), by omega⟩ : Fin m) = ⟨m - 2 - k + 1, by omega⟩ := by ext; simp; omega
      dsimp [P_rev] at heq; rw [h1, h2] at heq
      ext
      · have := congrArg Prod.fst heq; linarith
      · exact (congrArg Prod.snd heq).symm
    let j : Fin (m - 1) := ⟨m - 2 - i.val, by omega⟩
    have hj1 : 1 ≤ j.val := by dsimp [j]; omega
    have hres := isGoodConvex_y0_mono hP_rev (by omega) h0_rev h1y_rev h1x_rev hupper_rev hne_rev hno_ret_rev j hj1
    have hi_eq : (⟨m - 1 - 1 - j.val, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ := by ext; dsimp [j]; omega
    have h_idx : (⟨m - 1 - 1 - 1, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := by ext; simp; omega
    refine ⟨by have := hres.1; dsimp [P_rev] at this; rwa [hi_eq] at this,
      by have := hres.2.1; dsimp [P_rev] at this; rw [hi_eq, h_idx] at this; linarith, fun k hik hkm => ?_⟩
    let k_rev : Fin (m - 1) := ⟨m - 2 - k.val, by omega⟩
    have hkle : k_rev ≤ j := by change m - 2 - k.val ≤ m - 2 - i.val; have : i.val ≤ k.val := hik; omega
    have hkres := hres.2.2 k_rev hkle
    have hk_eq : (⟨m - 1 - 1 - k_rev.val, by omega⟩ : Fin m) = ⟨k.val, by omega⟩ := by ext; dsimp [k_rev]; omega
    dsimp [P_rev] at hkres; rw [hi_eq, hk_eq] at hkres; linarith
  have hcross_0 : ∀ i : Fin (m - 1), cross2 (P ⟨i.val, by omega⟩ - P 0) (C - P 0) ≤ 0 := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; simp [cross2]
    · by_cases hi1 : i = ⟨1, by omega⟩
      · subst hi1; exact hc0.1
      · by_cases hiB : i = ⟨m - 2, by omega⟩
        · subst hiB; rw [hB, h0]; dsimp [cross2]; simp only [sub_zero, zero_mul, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hL hC
        · have hi_gt1 : (⟨1, by omega⟩ : Fin (m - 1)) < i := by
            have := i.isLt; have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have : i.val ≠ 1 := fun h => hi1 (Fin.ext h); exact Fin.lt_def.mpr (by dsimp; omega)
          let u := P ⟨1, by omega⟩ - P 0
          let v := P ⟨i.val, by omega⟩ - P 0
          let w := C - P 0
          have huv : cross2 u v ≤ 0 := hP1.1 0 ⟨1, by omega⟩ i (Fin.lt_def.mpr (by dsimp; omega)) hi_gt1
          have huw : cross2 u w ≤ 0 := hc0.1
          have hv2 : 0 ≤ v.2 := by dsimp [v]; rw [h0]; simp only [Prod.snd_sub, sub_zero]; exact hupper i
          have hw2 : w.2 ≤ 0 := by dsimp [w]; rw [h0]; simp only [Prod.snd_sub, sub_zero]; exact hC
          have hid : u.2 * cross2 v w = v.2 * cross2 u w - w.2 * cross2 u v := by dsimp [cross2]; ring
          by_cases hu2 : 0 < u.2
          · have hmul : u.2 * cross2 v w ≤ 0 := by
              rw [hid]
              have h1 : v.2 * cross2 u w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv2 huw
              have h2 : 0 ≤ w.2 * cross2 u v := mul_nonneg_of_nonpos_of_nonpos hw2 huv
              linarith
            exact nonpos_of_mul_nonpos_right hmul hu2
          · have hu2_eq : u.2 = 0 := le_antisymm (not_lt.mp hu2) (by dsimp [u]; rw [h0]; simp; exact hupper ⟨1, by omega⟩)
            have hcr1 : cross2 u v = u.1 * v.2 := by dsimp [cross2]; rw [hu2_eq]; ring
            have hcr1w : cross2 u w = u.1 * w.2 := by dsimp [cross2]; rw [hu2_eq]; ring
            have hu_ne : u ≠ 0 := by dsimp [u]; exact sub_ne_zero.mpr hP01
            have hu1_ne : u.1 ≠ 0 := by
              intro h; apply hu_ne; ext; exact h; exact hu2_eq
            rcases lt_or_gt_of_ne hu1_ne with hu1_neg | hu1_pos
            · have hw2_eq : w.2 = 0 := by
                have hmul_w : u.1 * w.2 ≤ 0 := hcr1w ▸ huw
                exact le_antisymm hw2 (by nlinarith)
              have hcr0_uw : cross2 u w = 0 := by rw [hcr1w, hw2_eq, mul_zero]
              rcases hc0.2 hcr0_uw with h1' | h2' | h3'
              · exact False.elim (hP01 h1')
              · have hw0 : w = 0 := sub_eq_zero.mpr h2'
                change cross2 v w ≤ 0; rw [hw0]; simp [cross2]
              · have hw1_nn : 0 ≤ w.1 := by
                  change u.1 * w.1 + u.2 * w.2 ≤ 0 at h3'
                  rw [hw2_eq, mul_zero, add_zero] at h3'
                  nlinarith
                change cross2 v w ≤ 0; dsimp [cross2]; rw [hw2_eq]; nlinarith
            · have hv2_eq : v.2 = 0 := by
                have hmul_v : u.1 * v.2 ≤ 0 := hcr1 ▸ huv
                exact le_antisymm (nonpos_of_mul_nonpos_right hmul_v hu1_pos) hv2
              by_cases hv0 : v = 0
              · change cross2 v w ≤ 0; rw [hv0]; simp [cross2]
              · have hP1_2 : (P ⟨1, by omega⟩).2 = 0 := by dsimp [u] at hu2_eq; rw [h0] at hu2_eq; simpa using hu2_eq
                have hP1_1 : 0 < (P ⟨1, by omega⟩).1 := by dsimp [u] at hu1_pos; rw [h0] at hu1_pos; simpa using hu1_pos
                have hmono := hmono_y0 hP1_2 hP1_1 i (Fin.pos_iff_ne_zero.mpr hi0)
                have hv1_nn : 0 ≤ v.1 := by
                  dsimp [v]; rw [h0]; simp only [Prod.fst_sub, sub_zero]
                  linarith [hmono.2.1]
                change cross2 v w ≤ 0; dsimp [cross2]; rw [hv2_eq]; nlinarith
  have hcross_B : ∀ i : Fin (m - 1), cross2 (C - P ⟨m - 2, by omega⟩) (P ⟨i.val, by omega⟩ - P ⟨m - 2, by omega⟩) ≤ 0 := by
    intro i
    by_cases hiB : i = ⟨m - 2, by omega⟩
    · subst hiB; simp [cross2]
    · by_cases hiBm : i = ⟨m - 3, by omega⟩
      · subst hiBm; exact hcB.1
      · by_cases hi0 : i = 0
        · have hi0' : (⟨i.val, by omega⟩ : Fin m) = 0 := Fin.ext (by simp [hi0])
          rw [hi0', hB, h0]; dsimp [cross2]; simp only [zero_sub, sub_zero, mul_neg, neg_mul, sub_neg_eq_add, mul_zero, zero_add]; exact mul_nonpos_of_nonpos_of_nonneg hC hL
        · have hi_lt : i < ⟨m - 3, by omega⟩ := by
            have := i.isLt; have : i.val ≠ m - 2 := fun h => hiB (Fin.ext h)
            have : i.val ≠ m - 3 := fun h => hiBm (Fin.ext h); exact Fin.lt_def.mpr (by dsimp; omega)
          let u := P ⟨m - 3, by omega⟩ - P ⟨m - 2, by omega⟩
          let v := P ⟨i.val, by omega⟩ - P ⟨m - 2, by omega⟩
          let w := C - P ⟨m - 2, by omega⟩
          have huv' : cross2 v u ≤ 0 := by
            have h1 := hP1.1 i ⟨m - 3, by omega⟩ ⟨m - 2, by omega⟩ hi_lt (Fin.lt_def.mpr (by dsimp; omega))
            dsimp [cross2, v, u] at h1 ⊢; linarith
          have hwu : cross2 w u ≤ 0 := hcB.1
          have hv2 : 0 ≤ v.2 := by dsimp [v]; rw [hB]; simp only [Prod.snd_sub, sub_zero]; exact hupper i
          have hw2 : w.2 ≤ 0 := by dsimp [w]; rw [hB]; simp only [Prod.snd_sub, sub_zero]; exact hC
          have hid : u.2 * cross2 w v = v.2 * cross2 w u - w.2 * cross2 v u := by dsimp [cross2]; ring
          by_cases hu2 : 0 < u.2
          · have hmul : u.2 * cross2 w v ≤ 0 := by
              rw [hid]
              have h1 : v.2 * cross2 w u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv2 hwu
              have h2 : 0 ≤ w.2 * cross2 v u := mul_nonneg_of_nonpos_of_nonpos hw2 huv'
              linarith
            exact nonpos_of_mul_nonpos_right hmul hu2
          · have hu2_eq : u.2 = 0 := le_antisymm (not_lt.mp hu2) (by dsimp [u]; rw [hB]; simp; exact hupper ⟨m - 3, by omega⟩)
            have hcr1 : cross2 v u = -u.1 * v.2 := by dsimp [cross2]; rw [hu2_eq]; ring
            have hcr1w : cross2 w u = -u.1 * w.2 := by dsimp [cross2]; rw [hu2_eq]; ring
            have hu_ne : u ≠ 0 := by dsimp [u]; exact sub_ne_zero.mpr hPBm
            have hu1_ne : u.1 ≠ 0 := by
              intro h; apply hu_ne; ext; exact h; exact hu2_eq
            rcases lt_or_gt_of_ne hu1_ne with hu1_neg | hu1_pos
            · have hv2_eq : v.2 = 0 := by
                have hmul_v : (-u.1) * v.2 ≤ 0 := hcr1 ▸ huv'
                exact le_antisymm (nonpos_of_mul_nonpos_right hmul_v (by linarith)) hv2
              by_cases hv0 : v = 0
              · change cross2 w v ≤ 0; rw [hv0]; simp [cross2]
              · have hPm3_2 : (P ⟨m - 3, by omega⟩).2 = 0 := by dsimp [u] at hu2_eq; rw [hB] at hu2_eq; simpa using hu2_eq
                have hPm3_1 : (P ⟨m - 3, by omega⟩).1 < L := by dsimp [u] at hu1_neg; rw [hB] at hu1_neg; linarith
                have hanti := hanti_y0 hPm3_2 hPm3_1 i (Fin.le_def.mpr (le_of_lt (Fin.lt_def.mp hi_lt)))
                have hv1_le : v.1 ≤ 0 := by
                  dsimp [v]; rw [hB]; simp only [Prod.fst_sub, sub_zero]
                  linarith [hanti.2.1, hPm3_1]
                change cross2 w v ≤ 0; dsimp [cross2]; rw [hv2_eq]; nlinarith
            · have hw2_eq : w.2 = 0 := by
                have hmul_w : (-u.1) * w.2 ≤ 0 := hcr1w ▸ hwu
                exact le_antisymm hw2 (by nlinarith)
              have hcr0_wu : cross2 w u = 0 := by rw [hcr1w, hw2_eq, mul_zero]
              rcases hcB.2 hcr0_wu with h1' | h2' | h3'
              · have hw0 : w = 0 := sub_eq_zero.mpr h1'
                change cross2 w v ≤ 0; rw [hw0]; simp [cross2]
              · exact False.elim (hPBm h2')
              · have hw1_le : w.1 ≤ 0 := by
                  change w.1 * u.1 + w.2 * u.2 ≤ 0 at h3'
                  rw [hw2_eq, zero_mul, add_zero] at h3'
                  nlinarith
                change cross2 w v ≤ 0; dsimp [cross2]; rw [hw2_eq]; nlinarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j k hij hjk
    by_cases hk : k = ⟨m - 1, by omega⟩
    · have hk_eq : k = ⟨m - 1, by omega⟩ := hk
      have hk_val : k.val = m - 1 := congrArg Fin.val hk_eq
      let i' : Fin (m - 1) := ⟨i.val, by have := j.isLt; omega⟩
      let j' : Fin (m - 1) := ⟨j.val, by have := k.isLt; omega⟩
      have hij' : i' < j' := hij
      change cross2 (P j - P i) (P k - P i) ≤ 0
      rw [hk_eq]
      change cross2 (P ⟨j'.val, by omega⟩ - P ⟨i'.val, by omega⟩) (C - P ⟨i'.val, by omega⟩) ≤ 0
      by_cases hi0 : i' = 0
      · have hi0' : (⟨i'.val, by omega⟩ : Fin m) = 0 := Fin.ext (by simp [hi0])
        rw [hi0']; exact hcross_0 j'
      · by_cases hjB : j' = ⟨m - 2, by omega⟩
        · have hjB' : (⟨j'.val, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by simp [hjB])
          rw [hjB']
          have h := hcross_B i'
          dsimp [cross2] at h ⊢; linarith
        · rcases lt_or_eq_of_le (hupper i') with hi_pos | hi_0'
          · by_cases hL0 : L = 0
            · have h1 := hcross_0 i'
              have h2 := hcross_B i'
              rw [h0] at h1; rw [hB, hL0] at h2
              have hcr0 : cross2 (P ⟨i'.val, by omega⟩) C = 0 := by
                have h1' : cross2 (P ⟨i'.val, by omega⟩) C ≤ 0 := by dsimp [cross2] at h1 ⊢; linarith
                have h2' : cross2 C (P ⟨i'.val, by omega⟩) ≤ 0 := by dsimp [cross2] at h2 ⊢; linarith
                dsimp [cross2] at h1' h2' ⊢; linarith
              have hC_col : C.1 * (P ⟨i'.val, by omega⟩).2 = C.2 * (P ⟨i'.val, by omega⟩).1 := by
                dsimp [cross2] at hcr0; linarith
              have hcr_ij : cross2 (P ⟨j'.val, by omega⟩ - P ⟨i'.val, by omega⟩) (P 0 - P ⟨i'.val, by omega⟩) ≤ 0 := by
                have := hP1.1 0 i' j' (Fin.pos_iff_ne_zero.mpr hi0) hij'
                dsimp [cross2] at this ⊢; linarith
              rw [h0] at hcr_ij
              have hid : (P ⟨i'.val, by omega⟩).2 * cross2 (P ⟨j'.val, by omega⟩ - P ⟨i'.val, by omega⟩) (C - P ⟨i'.val, by omega⟩) =
                  ((P ⟨i'.val, by omega⟩).2 - C.2) * cross2 (P ⟨j'.val, by omega⟩ - P ⟨i'.val, by omega⟩) ((0 : ℝ × ℝ) - P ⟨i'.val, by omega⟩) := by
                dsimp [cross2]; linear_combination ((P ⟨i'.val, by omega⟩).2 - (P ⟨j'.val, by omega⟩).2) * hC_col
              have hmul : (P ⟨i'.val, by omega⟩).2 * cross2 (P ⟨j'.val, by omega⟩ - P ⟨i'.val, by omega⟩) (C - P ⟨i'.val, by omega⟩) ≤ 0 := by
                rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hcr_ij
              exact nonpos_of_mul_nonpos_right hmul hi_pos
            · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
              let e1 := P ⟨i'.val, by omega⟩ - P 0
              let e2 := P ⟨m - 2, by omega⟩ - P ⟨i'.val, by omega⟩
              let u := P ⟨j'.val, by omega⟩ - P ⟨i'.val, by omega⟩
              let v := C - P ⟨i'.val, by omega⟩
              have hD_pos : 0 < L * (P ⟨i'.val, by omega⟩).2 := mul_pos hL_pos hi_pos
              have ha : 0 ≤ cross2 v e2 := by
                have := hcross_B i'
                dsimp [cross2, v, e2] at this ⊢; linarith
              have hb : 0 ≤ -cross2 e1 v := by
                have := hcross_0 i'
                dsimp [cross2, v, e1] at this ⊢; linarith
              have hua : cross2 u (-e1) ≤ 0 := by
                have := hP1.1 0 i' j' (Fin.pos_iff_ne_zero.mpr hi0) hij'
                dsimp [cross2, u, e1] at this ⊢; linarith
              have hub : cross2 u e2 ≤ 0 := by
                have hj_lt : j' < ⟨m - 2, by omega⟩ :=
                  Fin.lt_def.mpr (by have := j'.isLt; have : j'.val ≠ m - 2 := fun h => hjB (Fin.ext h); dsimp; omega)
                exact hP1.1 i' j' ⟨m - 2, by omega⟩ hij' hj_lt
              have hid : (L * (P ⟨i'.val, by omega⟩).2) * cross2 u v =
                  (cross2 v e2) * cross2 u (-e1) + (-cross2 e1 v) * cross2 u e2 := by
                dsimp [cross2, e1, e2, u, v]; rw [h0, hB]; ring
              have hmul : (L * (P ⟨i'.val, by omega⟩).2) * cross2 u v ≤ 0 := by
                rw [hid]
                exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hua) (mul_nonpos_of_nonneg_of_nonpos hb hub)
              exact nonpos_of_mul_nonpos_right hmul hD_pos
          · have hi_0 : (P ⟨i'.val, by omega⟩).2 = 0 := hi_0'.symm
            by_cases hPi0 : P ⟨i'.val, by omega⟩ = P 0
            · rw [hPi0]; exact hcross_0 j'
            · by_cases hL0 : L = 0
              · have h1 := hcross_0 i'
                have h2 := hcross_B i'
                rw [h0] at h1; rw [hB, hL0] at h2
                have hPi1_ne : (P ⟨i'.val, by omega⟩).1 ≠ 0 := by
                  intro h; apply hPi0; rw [h0]; ext; exact h; exact hi_0
                have hC2_eq : C.2 = 0 := by
                  dsimp [cross2] at h1 h2; rw [hi_0] at h1 h2
                  have : (P ⟨i'.val, by omega⟩).1 * C.2 = 0 := by nlinarith
                  exact (mul_eq_zero.mp this).resolve_left hPi1_ne
                rcases lt_or_gt_of_ne hPi1_ne with hxi_neg | hxi_pos
                · have hP1_2 : (P ⟨1, by omega⟩).2 = 0 := by
                    by_cases hi1 : i' = ⟨1, by omega⟩
                    · have : (⟨i'.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp [hi1])
                      rw [this] at hi_0; exact hi_0
                    · have hcr := hP1.1 0 ⟨1, by omega⟩ i' (Fin.lt_def.mpr (by dsimp; omega))
                        (Fin.lt_def.mpr (by have := Fin.pos_iff_ne_zero.mpr hi0; have : i'.val ≠ 1 := fun h => hi1 (Fin.ext (by simp [h])); dsimp; omega))
                      dsimp at hcr; rw [h0] at hcr; dsimp [cross2] at hcr; rw [hi_0] at hcr
                      have : (P ⟨1, by omega⟩).2 ≤ 0 := by nlinarith
                      exact le_antisymm this (hupper ⟨1, by omega⟩)
                  have hP1_1 : (P ⟨1, by omega⟩).1 ≤ 0 := by
                    by_cases hi1 : i' = ⟨1, by omega⟩
                    · have : (⟨i'.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp [hi1])
                      rw [this] at hxi_neg; exact le_of_lt hxi_neg
                    · by_contra hgt; push Not at hgt
                      linarith [(hmono_y0 hP1_2 hgt i' (Fin.pos_iff_ne_zero.mpr hi0)).2.1]
                  have hP1_lt : (P ⟨1, by omega⟩).1 < 0 :=
                    lt_of_le_of_ne hP1_1 (fun h => hP01 (by ext; rw [h0]; exact h; rw [h0]; exact hP1_2))
                  have hcr_01C : cross2 (P ⟨1, by omega⟩ - P 0) (C - P 0) = 0 := by
                    rw [h0]; dsimp [cross2]; rw [hP1_2, hC2_eq]; ring
                  have hC1_nn : 0 ≤ C.1 := by
                    rcases hc0.2 hcr_01C with h1' | h2' | h3'
                    · exact False.elim (hP01 h1')
                    · dsimp [C] at h2' ⊢; rw [h2', h0]
                    · rw [h0] at h3'; simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, hP1_2, hC2_eq, mul_zero, add_zero] at h3'
                      nlinarith
                  dsimp [cross2]; rw [hi_0, hC2_eq]
                  have : 0 ≤ (P ⟨j'.val, by omega⟩).2 * (C.1 - (P ⟨i'.val, by omega⟩).1) :=
                    mul_nonneg (hupper j') (by linarith)
                  linarith
                · have hPj2_eq : (P ⟨j'.val, by omega⟩).2 = 0 := by
                    have hcr_0ij := hP1.1 0 i' j' (Fin.pos_iff_ne_zero.mpr hi0) hij'
                    dsimp at hcr_0ij; rw [h0] at hcr_0ij; dsimp [cross2] at hcr_0ij; rw [hi_0] at hcr_0ij
                    have : (P ⟨i'.val, by omega⟩).1 * (P ⟨j'.val, by omega⟩).2 ≤ 0 := by nlinarith
                    exact le_antisymm (nonpos_of_mul_nonpos_right this hxi_pos) (hupper j')
                  dsimp [cross2]; rw [hi_0, hPj2_eq, hC2_eq]; ring_nf; exact le_rfl
              · have h1 := hcross_0 i'
                have h2 := hcross_B i'
                rw [h0] at h1; rw [hB] at h2
                rcases lt_trichotomy (P ⟨i'.val, by omega⟩).1 0 with hxi_neg | hxi_0 | hxi_pos
                · have hC2_eq : C.2 = 0 := by
                    dsimp [cross2] at h1; rw [hi_0] at h1
                    exact le_antisymm hC (by nlinarith)
                  have hP1_2 : (P ⟨1, by omega⟩).2 = 0 := by
                    by_cases hi1 : i' = ⟨1, by omega⟩
                    · have : (⟨i'.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp [hi1])
                      rw [this] at hi_0; exact hi_0
                    · have hcr := hP1.1 0 ⟨1, by omega⟩ i' (Fin.lt_def.mpr (by dsimp; omega))
                        (Fin.lt_def.mpr (by have := Fin.pos_iff_ne_zero.mpr hi0; have : i'.val ≠ 1 := fun h => hi1 (Fin.ext h); dsimp; omega))
                      dsimp at hcr; rw [h0] at hcr; dsimp [cross2] at hcr; rw [hi_0] at hcr
                      have : (P ⟨1, by omega⟩).2 ≤ 0 := by nlinarith
                      exact le_antisymm this (hupper ⟨1, by omega⟩)
                  have hP1_1 : (P ⟨1, by omega⟩).1 ≤ 0 := by
                    by_cases hi1 : i' = ⟨1, by omega⟩
                    · have : (⟨i'.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp [hi1])
                      rw [this] at hxi_neg; exact le_of_lt hxi_neg
                    · by_contra hgt; push Not at hgt
                      linarith [(hmono_y0 hP1_2 hgt i' (Fin.pos_iff_ne_zero.mpr hi0)).2.1]
                  have hP1_lt : (P ⟨1, by omega⟩).1 < 0 :=
                    lt_of_le_of_ne hP1_1 (fun h => hP01 (by ext; rw [h0]; exact h; rw [h0]; exact hP1_2))
                  have hcr_01C : cross2 (P ⟨1, by omega⟩ - P 0) (C - P 0) = 0 := by
                    rw [h0]; dsimp [cross2]; rw [hP1_2, hC2_eq]; ring
                  have hC1_nn : 0 ≤ C.1 := by
                    rcases hc0.2 hcr_01C with h1' | h2' | h3'
                    · exact False.elim (hP01 h1')
                    · dsimp [C] at h2' ⊢; rw [h2', h0]
                    · rw [h0] at h3'; simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, hP1_2, hC2_eq, mul_zero, add_zero] at h3'
                      nlinarith
                  dsimp [cross2]; rw [hi_0, hC2_eq]
                  have : 0 ≤ (P ⟨j'.val, by omega⟩).2 * (C.1 - (P ⟨i'.val, by omega⟩).1) :=
                    mul_nonneg (hupper j') (by linarith)
                  linarith
                · exact False.elim (hPi0 (by rw [h0]; ext; exact hxi_0; exact hi_0))
                · have hPj2_eq : (P ⟨j'.val, by omega⟩).2 = 0 := by
                    have hcr := hP1.1 0 i' j' (Fin.pos_iff_ne_zero.mpr hi0) hij'
                    dsimp at hcr; rw [h0] at hcr; dsimp [cross2] at hcr; rw [hi_0] at hcr
                    have : (P ⟨i'.val, by omega⟩).1 * (P ⟨j'.val, by omega⟩).2 ≤ 0 := by linarith
                    exact le_antisymm (nonpos_of_mul_nonpos_right this hxi_pos) (hupper j')
                  by_cases hC2_0 : C.2 = 0
                  · dsimp [cross2]; rw [hi_0, hPj2_eq, hC2_0]; ring_nf; exact le_rfl
                  · have hC2_neg : C.2 < 0 := lt_of_le_of_ne hC hC2_0
                    have hPm3_2 : (P ⟨m - 3, by omega⟩).2 = 0 := by
                      have hcr := hP1.1 0 i' ⟨m - 3, by omega⟩ (Fin.pos_iff_ne_zero.mpr hi0)
                        (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij'; have := j'.isLt; have : j'.val ≠ m - 2 := fun h => hjB (Fin.ext h); dsimp at this ⊢; omega))
                      dsimp at hcr; rw [h0] at hcr; dsimp [cross2] at hcr; rw [hi_0] at hcr
                      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hxi_pos) (hupper ⟨m - 3, by omega⟩)
                    have hPm3_le : (P ⟨m - 3, by omega⟩).1 ≤ L := by
                      have hcr := hcB.1; rw [hB] at hcr; dsimp [cross2] at hcr; rw [hPm3_2] at hcr
                      nlinarith
                    have hPm3_lt : (P ⟨m - 3, by omega⟩).1 < L :=
                      lt_of_le_of_ne hPm3_le (fun h => hPBm (by ext; rw [hB]; exact h; rw [hB]; exact hPm3_2))
                    have hP1_2 : (P ⟨1, by omega⟩).2 = 0 := (hanti_y0 hPm3_2 hPm3_lt ⟨1, by omega⟩ (by dsimp; omega)).1
                    have hP1_pos : 0 < (P ⟨1, by omega⟩).1 := by
                      have h0_le_i := (hanti_y0 hPm3_2 hPm3_lt 0 (by dsimp; omega)).2.2 ⟨1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)
                      have hne01 : (P ⟨1, by omega⟩).1 ≠ 0 := by
                        intro h; apply hP01; ext; rw [h0]; exact h; rw [h0]; exact hP1_2
                      have h0_mk : (⟨(0 : Fin (m - 1)).val, by omega⟩ : Fin m) = 0 := Fin.ext (by simp)
                      rw [h0_mk, h0] at h0_le_i
                      exact lt_of_le_of_ne h0_le_i hne01.symm
                    have hij_le : (P ⟨i'.val, by omega⟩).1 ≤ (P ⟨j'.val, by omega⟩).1 :=
                      (hmono_y0 hP1_2 hP1_pos j' (Fin.pos_iff_ne_zero.mpr (by intro h; rw [h] at hij'; exact absurd hij' (Fin.not_lt_zero _)))).2.2 i' (le_of_lt hij')
                    dsimp [cross2]; rw [hi_0, hPj2_eq]; nlinarith
    · let i' : Fin (m - 1) := ⟨i.val, by have := k.isLt; omega⟩
      let j' : Fin (m - 1) := ⟨j.val, by have := k.isLt; omega⟩
      let k' : Fin (m - 1) := ⟨k.val, by exact lt_of_le_of_ne (Nat.le_pred_of_lt k.isLt) (fun h => hk (Fin.ext h))⟩
      exact hP1.1 i' j' k' hij hjk
  · intro hm4 i j k hij hjk hcr hne
    by_cases hk : k = ⟨m - 1, by omega⟩
    · have hk_eq : k = ⟨m - 1, by omega⟩ := hk
      have hk_val : k.val = m - 1 := congrArg Fin.val hk_eq
      have hj : j = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi : i = ⟨m - 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq, hj, hi] at hcr ⊢
      have hcr' : cross2 (C - P ⟨m - 2, by omega⟩) (P ⟨m - 3, by omega⟩ - P ⟨m - 2, by omega⟩) = 0 := by
        dsimp [cross2] at hcr ⊢; linarith
      rcases hcB.2 hcr' with h1 | h2 | h3
      · rw [h1]; norm_num
      · rw [h2]; norm_num
      · dsimp [C] at h3 ⊢
        have h3'' : -(((P ⟨m - 1, by omega⟩).1 - (P ⟨m - 2, by omega⟩).1) * ((P ⟨m - 3, by omega⟩).1 - (P ⟨m - 2, by omega⟩).1) +
            ((P ⟨m - 1, by omega⟩).2 - (P ⟨m - 2, by omega⟩).2) * ((P ⟨m - 3, by omega⟩).2 - (P ⟨m - 2, by omega⟩).2)) =
          ((P ⟨m - 2, by omega⟩).1 - (P ⟨m - 3, by omega⟩).1) * ((P ⟨m - 1, by omega⟩).1 - (P ⟨m - 2, by omega⟩).1) +
            ((P ⟨m - 2, by omega⟩).2 - (P ⟨m - 3, by omega⟩).2) * ((P ⟨m - 1, by omega⟩).2 - (P ⟨m - 2, by omega⟩).2) := by ring
        rw [← h3'']; exact neg_nonneg.mpr h3
    · let i' : Fin (m - 1) := ⟨i.val, by have := k.isLt; omega⟩
      let j' : Fin (m - 1) := ⟨j.val, by have := k.isLt; omega⟩
      let k' : Fin (m - 1) := ⟨k.val, by exact lt_of_le_of_ne (Nat.le_pred_of_lt k.isLt) (fun h => hk (Fin.ext h))⟩
      exact hP1.2 (by omega) i' j' k' hij hjk hcr hne
  · intro j
    have hP_zero : P ⟨(0 : Fin (m - 1)).val, by omega⟩ = (0, 0) := by
      have : (⟨(0 : Fin (m - 1)).val, by omega⟩ : Fin m) = 0 := Fin.ext (by simp)
      rw [this, h0]
    have hP_last : P ⟨m - 2, by omega⟩ = (L, 0) := hB
    apply crossing_segment_eq hL (hupper j) hC
    · have := hcross_0 j; rw [h0] at this; dsimp [cross2] at this ⊢; linarith
    · have := hcross_B j; rw [hB] at this; dsimp [cross2] at this ⊢; linarith
    · rintro ⟨hj0, hC0, hsame⟩
      rcases hsame with ⟨hj_neg, hC_neg⟩ | ⟨hj_gt, hC_gt⟩
      · have hj_ne0 : j ≠ 0 := by
          intro h
          have hj0' : (⟨j.val, by omega⟩ : Fin m) = 0 := Fin.ext (by simp [h])
          rw [hj0', h0] at hj_neg; linarith
        have hj_neB : j ≠ ⟨m - 2, by omega⟩ := by
          intro h
          have hjB' : (⟨j.val, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by simp [h])
          rw [hjB', hB] at hj_neg; linarith
        by_cases hL0 : L = 0
        · have hP1_2 : (P ⟨1, by omega⟩).2 = 0 := by
            by_cases hj1 : j = ⟨1, by omega⟩
            · have : (⟨j.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp [hj1])
              rw [this] at hj0; exact hj0
            · have hcr := hP1.1 0 ⟨1, by omega⟩ j (Fin.lt_def.mpr (by dsimp; omega))
                (Fin.lt_def.mpr (by have := Fin.pos_iff_ne_zero.mpr hj_ne0; have : j.val ≠ 1 := fun h => hj1 (Fin.ext (by simp [h])); dsimp; omega))
              dsimp at hcr; rw [h0] at hcr; dsimp [cross2] at hcr; rw [hj0] at hcr
              have : (P ⟨1, by omega⟩).2 ≤ 0 := by nlinarith only [hcr, hj_neg]
              exact le_antisymm this (hupper ⟨1, by omega⟩)
          have hP1_1 : (P ⟨1, by omega⟩).1 ≤ 0 := by
            by_cases hj1 : j = ⟨1, by omega⟩
            · have : (⟨j.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp [hj1])
              rw [this] at hj_neg; exact le_of_lt hj_neg
            · by_contra hgt; push Not at hgt
              have hmono_le := (hmono_y0 hP1_2 hgt j (Fin.pos_iff_ne_zero.mpr hj_ne0)).2.1
              linarith only [hmono_le, hj_neg, hgt]
          have hP1_lt : (P ⟨1, by omega⟩).1 < 0 :=
            lt_of_le_of_ne hP1_1 (fun h => hP01 ((Prod.ext h hP1_2).trans h0.symm))
          have hcr_01C : cross2 (P ⟨1, by omega⟩ - P 0) (C - P 0) = 0 := by
            rw [h0]; dsimp [cross2]; rw [hP1_2, hC0]; ring
          rcases hc0.2 hcr_01C with h1 | h2 | h3
          · exact hP01 h1
          · rw [h0] at h2; have := congrArg Prod.fst h2; simp at this; linarith
          · rw [h0] at h3
            simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, hP1_2, hC0, mul_zero, add_zero] at h3
            nlinarith only [h3, hP1_lt, hC_neg]
        · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
          have hP1_2 : (P ⟨1, by omega⟩).2 = 0 := by
            by_cases hj1 : j = ⟨1, by omega⟩
            · have : (⟨j.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp [hj1])
              rw [this] at hj0; exact hj0
            · have hcr := hP1.1 0 ⟨1, by omega⟩ j (Fin.lt_def.mpr (by dsimp; omega))
                (Fin.lt_def.mpr (by have := Fin.pos_iff_ne_zero.mpr hj_ne0; have : j.val ≠ 1 := fun h => hj1 (Fin.ext (by simp [h])); dsimp; omega))
              dsimp at hcr; rw [h0] at hcr; dsimp [cross2] at hcr; rw [hj0] at hcr
              have : (P ⟨1, by omega⟩).2 ≤ 0 := by nlinarith
              exact le_antisymm this (hupper ⟨1, by omega⟩)
          have hP1_1 : (P ⟨1, by omega⟩).1 ≤ 0 := by
            by_cases hj1 : j = ⟨1, by omega⟩
            · have : (⟨j.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp [hj1])
              rw [this] at hj_neg; exact le_of_lt hj_neg
            · by_contra hgt; push Not at hgt
              linarith [(hmono_y0 hP1_2 hgt j (Fin.pos_iff_ne_zero.mpr hj_ne0)).2.1]
          have hP1_lt : (P ⟨1, by omega⟩).1 < 0 := by
            refine lt_of_le_of_ne hP1_1 (fun h => hP01 (by rw [h0]; ext; exact h; exact hP1_2))
          have hcr_01C : cross2 (P ⟨1, by omega⟩ - P 0) (C - P 0) = 0 := by
            rw [h0]; dsimp [cross2]; rw [hP1_2, hC0]; ring
          rcases hc0.2 hcr_01C with h1 | h2 | h3
          · exact hP01 h1
          · rw [h0] at h2; have := congrArg Prod.fst h2; simp at this; linarith
          · rw [h0] at h3
            simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, hP1_2, hC0, mul_zero, add_zero] at h3
            nlinarith only [h3, hP1_lt, hC_neg]
      · have hj_ne0 : j ≠ 0 := by
          intro h
          have hj0' : (⟨j.val, by omega⟩ : Fin m) = 0 := Fin.ext (by simp [h])
          rw [hj0', h0] at hj_gt; linarith
        have hj_neB : j ≠ ⟨m - 2, by omega⟩ := by
          intro h
          have hjB' : (⟨j.val, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by simp [h])
          rw [hjB', hB] at hj_gt; linarith
        by_cases hL0 : L = 0
        · have hPm3_2 : (P ⟨m - 3, by omega⟩).2 = 0 := by
            by_cases hjB : j = ⟨m - 3, by omega⟩
            · have : (⟨j.val, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := Fin.ext (by simp [hjB])
              rw [this] at hj0; exact hj0
            · have hcr := hP1.1 j ⟨m - 3, by omega⟩ ⟨m - 2, by omega⟩
                (Fin.lt_def.mpr (by have := j.isLt; have : j.val ≠ m - 2 := fun h => hj_neB (Fin.ext h); have : j.val ≠ m - 3 := fun h => hjB (Fin.ext h); dsimp; omega))
                (Fin.lt_def.mpr (by dsimp; omega))
              dsimp at hcr; rw [hP_last, hL0] at hcr; dsimp [cross2] at hcr; rw [hj0] at hcr
              have : (P ⟨m - 3, by omega⟩).2 ≤ 0 := by nlinarith
              exact le_antisymm this (hupper ⟨m - 3, by omega⟩)
          have hPm3_1 : 0 ≤ (P ⟨m - 3, by omega⟩).1 := by
            by_cases hjB : j = ⟨m - 3, by omega⟩
            · have : (⟨j.val, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := Fin.ext (by simp [hjB])
              rw [this] at hj_gt; linarith
            · by_contra hlt; push Not at hlt
              have hj_lt1 : j.val < m - 1 := j.isLt
              have hj_ne1 : j.val ≠ m - 2 := fun h => hj_neB (Fin.ext (by simp [h]))
              have hj_le_m3 : j.val ≤ m - 3 := by omega
              linarith [(hanti_y0 hPm3_2 (by linarith) j hj_le_m3).2.1]
          have hPm3_gt : 0 < (P ⟨m - 3, by omega⟩).1 :=
            lt_of_le_of_ne hPm3_1 (fun h => hPBm (by ext; rw [hB, hL0]; exact h.symm; rw [hB, hL0]; exact hPm3_2))
          have hcr_CBm : cross2 (C - P ⟨m - 2, by omega⟩) (P ⟨m - 3, by omega⟩ - P ⟨m - 2, by omega⟩) = 0 := by
            rw [hB, hL0]; dsimp [cross2]; rw [hPm3_2, hC0]; ring
          rcases hcB.2 hcr_CBm with h1 | h2 | h3
          · rw [hB, hL0] at h1; have := congrArg Prod.fst h1; simp at this; linarith
          · exact hPBm h2
          · rw [hB, hL0] at h3
            simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, hPm3_2, hC0, mul_zero, add_zero] at h3
            nlinarith
        · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
          have hPm3_2 : (P ⟨m - 3, by omega⟩).2 = 0 := by
            by_cases hjB : j = ⟨m - 3, by omega⟩
            · have : (⟨j.val, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := Fin.ext (by simp [hjB])
              rw [this] at hj0; exact hj0
            · have hj_lt1 : j.val < m - 1 := j.isLt
              have hj_ne1 : j.val ≠ m - 2 := fun h => hj_neB (Fin.ext (by simp [h]))
              have hj_ne2 : j.val ≠ m - 3 := fun h => hjB (Fin.ext (by simp [h]))
              have hj_lt_m3 : j < ⟨m - 3, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
              have hcr := hP1.1 j ⟨m - 3, by omega⟩ ⟨m - 2, by omega⟩ hj_lt_m3 (Fin.lt_def.mpr (by dsimp; omega))
              dsimp at hcr; rw [hP_last] at hcr; dsimp [cross2] at hcr; rw [hj0] at hcr
              have : (P ⟨m - 3, by omega⟩).2 ≤ 0 := by nlinarith
              exact le_antisymm this (hupper ⟨m - 3, by omega⟩)
          have hPm3_1 : L ≤ (P ⟨m - 3, by omega⟩).1 := by
            by_cases hjB : j = ⟨m - 3, by omega⟩
            · have : (⟨j.val, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := Fin.ext (by simp [hjB])
              rw [this] at hj_gt; linarith
            · by_contra hlt; push Not at hlt
              have hj_lt1 : j.val < m - 1 := j.isLt
              have hj_ne1 : j.val ≠ m - 2 := fun h => hj_neB (Fin.ext (by simp [h]))
              have hj_le_m3 : j.val ≤ m - 3 := by omega
              linarith [(hanti_y0 hPm3_2 hlt j hj_le_m3).2.1]
          have hPm3_gt : L < (P ⟨m - 3, by omega⟩).1 :=
            lt_of_le_of_ne hPm3_1 (fun h => hPBm (by ext; rw [hB]; exact h.symm; rw [hB]; exact hPm3_2))
          have hcr_CBm : cross2 (C - P ⟨m - 2, by omega⟩) (P ⟨m - 3, by omega⟩ - P ⟨m - 2, by omega⟩) = 0 := by
            rw [hB]; dsimp [cross2]; rw [hPm3_2, hC0]; ring
          rcases hcB.2 hcr_CBm with h1 | h2 | h3
          · rw [hB] at h1; have := congrArg Prod.fst h1; simp at this; linarith
          · exact hPBm h2
          · rw [hB] at h3
            simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, hPm3_2, hC0, mul_zero, add_zero] at h3
            nlinarith

private lemma stewart_sq (A B Q : ℝ × ℝ) (t : ℝ) :
    let X : ℝ × ℝ := ((1 - t) * A.1 + t * B.1, (1 - t) * A.2 + t * B.2)
    pdist2 X Q ^ 2 = (1 - t) * pdist2 A Q ^ 2 + t * pdist2 B Q ^ 2 - t * (1 - t) * pdist2 A B ^ 2 := by
  dsimp; rw [sq_pdist2, sq_pdist2, sq_pdist2, sq_pdist2]; ring

private noncomputable def rotAround (B C : ℝ × ℝ) (θ : ℝ) : ℝ × ℝ :=
  (B.1 + (C.1 - B.1) * Real.cos θ - (C.2 - B.2) * Real.sin θ,
   B.2 + (C.1 - B.1) * Real.sin θ + (C.2 - B.2) * Real.cos θ)

private lemma pdist2_rotAround (B C : ℝ × ℝ) (θ : ℝ) :
    pdist2 (rotAround B C θ) B = pdist2 C B := by
  dsimp [pdist2, rotAround]; congr 1
  have h1 : (B.1 + (C.1 - B.1) * Real.cos θ - (C.2 - B.2) * Real.sin θ - B.1) ^ 2 +
      (B.2 + (C.1 - B.1) * Real.sin θ + (C.2 - B.2) * Real.cos θ - B.2) ^ 2 =
      ((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one]

private lemma convex_cycle_realization_three {X : Type*} [PseudoMetricSpace X]
    (f : Fin 3 → X) :
    ∃ P : Fin 3 → ℝ × ℝ,
      IsGoodConvex P ∧
      (∀ i : Fin 3, pdist2 (P i) (P ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) =
        dist (f i) (f ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i j : Fin 3, dist (f i) (f j) ≤ pdist2 (P i) (P j)) := by
  let a := dist (f 0) (f 1)
  let b := dist (f 1) (f 2)
  let L := dist (f 0) (f 2)
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hL : 0 ≤ L := dist_nonneg
  obtain ⟨x, y, hy, hax, hbx⟩ := exists_triangle_upper ha hb hL
    (dist_triangle (f 0) (f 1) (f 2))
    (by simpa [a, b, L, dist_comm] using dist_triangle (f 0) (f 2) (f 1))
    (by simpa [a, b, L, dist_comm, add_comm] using dist_triangle (f 1) (f 0) (f 2))
  let P : Fin 3 → ℝ × ℝ := fun i => match i with
    | 0 => (0, 0)
    | 1 => (x, y)
    | 2 => (L, 0)
  have h02 : pdist2 (P 0) (P 2) = L := by
    dsimp [P]; simp only [pdist2, zero_sub, neg_sq, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [Real.sqrt_sq hL]
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> try (exfalso; revert hij hjk; decide)
    dsimp [P, cross2]; nlinarith
  · intro hm4; omega
  · intro i; fin_cases i
    · dsimp [P]; simpa using hax
    · dsimp [P]; simpa [pdist2_comm] using hbx
    · change pdist2 (P 2) (P 0) = dist (f 2) (f 0); rw [pdist2_comm, h02, dist_comm]
  · intro i j; fin_cases i <;> fin_cases j
    · simp [P, pdist2_self]
    · dsimp [P]; rw [hax]
    · exact le_of_eq h02.symm
    · dsimp [P]; rw [pdist2_comm, hax, dist_comm]
    · simp [P, pdist2_self]
    · dsimp [P]; rw [pdist2_comm, hbx]
    · exact le_of_eq (by rw [pdist2_comm, h02, dist_comm]; rfl)
    · dsimp [P]; rw [hbx, dist_comm]
    · simp [P, pdist2_self]

private lemma cycl4_crossing_zh {X : Type*} [PseudoMetricSpace X]
    (hX : IsZeroHyperbolic X)
    {x y z w : X} {x' y' z' w' : ℝ × ℝ} {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcross : ((1 - s) * x'.1 + s * z'.1, (1 - s) * x'.2 + s * z'.2) =
      ((1 - t) * y'.1 + t * w'.1, (1 - t) * y'.2 + t * w'.2))
    (hxy : dist x y ≤ pdist2 x' y') (hyz : dist y z ≤ pdist2 y' z')
    (hzw : dist z w ≤ pdist2 z' w') (hwx : dist w x ≤ pdist2 w' x')
    (hxz : pdist2 x' z' ≤ dist x z) :
    dist y w ≤ pdist2 y' w' := by
  let p' : ℝ × ℝ := ((1 - s) * x'.1 + s * z'.1, (1 - s) * x'.2 + s * z'.2)
  have hxp : pdist2 x' p' = s * pdist2 x' z' := by
    dsimp [p', pdist2]
    rw [show (x'.1 - ((1 - s) * x'.1 + s * z'.1)) ^ 2 + (x'.2 - ((1 - s) * x'.2 + s * z'.2)) ^ 2 =
        s ^ 2 * ((x'.1 - z'.1) ^ 2 + (x'.2 - z'.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0]
  have hpz : pdist2 p' z' = (1 - s) * pdist2 x' z' := by
    dsimp [p', pdist2]
    rw [show (((1 - s) * x'.1 + s * z'.1) - z'.1) ^ 2 + (((1 - s) * x'.2 + s * z'.2) - z'.2) ^ 2 =
        (1 - s) ^ 2 * ((x'.1 - z'.1) ^ 2 + (x'.2 - z'.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg (1 - s)), Real.sqrt_sq (by linarith)]
  have hyp : pdist2 y' p' = t * pdist2 y' w' := by
    dsimp [p']; rw [hcross]; dsimp [pdist2]
    rw [show (y'.1 - ((1 - t) * y'.1 + t * w'.1)) ^ 2 + (y'.2 - ((1 - t) * y'.2 + t * w'.2)) ^ 2 =
        t ^ 2 * ((y'.1 - w'.1) ^ 2 + (y'.2 - w'.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]
  have hpw : pdist2 p' w' = (1 - t) * pdist2 y' w' := by
    dsimp [p']; rw [hcross]; dsimp [pdist2]
    rw [show (((1 - t) * y'.1 + t * w'.1) - w'.1) ^ 2 + (((1 - t) * y'.2 + t * w'.2) - w'.2) ^ 2 =
        (1 - t) ^ 2 * ((y'.1 - w'.1) ^ 2 + (y'.2 - w'.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg (1 - t)), Real.sqrt_sq (by linarith)]
  have h1 : pdist2 x' y' + pdist2 z' w' ≤ pdist2 x' z' + pdist2 y' w' := by
    have ha := pdist2_triangle x' p' y'
    have hb := pdist2_triangle z' p' w'
    rw [pdist2_comm p' y'] at ha
    rw [pdist2_comm z' p'] at hb
    linarith
  have h2 : pdist2 x' w' + pdist2 y' z' ≤ pdist2 x' z' + pdist2 y' w' := by
    have ha := pdist2_triangle x' p' w'
    have hb := pdist2_triangle y' p' z'
    linarith
  have hzh := hX x z y w
  rw [dist_comm w x, pdist2_comm w' x'] at hwx
  rw [dist_comm z y] at hzh
  have hmax : max (dist x y + dist z w) (dist x w + dist y z) ≤ pdist2 x' z' + pdist2 y' w' := by
    rw [max_le_iff]; constructor <;> linarith
  linarith

namespace CandidateGluing

private noncomputable def crossDist (L : ℝ) (u v : ℝ × ℝ) : ℝ :=
  if (0 < v.2 - u.2 ∧ 0 ≤ v.2 * u.1 - u.2 * v.1 ∧ v.2 * u.1 - u.2 * v.1 ≤ L * (v.2 - u.2)) ∨
     (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max u.1 v.1 ∧ min u.1 v.1 ≤ L)
  then pdist2 u v
  else min (pdist2 u (0, 0) + pdist2 (0, 0) v) (pdist2 u (L, 0) + pdist2 (L, 0) v)

private lemma pdist2_zero_le_sum {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2)
    (hneg : v.2 * u.1 - u.2 * v.1 ≤ 0) (hnot0 : ¬ (u.2 = 0 ∧ v.2 = 0))
    {t : ℝ} (ht : 0 ≤ t) :
    pdist2 u (0, 0) + pdist2 (0, 0) v ≤ pdist2 u (t, 0) + pdist2 (t, 0) v := by
  by_cases hu0 : pdist2 u (0, 0) = 0
  · have hu_eq : u = (0, 0) := by
      have hsq := sq_pdist2 u (0, 0); rw [hu0, zero_pow (by norm_num)] at hsq
      exact Prod.ext (by nlinarith [sq_nonneg u.1, sq_nonneg u.2]) (by nlinarith [sq_nonneg u.1, sq_nonneg u.2])
    rw [hu_eq, pdist2_self, zero_add]
    exact pdist2_triangle (0, 0) (t, 0) v
  by_cases hv0 : pdist2 (0, 0) v = 0
  · have hv_eq : v = (0, 0) := by
      have hsq := sq_pdist2 (0, 0) v; rw [hv0, zero_pow (by norm_num)] at hsq
      exact Prod.ext (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]) (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
    rw [hv_eq, pdist2_self, add_zero]
    exact pdist2_triangle u (t, 0) (0, 0)
  have hdu : 0 < pdist2 u (0, 0) := lt_of_le_of_ne (pdist2_nonneg _ _) (Ne.symm hu0)
  have hdv : 0 < pdist2 (0, 0) v := lt_of_le_of_ne (pdist2_nonneg _ _) (Ne.symm hv0)
  have h1 : ∀ (a : ℝ × ℝ), pdist2 a (0, 0) ^ 2 - t * a.1 ≤ pdist2 a (0, 0) * pdist2 a (t, 0) := by
    intro a
    by_cases hle : pdist2 a (0, 0) ^ 2 - t * a.1 ≤ 0
    · exact le_trans hle (mul_nonneg (pdist2_nonneg _ _) (pdist2_nonneg _ _))
    · push_neg at hle
      have hsq : (pdist2 a (0, 0) ^ 2 - t * a.1) ^ 2 ≤ (pdist2 a (0, 0) * pdist2 a (t, 0)) ^ 2 := by
        rw [mul_pow, sq_pdist2, sq_pdist2]
        nlinarith [sq_nonneg (t * a.2)]
      nlinarith [mul_nonneg (pdist2_nonneg a (0, 0)) (pdist2_nonneg a (t, 0))]
  have h1u := h1 u
  have h1v := h1 v
  rw [pdist2_comm v (0, 0), pdist2_comm v (t, 0)] at h1v
  have hcross : pdist2 (0, 0) v * u.1 + pdist2 u (0, 0) * v.1 ≤ 0 := by
    rcases le_or_gt u.1 0 with hu1 | hu1 <;> rcases le_or_gt v.1 0 with hv1 | hv1
    · nlinarith [pdist2_nonneg u (0, 0), pdist2_nonneg (0, 0) v]
    · have hprod : pdist2 u (0, 0) * v.1 ≤ pdist2 (0, 0) v * (-u.1) := by
        have hsq : (pdist2 u (0, 0) * v.1) ^ 2 ≤ (pdist2 (0, 0) v * (-u.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist2, sq_pdist2]
          have hmul : 0 ≤ (v.2 * (-u.1)) ^ 2 - ((-u.2) * v.1) ^ 2 := by
            have ha : 0 ≤ v.2 * (-u.1) - (-u.2) * v.1 := by linarith
            have hb : 0 ≤ v.2 * (-u.1) + (-u.2) * v.1 := by nlinarith
            nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist2_nonneg (0, 0) v) (by linarith : 0 ≤ -u.1),
          mul_nonneg (pdist2_nonneg u (0, 0)) (le_of_lt hv1)]
      linarith
    · have hprod : pdist2 (0, 0) v * u.1 ≤ pdist2 u (0, 0) * (-v.1) := by
        have hsq : (pdist2 (0, 0) v * u.1) ^ 2 ≤ (pdist2 u (0, 0) * (-v.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist2, sq_pdist2]
          have hmul : 0 ≤ ((-u.2) * (-v.1)) ^ 2 - (v.2 * u.1) ^ 2 := by
            have ha : 0 ≤ (-u.2) * (-v.1) - v.2 * u.1 := by linarith
            have hb : 0 ≤ (-u.2) * (-v.1) + v.2 * u.1 := by nlinarith
            nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist2_nonneg u (0, 0)) (by linarith : 0 ≤ -v.1),
          mul_nonneg (pdist2_nonneg (0, 0) v) (le_of_lt hu1)]
      linarith
    · exfalso; apply hnot0
      have h1' : v.2 * u.1 = 0 := by nlinarith
      have h2' : (-u.2) * v.1 = 0 := by nlinarith
      exact ⟨by nlinarith [mul_eq_zero.mp h2'], by nlinarith [mul_eq_zero.mp h1']⟩
  have hmul : pdist2 (0, 0) v * pdist2 u (0, 0) * (pdist2 u (0, 0) + pdist2 (0, 0) v) ≤
      pdist2 (0, 0) v * pdist2 u (0, 0) * (pdist2 u (t, 0) + pdist2 (t, 0) v) := by
    have ha := mul_le_mul_of_nonneg_left h1u (le_of_lt hdv)
    have hb := mul_le_mul_of_nonneg_left h1v (le_of_lt hdu)
    nlinarith
  exact le_of_mul_le_mul_left hmul (mul_pos hdv hdu)

private lemma pdist2_collinear_add {u v w : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : w = ((1 - s) * u.1 + s * v.1, (1 - s) * u.2 + s * v.2)) :
    pdist2 u w + pdist2 w v = pdist2 u v := by
  have h1 : pdist2 u w = s * pdist2 u v := by
    rw [hw]; dsimp [pdist2]
    rw [show (u.1 - ((1 - s) * u.1 + s * v.1)) ^ 2 + (u.2 - ((1 - s) * u.2 + s * v.2)) ^ 2 =
        s ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0]
  have h2 : pdist2 w v = (1 - s) * pdist2 u v := by
    rw [hw]; dsimp [pdist2]
    rw [show (((1 - s) * u.1 + s * v.1) - v.1) ^ 2 + (((1 - s) * u.2 + s * v.2) - v.2) ^ 2 =
        (1 - s) ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg (1 - s)), Real.sqrt_sq (by linarith)]
  rw [h1, h2]; ring

private lemma crossDist_le_via {L : ℝ} (hL : 0 ≤ L) {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2)
    {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ L) :
    crossDist L u v ≤ pdist2 u (t, 0) + pdist2 (t, 0) v := by
  dsimp [crossDist]
  split_ifs with h
  · exact pdist2_triangle u (t, 0) v
  · rw [min_le_iff]
    by_cases h0 : u.2 = 0 ∧ v.2 = 0
    · have hnot : ¬ (0 ≤ max u.1 v.1 ∧ min u.1 v.1 ≤ L) := fun h' => h (Or.inr ⟨h0.1, h0.2, h'.1, h'.2⟩)
      have hu0 : u.2 = 0 := h0.1
      have hv0 : v.2 = 0 := h0.2
      have hpu : ∀ a : ℝ, pdist2 u (a, 0) = |u.1 - a| := fun a => by
        dsimp [pdist2]; rw [hu0, sub_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      have hpv : ∀ a : ℝ, pdist2 (a, 0) v = |a - v.1| := fun a => by
        dsimp [pdist2]; rw [hv0, zero_sub, neg_sq, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      rw [hpu 0, hpv 0, hpu L, hpv L, hpu t, hpv t]
      rcases not_and_or.mp hnot with hmax | hmin
      · left
        have hu_neg : u.1 < 0 := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hmax)
        have hv_neg : v.1 < 0 := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hmax)
        rw [sub_zero, zero_sub, abs_neg, abs_of_neg hu_neg, abs_of_neg hv_neg,
          abs_of_neg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · right
        have hu_gt : L < u.1 := lt_of_lt_of_le (lt_of_not_ge hmin) (min_le_left _ _)
        have hv_gt : L < v.1 := lt_of_lt_of_le (lt_of_not_ge hmin) (min_le_right _ _)
        rw [abs_of_pos (by linarith), abs_of_neg (by linarith),
          abs_of_pos (by linarith), abs_of_neg (by linarith)]
        linarith
    · have hpos : 0 < v.2 - u.2 := by
        rcases lt_or_eq_of_le hu with hu' | hu' <;> rcases lt_or_eq_of_le hv with hv' | hv'
        · linarith
        · linarith
        · linarith
        · exfalso; exact h0 ⟨hu', hv'.symm⟩
      have hnot : ¬ (0 ≤ v.2 * u.1 - u.2 * v.1 ∧ v.2 * u.1 - u.2 * v.1 ≤ L * (v.2 - u.2)) :=
        fun h' => h (Or.inl ⟨hpos, h'.1, h'.2⟩)
      rcases lt_or_ge (v.2 * u.1 - u.2 * v.1) 0 with hneg | hge
      · left; exact pdist2_zero_le_sum hu hv (le_of_lt hneg) h0 ht0
      · right
        have hgt : L * (v.2 - u.2) < v.2 * u.1 - u.2 * v.1 := lt_of_not_ge (fun hle => hnot ⟨hge, hle⟩)
        have hL_eq : ∀ a : ℝ × ℝ, pdist2 a (L, 0) = pdist2 (L - a.1, a.2) (0, 0) := fun a => by
          dsimp [pdist2]; rw [show (a.1 - L) ^ 2 + (a.2 - 0) ^ 2 = (L - a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 by ring]
        have hL_eq' : ∀ a : ℝ × ℝ, pdist2 (L, 0) a = pdist2 (0, 0) (L - a.1, a.2) := fun a => by
          rw [pdist2_comm, hL_eq, pdist2_comm]
        have ht_eq : ∀ a : ℝ × ℝ, pdist2 a (t, 0) = pdist2 (L - a.1, a.2) (L - t, 0) := fun a => by
          dsimp [pdist2]; rw [show (a.1 - t) ^ 2 + (a.2 - 0) ^ 2 = (L - a.1 - (L - t)) ^ 2 + (a.2 - 0) ^ 2 by ring]
        have ht_eq' : ∀ a : ℝ × ℝ, pdist2 (t, 0) a = pdist2 (L - t, 0) (L - a.1, a.2) := fun a => by
          rw [pdist2_comm, ht_eq, pdist2_comm]
        rw [hL_eq u, hL_eq' v, ht_eq u, ht_eq' v]
        exact pdist2_zero_le_sum (u := (L - u.1, u.2)) (v := (L - v.1, v.2)) hu hv
          (by dsimp; linarith) h0 (by linarith)

private lemma crossDist_exists_via {L : ℝ} (hL : 0 ≤ L) {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧ crossDist L u v = pdist2 u (t, 0) + pdist2 (t, 0) v := by
  dsimp [crossDist]
  split_ifs with h
  · rcases h with ⟨hpos, h0, hL'⟩ | ⟨hu0, hv0, hmax, hmin⟩
    · let t : ℝ := (v.2 * u.1 - u.2 * v.1) / (v.2 - u.2)
      let s : ℝ := -u.2 / (v.2 - u.2)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hpos)
      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hw : (t, (0 : ℝ)) = ((1 - s) * u.1 + s * v.1, (1 - s) * u.2 + s * v.2) := by
        dsimp [t, s]; ext <;> field_simp <;> ring
      refine ⟨t, div_nonneg h0 (le_of_lt hpos), (div_le_iff₀ hpos).mpr hL', ?_⟩
      exact (pdist2_collinear_add hs0 hs1 hw).symm
    · let t : ℝ := max 0 (min u.1 v.1)
      have ht0 : 0 ≤ t := le_max_left _ _
      have htL : t ≤ L := max_le hL hmin
      refine ⟨t, ht0, htL, ?_⟩
      have hpu : pdist2 u (t, 0) = |u.1 - t| := by
        dsimp [pdist2]; rw [hu0, sub_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      have hpv : pdist2 (t, 0) v = |t - v.1| := by
        dsimp [pdist2]; rw [hv0, zero_sub, neg_sq, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      have hpuv : pdist2 u v = |u.1 - v.1| := by
        dsimp [pdist2]; rw [hu0, hv0, sub_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      rw [hpu, hpv, hpuv]
      rcases le_total u.1 v.1 with huv | huv
      · have ht_eq : t = max 0 u.1 := by dsimp [t]; rw [min_eq_left huv]
        have hv1 : 0 ≤ v.1 := by rwa [max_eq_right huv] at hmax
        rw [ht_eq]
        rcases le_or_gt u.1 0 with hu1 | hu1
        · rw [max_eq_left hu1, sub_zero, zero_sub, abs_neg, abs_of_nonpos hu1, abs_of_nonneg hv1,
            abs_of_nonpos (by linarith)]; ring
        · rw [max_eq_right (le_of_lt hu1), sub_self, abs_zero, zero_add,
            abs_of_nonpos (by linarith : u.1 - v.1 ≤ 0)]
      · have ht_eq : t = max 0 v.1 := by dsimp [t]; rw [min_eq_right huv]
        have hu1 : 0 ≤ u.1 := by rwa [max_eq_left huv] at hmax
        rw [ht_eq]
        rcases le_or_gt v.1 0 with hv1 | hv1
        · rw [max_eq_left hv1, sub_zero, zero_sub, abs_neg, abs_of_nonneg hu1, abs_of_nonpos hv1,
            abs_of_nonneg (by linarith)]; ring
        · rw [max_eq_right (le_of_lt hv1), sub_self, abs_zero, add_zero,
            abs_of_nonneg (by linarith : 0 ≤ u.1 - v.1)]
  · rcases le_total (pdist2 u (0, 0) + pdist2 (0, 0) v) (pdist2 u (L, 0) + pdist2 (L, 0) v) with hle | hle
    · exact ⟨0, le_rfl, hL, min_eq_left hle⟩
    · exact ⟨L, hL, le_rfl, min_eq_right hle⟩

private structure GluedPlane (L : ℝ) (hL : 0 ≤ L) where
  side : Bool
  pt : ℝ × ℝ
  hy : if side then 0 ≤ pt.2 else pt.2 ≤ 0

private noncomputable def gluedDist {L : ℝ} {hL : 0 ≤ L} (a b : GluedPlane L hL) : ℝ :=
  if a.side = b.side then pdist2 a.pt b.pt
  else if a.side = false then crossDist L a.pt b.pt
  else crossDist L b.pt a.pt

private lemma gluedDist_self {L : ℝ} {hL : 0 ≤ L} (a : GluedPlane L hL) : gluedDist a a = 0 := by
  simp [gluedDist, pdist2_self]

private lemma gluedDist_comm {L : ℝ} {hL : 0 ≤ L} (a b : GluedPlane L hL) :
    gluedDist a b = gluedDist b a := by
  dsimp [gluedDist]
  cases ha : a.side <;> cases hb : b.side <;> simp [pdist2_comm]

private lemma gluedDist_triangle {L : ℝ} {hL : 0 ≤ L} (a b c : GluedPlane L hL) :
    gluedDist a c ≤ gluedDist a b + gluedDist b c := by
  have hy_false : ∀ x : GluedPlane L hL, x.side = false → x.pt.2 ≤ 0 := fun x hx => by
    have h := x.hy; rw [hx] at h; dsimp at h; exact h
  have hy_true : ∀ x : GluedPlane L hL, x.side = true → 0 ≤ x.pt.2 := fun x hx => by
    have h := x.hy; rw [hx] at h; dsimp at h; exact h
  cases ha : a.side <;> cases hb : b.side <;> cases hc : c.side
  · simp [gluedDist, ha, hb, hc]; exact pdist2_triangle _ _ _
  · simp only [gluedDist, ha, hb, hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht0, htL, h⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true c hc)
    rw [h]
    exact le_trans (crossDist_le_via hL (hy_false a ha) (hy_true c hc) ht0 htL)
      (by linarith [pdist2_triangle a.pt b.pt (t, 0)])
  · simp [gluedDist, ha, hb, hc]
    obtain ⟨t1, _, _, h1⟩ := crossDist_exists_via hL (hy_false a ha) (hy_true b hb)
    obtain ⟨t2, _, _, h2⟩ := crossDist_exists_via hL (hy_false c hc) (hy_true b hb)
    rw [pdist2_comm (t2, 0) b.pt, pdist2_comm c.pt (t2, 0)] at h2
    rw [h1, h2]
    have htri1 := pdist2_triangle a.pt (t1, 0) c.pt
    have htri2 := pdist2_triangle (t1, 0) b.pt (t2, 0)
    have htri3 := pdist2_triangle (t1, 0) (t2, 0) c.pt
    linarith
  · simp only [gluedDist, ha, hb, hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht0, htL, h⟩ := crossDist_exists_via hL (hy_false a ha) (hy_true b hb)
    rw [h]
    exact le_trans (crossDist_le_via hL (hy_false a ha) (hy_true c hc) ht0 htL)
      (by linarith [pdist2_triangle (t, 0) b.pt c.pt])
  · simp only [gluedDist, ha, hb, hc, Bool.true_eq_false, ↓reduceIte]
    obtain ⟨t, ht0, htL, h⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true a ha)
    rw [h]
    exact le_trans (crossDist_le_via hL (hy_false c hc) (hy_true a ha) ht0 htL)
      (by linarith [pdist2_triangle c.pt b.pt (t, 0), pdist2_comm c.pt b.pt, pdist2_comm c.pt (t, 0), pdist2_comm (t, 0) a.pt])
  · simp [gluedDist, ha, hb, hc]
    obtain ⟨t1, _, _, h1⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true a ha)
    obtain ⟨t2, _, _, h2⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true c hc)
    rw [pdist2_comm (t1, 0) a.pt, pdist2_comm b.pt (t1, 0)] at h1
    rw [h1, h2]
    have htri1 := pdist2_triangle a.pt (t1, 0) c.pt
    have htri2 := pdist2_triangle (t1, 0) b.pt (t2, 0)
    have htri3 := pdist2_triangle (t1, 0) (t2, 0) c.pt
    linarith
  · simp only [gluedDist, ha, hb, hc, Bool.true_eq_false, ↓reduceIte]
    obtain ⟨t, ht0, htL, h⟩ := crossDist_exists_via hL (hy_false c hc) (hy_true b hb)
    rw [h]
    exact le_trans (crossDist_le_via hL (hy_false c hc) (hy_true a ha) ht0 htL)
      (by linarith [pdist2_triangle (t, 0) b.pt a.pt, pdist2_comm b.pt a.pt, pdist2_comm (t, 0) a.pt])
  · simp [gluedDist, ha, hb, hc]; exact pdist2_triangle _ _ _

private noncomputable instance gluedPlanePseudoMetric (L : ℝ) (hL : 0 ≤ L) :
    PseudoMetricSpace (GluedPlane L hL) where
  dist := gluedDist
  dist_self := gluedDist_self
  dist_comm := gluedDist_comm
  dist_triangle := gluedDist_triangle

private lemma pdist2_le_crossDist {L : ℝ} (hL : 0 ≤ L) {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2) :
    pdist2 u v ≤ crossDist L u v := by
  obtain ⟨t, _, _, h⟩ := crossDist_exists_via hL hu hv
  rw [h]; exact pdist2_triangle u (t, 0) v

private lemma rot_opposite_ray_le {u b d : ℝ × ℝ} (hu : 0 ≤ u.2) (hb : 0 ≤ b.2) (hd : d.2 ≤ 0)
    (hb0 : 0 < pdist2 b (0, 0))
    (hbd : b.2 * d.1 - d.2 * b.1 < 0) (hud : 0 < u.2 * d.1 - d.2 * u.1) :
    let s := pdist2 d (0, 0) / pdist2 b (0, 0)
    let d' : ℝ × ℝ := (-s * b.1, -s * b.2)
    pdist2 u d' ≤ pdist2 u d := by
  intro s d'
  have hd'_norm : pdist2 d' (0, 0) = pdist2 d (0, 0) := by
    dsimp [d', s, pdist2]
    rw [show (- (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1 - 0) ^ 2 +
        (- (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.2 - 0) ^ 2 =
        (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hb0' : Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) ≠ 0 := ne_of_gt hb0
    field_simp
  have hdot : u.1 * d.1 + u.2 * d.2 ≤ u.1 * d'.1 + u.2 * d'.2 := by
    dsimp [d', s]
    have hmul : pdist2 b (0, 0) * (u.1 * d.1 + u.2 * d.2) ≤
        pdist2 d (0, 0) * -(u.1 * b.1 + u.2 * b.2) := by
      by_cases hd0 : pdist2 d (0, 0) = 0
      · have hd_eq : d = (0, 0) := by
          have hsq := sq_pdist2 d (0, 0); rw [hd0, zero_pow (by norm_num)] at hsq
          exact Prod.ext (by nlinarith [sq_nonneg d.1, sq_nonneg d.2]) (by nlinarith [sq_nonneg d.1, sq_nonneg d.2])
        rw [hd_eq, pdist2_self]; simp
      · have hd_pos : 0 < pdist2 d (0, 0) := lt_of_le_of_ne (pdist2_nonneg _ _) (Ne.symm hd0)
        rcases le_or_gt (u.1 * d.1 + u.2 * d.2) 0 with hud_dot | hud_dot
        · rcases le_or_gt (u.1 * b.1 + u.2 * b.2) 0 with hub_dot | hub_dot
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb0) hud_dot)
              (mul_nonneg (le_of_lt hd_pos) (by linarith))
          · have hub_cross : 0 ≤ u.1 * b.2 - u.2 * b.1 := by
              by_cases hd2 : d.2 = 0
              · rw [hd2, zero_mul, sub_zero] at hbd hud
                rcases eq_or_lt_of_le hu with hu2 | hu2
                · rw [← hu2, zero_mul] at hud; exact absurd hud (lt_irrefl 0)
                · have hd1_pos : 0 ≤ d.1 := nonneg_of_mul_nonneg_right (le_of_lt hud) hu2
                  have : 0 ≤ b.2 * d.1 := mul_nonneg hb hd1_pos
                  linarith
              · have hd2_neg : 0 < -d.2 := by linarith [lt_of_le_of_ne hd hd2]
                have hid : (-d.2) * (u.1 * b.2 - u.2 * b.1) =
                    b.2 * (u.2 * d.1 - d.2 * u.1) + u.2 * (d.2 * b.1 - b.2 * d.1) := by ring
                have hnn : 0 ≤ (-d.2) * (u.1 * b.2 - u.2 * b.1) := by rw [hid]; nlinarith
                exact nonneg_of_mul_nonneg_right hnn hd2_neg
            have hsq : (pdist2 d (0, 0) * -(u.1 * b.1 + u.2 * b.2)) ^ 2 ≤
                (pdist2 b (0, 0) * (u.1 * d.1 + u.2 * d.2)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_pdist2, sq_pdist2]
              have hid : ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) * (u.1 * d.1 + u.2 * d.2) ^ 2 -
                  ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) * (-(u.1 * b.1 + u.2 * b.2)) ^ 2 =
                  (b.2 * d.1 - d.2 * b.1) * ((u.1 * d.2 - u.2 * d.1) * (u.1 * b.1 + u.2 * b.2) +
                    (u.1 * b.2 - u.2 * b.1) * (u.1 * d.1 + u.2 * d.2)) := by ring
              have hge0 : 0 ≤ ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) * (u.1 * d.1 + u.2 * d.2) ^ 2 -
                  ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) * (-(u.1 * b.1 + u.2 * b.2)) ^ 2 := by
                have ha1 : (u.1 * d.2 - u.2 * d.1) * (u.1 * b.1 + u.2 * b.2) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hub_dot)
                have ha2 : (u.1 * b.2 - u.2 * b.1) * (u.1 * d.1 + u.2 * d.2) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos hub_cross hud_dot
                rw [hid]; exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hbd) (by linarith)
              linarith
            nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb0) hud_dot,
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd_pos) (by linarith : -(u.1 * b.1 + u.2 * b.2) ≤ 0)]
        · have hub_dot : u.1 * b.1 + u.2 * b.2 ≤ 0 := by
            by_contra hpos; push_neg at hpos
            rcases le_or_gt u.1 0 with hu1 | hu1
            · rcases eq_or_lt_of_le hu with hu0 | hu0
              · rw [← hu0] at hud; nlinarith
              · have hd1 : 0 ≤ d.1 := nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ u.2 * d.1) hu0
                nlinarith [mul_nonpos_of_nonpos_of_nonneg hu1 hd1, mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu0) hd]
            · have hid : (-d.2) * (u.1 * b.1 + u.2 * b.2) + b.2 * (u.1 * d.1 + u.2 * d.2) =
                  u.1 * (b.2 * d.1 - d.2 * b.1) := by ring
              have hlt0 : (-d.2) * (u.1 * b.1 + u.2 * b.2) + b.2 * (u.1 * d.1 + u.2 * d.2) < 0 := by
                rw [hid]; exact mul_neg_of_pos_of_neg hu1 hbd
              nlinarith
          have hub_cross : 0 ≤ u.1 * b.2 - u.2 * b.1 := by
            by_cases hd2 : d.2 = 0
            · rw [hd2, zero_mul, sub_zero] at hbd hud
              rcases eq_or_lt_of_le hu with hu2 | hu2
              · rw [← hu2, zero_mul] at hud; exact absurd hud (lt_irrefl 0)
              · have hd1_pos : 0 ≤ d.1 := nonneg_of_mul_nonneg_right (le_of_lt hud) hu2
                have : 0 ≤ b.2 * d.1 := mul_nonneg hb hd1_pos
                linarith
            · have hd2_neg : 0 < -d.2 := by linarith [lt_of_le_of_ne hd hd2]
              have hid : (-d.2) * (u.1 * b.2 - u.2 * b.1) =
                  b.2 * (u.2 * d.1 - d.2 * u.1) + u.2 * (d.2 * b.1 - b.2 * d.1) := by ring
              have hnn : 0 ≤ (-d.2) * (u.1 * b.2 - u.2 * b.1) := by rw [hid]; nlinarith
              exact nonneg_of_mul_nonneg_right hnn hd2_neg
          have hsq : (pdist2 b (0, 0) * (u.1 * d.1 + u.2 * d.2)) ^ 2 ≤
              (pdist2 d (0, 0) * -(u.1 * b.1 + u.2 * b.2)) ^ 2 := by
            rw [mul_pow, mul_pow, sq_pdist2, sq_pdist2]
            have hid : ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) * (-(u.1 * b.1 + u.2 * b.2)) ^ 2 -
                ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) * (u.1 * d.1 + u.2 * d.2) ^ 2 =
                (d.2 * b.1 - b.2 * d.1) * ((u.1 * d.2 - u.2 * d.1) * (u.1 * b.1 + u.2 * b.2) +
                  (u.1 * b.2 - u.2 * b.1) * (u.1 * d.1 + u.2 * d.2)) := by ring
            have hge0 : 0 ≤ ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) * (-(u.1 * b.1 + u.2 * b.2)) ^ 2 -
                ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) * (u.1 * d.1 + u.2 * d.2) ^ 2 := by
              have ha1 : 0 ≤ (u.1 * d.2 - u.2 * d.1) * (u.1 * b.1 + u.2 * b.2) :=
                mul_nonneg_of_nonpos_of_nonpos (by linarith) hub_dot
              have ha2 : 0 ≤ (u.1 * b.2 - u.2 * b.1) * (u.1 * d.1 + u.2 * d.2) :=
                mul_nonneg hub_cross (le_of_lt hud_dot)
              rw [hid]; exact mul_nonneg (by linarith) (by linarith)
            linarith
          nlinarith [mul_nonneg (le_of_lt hb0) (le_of_lt hud_dot),
            mul_nonneg (le_of_lt hd_pos) (by linarith : 0 ≤ -(u.1 * b.1 + u.2 * b.2))]
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hb0)
    rw [mul_comm (pdist2 b (0, 0)), mul_div_cancel_right₀ _ (ne_of_gt hb0)] at hdiv
    refine le_trans hdiv (le_of_eq (by ring))
  have hsq : pdist2 u d' ^ 2 ≤ pdist2 u d ^ 2 := by
    rw [sq_pdist2, sq_pdist2]
    have h1 : d'.1 ^ 2 + d'.2 ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by
      have hsq' := congrArg (· ^ 2) hd'_norm
      rw [sq_pdist2, sq_pdist2] at hsq'
      simp only [sub_zero] at hsq'
      exact hsq'
    linarith [h1, hdot,
      show (u.1 - d'.1) ^ 2 + (u.2 - d'.2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 + (d'.1 ^ 2 + d'.2 ^ 2) - 2 * (u.1 * d'.1 + u.2 * d'.2) by ring,
      show (u.1 - d.1) ^ 2 + (u.2 - d.2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 + (d.1 ^ 2 + d.2 ^ 2) - 2 * (u.1 * d.1 + u.2 * d.2) by ring]
  nlinarith [pdist2_nonneg u d', pdist2_nonneg u d]

private lemma crossDist_eq_zero_of_neg {L : ℝ} (hL : 0 ≤ L) {d u : ℝ × ℝ} (hd : d.2 ≤ 0) (hu : 0 ≤ u.2)
    (hud : u.2 * d.1 - d.2 * u.1 ≤ 0)
    (hzero : d.2 = 0 → u.2 = 0 → d.1 ≤ 0 ∧ u.1 ≤ 0) :
    pdist2 d (0, 0) + pdist2 (0, 0) u ≤ pdist2 d (L, 0) + pdist2 (L, 0) u := by
  have h1 : ∀ t : ℝ, 0 ≤ t → pdist2 d (0, 0) + pdist2 (0, 0) u ≤ pdist2 d (t, 0) + pdist2 (t, 0) u := by
    intro t ht
    by_cases h0 : d.2 = 0 ∧ u.2 = 0
    · obtain ⟨hd1, hu1⟩ := hzero h0.1 h0.2
      dsimp [pdist2]; rw [h0.1, h0.2]
      simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
      rw [abs_of_nonpos hd1, abs_of_nonpos hu1, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · exact pdist2_zero_le_sum hd hu hud h0 ht
  exact h1 L hL

private lemma pdist2_zero_lt_sum {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2)
    (hneg : v.2 * u.1 - u.2 * v.1 < 0)
    {t : ℝ} (ht : 0 < t) :
    pdist2 u (0, 0) + pdist2 (0, 0) v < pdist2 u (t, 0) + pdist2 (t, 0) v := by
  have hu0 : pdist2 u (0, 0) ≠ 0 := by
    intro h0
    have hsq := sq_pdist2 u (0, 0); rw [h0, zero_pow (by norm_num)] at hsq
    have hu1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have hu2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    rw [hu1, hu2, mul_zero, zero_mul, sub_zero] at hneg; exact lt_irrefl 0 hneg
  have hv0 : pdist2 (0, 0) v ≠ 0 := by
    intro h0
    have hsq := sq_pdist2 (0, 0) v; rw [h0, zero_pow (by norm_num)] at hsq
    have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    rw [hv1, hv2, mul_zero, zero_mul, sub_zero] at hneg; exact lt_irrefl 0 hneg
  have hdu : 0 < pdist2 u (0, 0) := lt_of_le_of_ne (pdist2_nonneg _ _) (Ne.symm hu0)
  have hdv : 0 < pdist2 (0, 0) v := lt_of_le_of_ne (pdist2_nonneg _ _) (Ne.symm hv0)
  have h1 : ∀ (a : ℝ × ℝ), pdist2 a (0, 0) ^ 2 - t * a.1 ≤ pdist2 a (0, 0) * pdist2 a (t, 0) := by
    intro a
    by_cases hle : pdist2 a (0, 0) ^ 2 - t * a.1 ≤ 0
    · exact le_trans hle (mul_nonneg (pdist2_nonneg _ _) (pdist2_nonneg _ _))
    · push_neg at hle
      have hsq : (pdist2 a (0, 0) ^ 2 - t * a.1) ^ 2 ≤ (pdist2 a (0, 0) * pdist2 a (t, 0)) ^ 2 := by
        rw [mul_pow, sq_pdist2, sq_pdist2]; nlinarith [sq_nonneg (t * a.2)]
      nlinarith [mul_nonneg (pdist2_nonneg a (0, 0)) (pdist2_nonneg a (t, 0))]
  have h1u := h1 u
  have h1v := h1 v
  rw [pdist2_comm v (0, 0), pdist2_comm v (t, 0)] at h1v
  have hcross : pdist2 (0, 0) v * u.1 + pdist2 u (0, 0) * v.1 < 0 := by
    rcases le_or_gt u.1 0 with hu1 | hu1 <;> rcases le_or_gt v.1 0 with hv1 | hv1
    · rcases eq_or_lt_of_le hu1 with hu1' | hu1'
      · rw [hu1', mul_zero, zero_sub] at hneg
        have hv1' : v.1 < 0 := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hu hv1]
        nlinarith [mul_nonneg (le_of_lt hdu) (le_of_lt (neg_pos.mpr hv1'))]
      · nlinarith [pdist2_nonneg u (0, 0), pdist2_nonneg (0, 0) v]
    · have hprod : pdist2 u (0, 0) * v.1 < pdist2 (0, 0) v * (-u.1) := by
        have hsq : (pdist2 u (0, 0) * v.1) ^ 2 < (pdist2 (0, 0) v * (-u.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist2, sq_pdist2]
          have ha : 0 < v.2 * (-u.1) - (-u.2) * v.1 := by linarith
          have hb : 0 ≤ v.2 * (-u.1) + (-u.2) * v.1 := by nlinarith
          have hpos : 0 < v.2 * (-u.1) + (-u.2) * v.1 := by
            have hnn1 : 0 ≤ v.2 * (-u.1) := mul_nonneg hv (by linarith)
            have hnn2 : 0 ≤ (-u.2) * v.1 := mul_nonneg (by linarith) (le_of_lt hv1)
            linarith
          have hmul : 0 < (v.2 * (-u.1)) ^ 2 - ((-u.2) * v.1) ^ 2 := by nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist2_nonneg (0, 0) v) (by linarith : 0 ≤ -u.1),
          mul_nonneg (pdist2_nonneg u (0, 0)) (le_of_lt hv1)]
      linarith
    · have hprod : pdist2 (0, 0) v * u.1 < pdist2 u (0, 0) * (-v.1) := by
        have hsq : (pdist2 (0, 0) v * u.1) ^ 2 < (pdist2 u (0, 0) * (-v.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist2, sq_pdist2]
          have ha : 0 < (-u.2) * (-v.1) - v.2 * u.1 := by linarith
          have hb : 0 < (-u.2) * (-v.1) + v.2 * u.1 := by
            have : 0 ≤ v.2 * u.1 := mul_nonneg hv (le_of_lt hu1)
            linarith
          have hmul : 0 < ((-u.2) * (-v.1)) ^ 2 - (v.2 * u.1) ^ 2 := by nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist2_nonneg u (0, 0)) (by linarith : 0 ≤ -v.1),
          mul_nonneg (pdist2_nonneg (0, 0) v) (le_of_lt hu1)]
      linarith
    · exfalso
      have h0_not : ¬ (u.2 = 0 ∧ v.2 = 0) := fun ⟨h1', h2'⟩ => by rw [h1', h2'] at hneg; simp at hneg
      have : v.2 * u.1 - u.2 * v.1 ≥ 0 := by nlinarith
      linarith
  have hmul : pdist2 (0, 0) v * pdist2 u (0, 0) * (pdist2 u (0, 0) + pdist2 (0, 0) v) <
      pdist2 (0, 0) v * pdist2 u (0, 0) * (pdist2 u (t, 0) + pdist2 (t, 0) v) := by
    have ha := mul_le_mul_of_nonneg_left h1u (le_of_lt hdv)
    have hb := mul_le_mul_of_nonneg_left h1v (le_of_lt hdu)
    have hlt' : 0 < -t * (pdist2 (0, 0) v * u.1 + pdist2 u (0, 0) * v.1) := by nlinarith
    nlinarith
  exact lt_of_mul_lt_mul_left hmul (mul_nonneg (le_of_lt hdv) (le_of_lt hdu))

private lemma glued_case_3_1_zero {L : ℝ} (hL : 0 ≤ L) (a b c d : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : 0 ≤ c.2) (hd : d.2 ≤ 0)
    (hdb : crossDist L d b = pdist2 d (0, 0) + pdist2 (0, 0) b)
    (hpd : pdist2 d b ≠ crossDist L d b) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist2 (P 0) (P 1) ≤ pdist2 a b ∧ pdist2 (P 1) (P 2) ≤ pdist2 b c ∧
      pdist2 (P 2) (P 3) ≤ crossDist L d c ∧ pdist2 (P 3) (P 0) ≤ crossDist L d a ∧
      pdist2 a c ≤ pdist2 (P 0) (P 2) ∧ crossDist L d b ≤ pdist2 (P 1) (P 3) := by
  have hb0 : 0 < pdist2 b (0, 0) := by
    by_contra h0
    have hb_eq : b = (0, 0) := by
      have h0' : pdist2 b (0, 0) = 0 := le_antisymm (not_lt.mp h0) (pdist2_nonneg _ _)
      have hsq := sq_pdist2 b (0, 0); rw [h0', zero_pow (by norm_num)] at hsq
      exact Prod.ext (by nlinarith [sq_nonneg b.1, sq_nonneg b.2]) (by nlinarith [sq_nonneg b.1, sq_nonneg b.2])
    rw [hb_eq] at hdb
    have hself : pdist2 (0, 0) (0, 0) = 0 := pdist2_self (0, 0)
    rw [hself, add_zero] at hdb
    rw [hb_eq] at hpd
    exact hpd hdb.symm
  let s := pdist2 d (0, 0) / pdist2 b (0, 0)
  let d' : ℝ × ℝ := (-s * b.1, -s * b.2)
  have hd'_norm : pdist2 (0, 0) d' = pdist2 d (0, 0) := by
    dsimp [d', s, pdist2]
    rw [show (0 - - (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1) ^ 2 +
        (0 - - (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.2) ^ 2 =
        (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hb0' : Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) ≠ 0 := ne_of_gt hb0
    field_simp
  have hbd' : pdist2 b d' = pdist2 d (0, 0) + pdist2 (0, 0) b := by
    dsimp [d', s, pdist2]
    rw [show (b.1 - - (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1) ^ 2 +
        (b.2 - - (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.2) ^ 2 =
        (1 + Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
    have hb0' : Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) ≠ 0 := ne_of_gt hb0
    have hcomm : Real.sqrt ((0 - b.1) ^ 2 + (0 - b.2) ^ 2) = Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) := by
      rw [show (0 - b.1) ^ 2 + (0 - b.2) ^ 2 = (b.1 - 0) ^ 2 + (b.2 - 0) ^ 2 by ring]
    rw [hcomm]; field_simp; ring
  have hd'_bound : ∀ u : ℝ × ℝ, 0 ≤ u.2 → pdist2 u d' ≤ crossDist L d u := by
    intro u hu
    have htri : pdist2 u d' ≤ pdist2 u (0, 0) + pdist2 d (0, 0) := by
      rw [← hd'_norm]; exact pdist2_triangle u (0, 0) d'
    by_cases hL0 : L = 0
    · subst hL0
      by_cases h0' : d.2 = 0 ∧ u.2 = 0
      · by_cases hdu : 0 ≤ max d.1 u.1 ∧ min d.1 u.1 ≤ 0
        · have hcd : crossDist 0 d u = pdist2 d u := by
            dsimp [crossDist]; rw [if_pos (Or.inr ⟨h0'.1, h0'.2, hdu.1, hdu.2⟩)]
          have hsum : pdist2 d u = pdist2 d (0, 0) + pdist2 (0, 0) u := by
            dsimp [pdist2]; rw [h0'.1, h0'.2]
            simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs]
            rcases le_total d.1 u.1 with h1 | h1
            · have hd1 : d.1 ≤ 0 := by rw [min_eq_left h1] at hdu; exact hdu.2
              have hu1 : 0 ≤ u.1 := by rw [max_eq_right h1] at hdu; exact hdu.1
              rw [abs_of_nonpos hd1, abs_neg, abs_of_nonneg hu1, abs_of_nonpos (by linarith : d.1 - u.1 ≤ 0)]; ring
            · have hu1 : u.1 ≤ 0 := by rw [min_eq_right h1] at hdu; exact hdu.2
              have hd1 : 0 ≤ d.1 := by rw [max_eq_left h1] at hdu; exact hdu.1
              rw [abs_of_nonneg hd1, abs_neg, abs_of_nonpos hu1, abs_of_nonneg (by linarith : 0 ≤ d.1 - u.1)]; ring
          rw [hcd, hsum]; linarith [htri, pdist2_comm (0, 0) u]
        · have hcd : crossDist 0 d u = pdist2 d (0, 0) + pdist2 (0, 0) u := by
            dsimp [crossDist]; rw [if_neg (fun h => by
              rcases h with ⟨hpos, _⟩ | ⟨_, _, h1, h2⟩
              · linarith [h0'.1, h0'.2]
              · exact hdu ⟨h1, h2⟩)]
            exact min_self _
          rw [hcd]; linarith [htri, pdist2_comm (0, 0) u]
      · have hcd : crossDist 0 d u = pdist2 d (0, 0) + pdist2 (0, 0) u := by
          dsimp [crossDist]
          by_cases hpos : 0 < u.2 - d.2
          · by_cases h00 : u.2 * d.1 - d.2 * u.1 = 0
            · have h1 : pdist2 d u = pdist2 d (0, 0) + pdist2 (0, 0) u := by
                have hw : (0, (0 : ℝ)) = ((1 - (-d.2 / (u.2 - d.2))) * d.1 + (-d.2 / (u.2 - d.2)) * u.1,
                    (1 - (-d.2 / (u.2 - d.2))) * d.2 + (-d.2 / (u.2 - d.2)) * u.2) := by
                  ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
                exact (pdist2_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
                  ((div_le_one hpos).mpr (by linarith)) hw).symm
              split_ifs with hif
              · exact h1
              · exact min_self _
            · rw [if_neg (fun h => by
                rcases h with ⟨_, h1, h2⟩ | ⟨ha1, ha2, _⟩
                · exact h00 (by linarith)
                · exact h0' ⟨ha1, ha2⟩)]
              exact min_self _
          · exfalso; apply h0'; constructor <;> linarith
        rw [hcd]; linarith [htri, pdist2_comm (0, 0) u]
    · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      have hbd_le : b.2 * d.1 - d.2 * b.1 ≤ 0 := by
        by_contra hgt; push_neg at hgt
        have hpos : 0 < b.2 - d.2 := by
          rcases eq_or_lt_of_le hb with hb0' | hb0' <;> rcases eq_or_lt_of_le hd with hd0' | hd0'
          · rw [← hb0', hd0'] at hgt; simp at hgt
          · linarith
          · linarith
          · linarith
        by_cases hL' : b.2 * d.1 - d.2 * b.1 ≤ L * (b.2 - d.2)
        · have h1 : crossDist L d b = pdist2 d b := by
            dsimp [crossDist]; rw [if_pos (Or.inl ⟨hpos, le_of_lt hgt, hL'⟩)]
          exact hpd h1.symm
        · push_neg at hL'
          have h1 := pdist2_zero_lt_sum (u := (L - d.1, d.2)) (v := (L - b.1, b.2)) hd hb
            (by dsimp; linarith) hL_pos
          have hL_eq : ∀ x : ℝ × ℝ, pdist2 x (L, 0) = pdist2 (L - x.1, x.2) (0, 0) := fun x => by
            dsimp [pdist2]; rw [show (x.1 - L) ^ 2 + (x.2 - 0) ^ 2 = (L - x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 by ring]
          have hL_eq' : ∀ x : ℝ × ℝ, pdist2 (L, 0) x = pdist2 (0, 0) (L - x.1, x.2) := fun x => by
            rw [pdist2_comm, hL_eq, pdist2_comm]
          have h0_eq : ∀ x : ℝ × ℝ, pdist2 x (0, 0) = pdist2 (L - x.1, x.2) (L, 0) := fun x => by
            dsimp [pdist2]; rw [show (x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 = (L - x.1 - L) ^ 2 + (x.2 - 0) ^ 2 by ring]
          have h0_eq' : ∀ x : ℝ × ℝ, pdist2 (0, 0) x = pdist2 (L, 0) (L - x.1, x.2) := fun x => by
            rw [pdist2_comm, h0_eq, pdist2_comm]
          rw [← hL_eq d, ← hL_eq' b, ← h0_eq d, ← h0_eq' b] at h1
          have hle : pdist2 d (0, 0) + pdist2 (0, 0) b ≤ pdist2 d (L, 0) + pdist2 (L, 0) b := by
            rw [← hdb]; dsimp [crossDist]
            rw [if_neg (fun h => by
              rcases h with ⟨_, h0, hL''⟩ | ⟨ha1, ha2, _⟩
              · linarith
              · exact absurd (⟨ha1, ha2⟩ : d.2 = 0 ∧ b.2 = 0) (fun ⟨h1', h2'⟩ => by linarith))]
            exact min_le_right _ _
          linarith
      have hd_le_0 : d.2 = 0 → d.1 ≤ 0 := by
        intro hd0
        by_contra hd1; push_neg at hd1
        rw [hd0, zero_mul, sub_zero] at hbd_le
        have hb2 : b.2 = 0 := by
          rcases eq_or_lt_of_le hb with hb' | hb'
          · exact hb'.symm
          · exfalso; have : 0 < b.2 * d.1 := mul_pos hb' hd1; linarith
        have hb1 : b.1 ≤ 0 := by
          by_contra hb1'; push_neg at hb1'
          by_cases hmin : min d.1 b.1 ≤ L
          · have hcd : crossDist L d b = pdist2 d b := by
              dsimp [crossDist]; rw [if_pos (Or.inr ⟨hd0, hb2, le_trans (le_of_lt hd1) (le_max_left _ _), hmin⟩)]
            exact hpd hcd.symm
          · push_neg at hmin
            have hlt' : pdist2 d (L, 0) + pdist2 (L, 0) b < pdist2 d (0, 0) + pdist2 (0, 0) b := by
              dsimp [pdist2]; rw [hd0, hb2]
              simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
              rw [abs_of_pos hd1, abs_of_pos hb1',
                abs_of_pos (by linarith [min_le_left d.1 b.1]),
                abs_of_neg (by linarith [min_le_right d.1 b.1])]
              linarith
            have hle' : pdist2 d (0, 0) + pdist2 (0, 0) b ≤ pdist2 d (L, 0) + pdist2 (L, 0) b := by
              rw [← hdb]; dsimp [crossDist]
              rw [if_neg (fun h => by rcases h with ⟨hpos, _⟩ | ⟨_, _, _, h2⟩; linarith; exact absurd h2 (not_le_of_gt hmin))]
              exact min_le_right _ _
            linarith
        have hcol : pdist2 d b = pdist2 d (0, 0) + pdist2 (0, 0) b := by
          dsimp [pdist2]; rw [hd0, hb2]
          simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg,
            abs_of_pos hd1, abs_of_nonpos hb1, abs_of_pos (by linarith : 0 < d.1 - b.1)]
          ring
        rw [hcol] at hpd
        exact hpd hdb.symm
      by_cases hud : 0 < u.2 * d.1 - d.2 * u.1
      · by_cases hbd_strict : b.2 * d.1 - d.2 * b.1 < 0
        · have hrot : pdist2 u d' ≤ pdist2 u d := by
            dsimp [d', s]; exact rot_opposite_ray_le hu hb hd hb0 hbd_strict hud
          exact le_trans hrot (by rw [pdist2_comm]; exact pdist2_le_crossDist hL hd hu)
        · exfalso
          have hbd_eq : b.2 * d.1 - d.2 * b.1 = 0 := le_antisymm hbd_le (not_lt.mp hbd_strict)
          by_cases hdb0 : d.2 = 0 ∧ b.2 = 0
          · have hd1 := hd_le_0 hdb0.1
            rw [hdb0.1, zero_mul, sub_zero] at hud
            have : u.2 * d.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu hd1
            linarith
          · have hpos : 0 < b.2 - d.2 := by
              rcases eq_or_lt_of_le hb with hb' | hb' <;> rcases eq_or_lt_of_le hd with hd' | hd'
              · exact absurd ⟨hd', hb'.symm⟩ hdb0
              · linarith
              · linarith
              · linarith
            have hw : (0, (0 : ℝ)) = ((1 - (-d.2 / (b.2 - d.2))) * d.1 + (-d.2 / (b.2 - d.2)) * b.1,
                (1 - (-d.2 / (b.2 - d.2))) * d.2 + (-d.2 / (b.2 - d.2)) * b.2) := by
              ext <;> field_simp [ne_of_gt hpos] <;> linarith [hbd_eq]
            have hcol := pdist2_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
              ((div_le_one hpos).mpr (by linarith)) hw
            rw [hcol] at hdb
            exact hpd hdb.symm
      · push_neg at hud
        have hcd : pdist2 d (0, 0) + pdist2 (0, 0) u ≤ crossDist L d u := by
          dsimp [crossDist]
          split_ifs with hif
          · rcases hif with ⟨hpos, h0, _⟩ | ⟨hd0, hu0, hmax, hmin⟩
            · have h00 : u.2 * d.1 - d.2 * u.1 = 0 := le_antisymm hud h0
              have hw : (0, (0 : ℝ)) = ((1 - (-d.2 / (u.2 - d.2))) * d.1 + (-d.2 / (u.2 - d.2)) * u.1,
                  (1 - (-d.2 / (u.2 - d.2))) * d.2 + (-d.2 / (u.2 - d.2)) * u.2) := by
                ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
              exact le_of_eq (pdist2_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
                ((div_le_one hpos).mpr (by linarith)) hw)
            · have hd1 := hd_le_0 hd0
              rcases le_or_gt u.1 0 with hu1 | hu1
              · have hmax0 : max d.1 u.1 = 0 := le_antisymm (max_le hd1 hu1) hmax
                rcases max_eq_iff.mp hmax0 with ⟨hd0', _⟩ | ⟨hu0', _⟩
                · dsimp [pdist2]; rw [hd0, hu0, hd0']; simp
                · dsimp [pdist2]; rw [hd0, hu0, hu0']; simp
              · dsimp [pdist2]; rw [hd0, hu0]
                simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                  zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
                rw [abs_of_nonpos hd1, abs_of_pos hu1, abs_of_nonpos (by linarith : d.1 - u.1 ≤ 0)]
                linarith
          · refine le_min le_rfl ?_
            exact crossDist_eq_zero_of_neg hL hd hu hud (fun hd0 hu0 => by
              have hd1 := hd_le_0 hd0
              refine ⟨hd1, ?_⟩
              by_contra hu1; push_neg at hu1
              have hnot : ¬ (0 ≤ max d.1 u.1 ∧ min d.1 u.1 ≤ L) := fun h' =>
                hif (Or.inr ⟨hd0, hu0, h'.1, h'.2⟩)
              rcases not_and_or.mp hnot with h1 | h2
              · linarith [le_max_right d.1 u.1]
              · linarith [min_le_left d.1 u.1])
        exact le_trans htri (by linarith [hcd, pdist2_comm (0, 0) u])
  refine ⟨![a, b, c, d'], le_rfl, le_rfl, ?_, ?_, le_rfl, ?_⟩
  · change pdist2 c d' ≤ crossDist L d c; exact hd'_bound c hc
  · change pdist2 d' a ≤ crossDist L d a; rw [pdist2_comm]; exact hd'_bound a ha
  · change crossDist L d b ≤ pdist2 b d'; rw [hdb, hbd']

private lemma crossDist_flip {L : ℝ} {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2) :
    crossDist L (L - u.1, u.2) (L - v.1, v.2) = crossDist L u v := by
  let fl : ℝ × ℝ → ℝ × ℝ := fun p => (L - p.1, p.2)
  have hfl_p : ∀ x y, pdist2 (fl x) (fl y) = pdist2 x y := fun x y => by
    dsimp [fl, pdist2]; rw [show (L - x.1 - (L - y.1)) ^ 2 + (x.2 - y.2) ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 by ring]
  have h0_L : ∀ x : ℝ × ℝ, pdist2 (fl x) (0, 0) = pdist2 x (L, 0) := fun x => by
    dsimp [fl, pdist2]; rw [show (L - x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 = (x.1 - L) ^ 2 + (x.2 - 0) ^ 2 by ring]
  have h0_L' : ∀ x : ℝ × ℝ, pdist2 (0, 0) (fl x) = pdist2 (L, 0) x := fun x => by
    rw [pdist2_comm, h0_L, pdist2_comm]
  have hL_0 : ∀ x : ℝ × ℝ, pdist2 (fl x) (L, 0) = pdist2 x (0, 0) := fun x => by
    dsimp [fl, pdist2]; rw [show (L - x.1 - L) ^ 2 + (x.2 - 0) ^ 2 = (x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 by ring]
  have hL_0' : ∀ x : ℝ × ℝ, pdist2 (L, 0) (fl x) = pdist2 (0, 0) x := fun x => by
    rw [pdist2_comm, hL_0, pdist2_comm]
  dsimp [crossDist]
  have hiff : ((0 < v.2 - u.2 ∧ 0 ≤ v.2 * (L - u.1) - u.2 * (L - v.1) ∧
        v.2 * (L - u.1) - u.2 * (L - v.1) ≤ L * (v.2 - u.2)) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max (L - u.1) (L - v.1) ∧ min (L - u.1) (L - v.1) ≤ L)) ↔
      ((0 < v.2 - u.2 ∧ 0 ≤ v.2 * u.1 - u.2 * v.1 ∧ v.2 * u.1 - u.2 * v.1 ≤ L * (v.2 - u.2)) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max u.1 v.1 ∧ min u.1 v.1 ≤ L)) := by
    have hid : v.2 * (L - u.1) - u.2 * (L - v.1) = L * (v.2 - u.2) - (v.2 * u.1 - u.2 * v.1) := by ring
    have hmx : max (L - u.1) (L - v.1) = L - min u.1 v.1 := by
      rcases le_total u.1 v.1 with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]
    have hmn : min (L - u.1) (L - v.1) = L - max u.1 v.1 := by
      rcases le_total u.1 v.1 with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]
      · rw [max_eq_left h, min_eq_left (by linarith)]
    rw [hid, hmx, hmn]; constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨h1, by linarith, by linarith⟩
    · exact Or.inr ⟨h1, h2, by linarith, by linarith⟩
    · exact Or.inl ⟨h1, by linarith, by linarith⟩
    · exact Or.inr ⟨h1, h2, by linarith, by linarith⟩
  by_cases h1 : ((0 < v.2 - u.2 ∧ 0 ≤ v.2 * (L - u.1) - u.2 * (L - v.1) ∧
        v.2 * (L - u.1) - u.2 * (L - v.1) ≤ L * (v.2 - u.2)) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max (L - u.1) (L - v.1) ∧ min (L - u.1) (L - v.1) ≤ L))
  · rw [if_pos h1, if_pos (hiff.mp h1)]; exact hfl_p u v
  · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
    dsimp [fl] at h0_L h0_L' hL_0 hL_0'
    rw [h0_L u, h0_L' v, hL_0 u, hL_0' v, min_comm]

private lemma glued_case_3_1 {L : ℝ} (hL : 0 ≤ L) (a b c d : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : 0 ≤ c.2) (hd : d.2 ≤ 0) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist2 (P 0) (P 1) ≤ pdist2 a b ∧ pdist2 (P 1) (P 2) ≤ pdist2 b c ∧
      pdist2 (P 2) (P 3) ≤ crossDist L d c ∧ pdist2 (P 3) (P 0) ≤ crossDist L d a ∧
      pdist2 a c ≤ pdist2 (P 0) (P 2) ∧ crossDist L d b ≤ pdist2 (P 1) (P 3) := by
  by_cases hpd : pdist2 d b = crossDist L d b
  · refine ⟨![a, b, c, d], le_rfl, le_rfl, ?_, ?_, le_rfl, ?_⟩
    · change pdist2 c d ≤ crossDist L d c; rw [pdist2_comm]; exact pdist2_le_crossDist hL hd hc
    · change pdist2 d a ≤ crossDist L d a; exact pdist2_le_crossDist hL hd ha
    · change crossDist L d b ≤ pdist2 b d; rw [pdist2_comm, hpd]
  · have hcd : crossDist L d b = min (pdist2 d (0, 0) + pdist2 (0, 0) b) (pdist2 d (L, 0) + pdist2 (L, 0) b) := by
      dsimp [crossDist] at hpd ⊢
      split_ifs at hpd ⊢
      · exact absurd rfl hpd
      · rfl
    rcases min_cases (pdist2 d (0, 0) + pdist2 (0, 0) b) (pdist2 d (L, 0) + pdist2 (L, 0) b) with ⟨h0, _⟩ | ⟨hL', _⟩
    · exact glued_case_3_1_zero hL a b c d ha hb hc hd (hcd.trans h0) hpd
    · let fl : ℝ × ℝ → ℝ × ℝ := fun p => (L - p.1, p.2)
      have hfl_p : ∀ u v, pdist2 (fl u) (fl v) = pdist2 u v := fun u v => by
        dsimp [fl, pdist2]; rw [show (L - u.1 - (L - v.1)) ^ 2 + (u.2 - v.2) ^ 2 = (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 by ring]
      have h0_L : ∀ x : ℝ × ℝ, pdist2 (fl x) (0, 0) = pdist2 x (L, 0) := fun x => by
        dsimp [fl, pdist2]; rw [show (L - x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 = (x.1 - L) ^ 2 + (x.2 - 0) ^ 2 by ring]
      have h0_L' : ∀ x : ℝ × ℝ, pdist2 (0, 0) (fl x) = pdist2 (L, 0) x := fun x => by
        rw [pdist2_comm, h0_L, pdist2_comm]
      have hdb_fl : crossDist L (fl d) (fl b) = pdist2 (fl d) (0, 0) + pdist2 (0, 0) (fl b) := by
        rw [crossDist_flip hd hb, h0_L d, h0_L' b]; exact hcd.trans hL'
      have hpd_fl : pdist2 (fl d) (fl b) ≠ crossDist L (fl d) (fl b) := by
        rw [hfl_p, crossDist_flip hd hb]; exact hpd
      obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
        glued_case_3_1_zero hL (fl a) (fl b) (fl c) (fl d) ha hb hc hd hdb_fl hpd_fl
      rw [hfl_p] at h01 h12 h02
      rw [crossDist_flip hd hc] at h23
      rw [crossDist_flip hd ha] at h30
      rw [crossDist_flip hd hb] at h13
      exact ⟨P, h01, h12, h23, h30, h02, h13⟩

private lemma glued_c4_at_most_one_false {L : ℝ} (hL : 0 ≤ L) (f : Fin 4 → GluedPlane L hL)
    (h1 : (Finset.univ.filter (fun i : Fin 4 => (f i).side = false)).card ≤ 1) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist2 (P 0) (P 1) ≤ gluedDist (f 0) (f 1) ∧
      pdist2 (P 1) (P 2) ≤ gluedDist (f 1) (f 2) ∧
      pdist2 (P 2) (P 3) ≤ gluedDist (f 2) (f 3) ∧
      pdist2 (P 3) (P 0) ≤ gluedDist (f 3) (f 0) ∧
      gluedDist (f 0) (f 2) ≤ pdist2 (P 0) (P 2) ∧
      gluedDist (f 1) (f 3) ≤ pdist2 (P 1) (P 3) := by
  have hy_t : ∀ i : Fin 4, (f i).side = true → 0 ≤ (f i).pt.2 := fun i hi => by
    have h := (f i).hy; rw [hi] at h; exact h
  have hy_f : ∀ i : Fin 4, (f i).side = false → (f i).pt.2 ≤ 0 := fun i hi => by
    have h := (f i).hy; rw [hi] at h; exact h
  by_cases hall : ∀ i : Fin 4, (f i).side = true
  · refine ⟨fun i => (f i).pt, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [gluedDist, hall]
  · push_neg at hall
    obtain ⟨k, hk⟩ := hall
    have hkf : (f k).side = false := Bool.eq_false_iff.mpr hk
    have hothers : ∀ j : Fin 4, j ≠ k → (f j).side = true := by
      intro j hjk
      by_contra hjt
      have hjf : (f j).side = false := Bool.eq_false_iff.mpr hjt
      have hsub : ({j, k} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => (f i).side = false) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hjk] at hcard
      omega
    fin_cases k
    · change (f 0).side = false at hkf
      obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
        glued_case_3_1 hL (f 1).pt (f 2).pt (f 3).pt (f 0).pt
          (hy_t 1 (hothers 1 (by decide))) (hy_t 2 (hothers 2 (by decide)))
          (hy_t 3 (hothers 3 (by decide))) (hy_f 0 hkf)
      refine ⟨![P 3, P 0, P 1, P 2], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;>
        simp [gluedDist, hkf, hothers 1 (by decide), hothers 2 (by decide), hothers 3 (by decide)]
      · exact h30
      · exact h01
      · exact h12
      · exact h23
      · rw [pdist2_comm]; exact h13
      · exact h02
    · change (f 1).side = false at hkf
      obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
        glued_case_3_1 hL (f 2).pt (f 3).pt (f 0).pt (f 1).pt
          (hy_t 2 (hothers 2 (by decide))) (hy_t 3 (hothers 3 (by decide)))
          (hy_t 0 (hothers 0 (by decide))) (hy_f 1 hkf)
      refine ⟨![P 2, P 3, P 0, P 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;>
        simp [gluedDist, hkf, hothers 0 (by decide), hothers 2 (by decide), hothers 3 (by decide)]
      · exact h23
      · exact h30
      · exact h01
      · exact h12
      · rw [pdist2_comm, pdist2_comm (P 2)]; exact h02
      · rw [pdist2_comm]; exact h13
    · change (f 2).side = false at hkf
      obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
        glued_case_3_1 hL (f 3).pt (f 0).pt (f 1).pt (f 2).pt
          (hy_t 3 (hothers 3 (by decide))) (hy_t 0 (hothers 0 (by decide)))
          (hy_t 1 (hothers 1 (by decide))) (hy_f 2 hkf)
      refine ⟨![P 1, P 2, P 3, P 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;>
        simp [gluedDist, hkf, hothers 0 (by decide), hothers 1 (by decide), hothers 3 (by decide)]
      · exact h12
      · exact h23
      · exact h30
      · exact h01
      · exact h13
      · rw [pdist2_comm, pdist2_comm (P 2)]; exact h02
    · change (f 3).side = false at hkf
      obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
        glued_case_3_1 hL (f 0).pt (f 1).pt (f 2).pt (f 3).pt
          (hy_t 0 (hothers 0 (by decide))) (hy_t 1 (hothers 1 (by decide)))
          (hy_t 2 (hothers 2 (by decide))) (hy_f 3 hkf)
      refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [gluedDist, hkf, hothers 0 (by decide), hothers 1 (by decide), hothers 2 (by decide)]
      · exact h01
      · exact h12
      · exact h23
      · exact h30
      · exact h02
      · exact h13

private lemma glued_straighten_zero {L : ℝ} (hL : 0 ≤ L) {b d : ℝ × ℝ}
    (hb : 0 ≤ b.2) (hd : d.2 ≤ 0) (hbd : 0 < cross2 b d) :
    crossDist L d b = pdist2 b (0, 0) + pdist2 (0, 0) d ∧
    let b0 := pdist2 b (0, 0)
    let d0 := pdist2 d (0, 0)
    let s := b0 / (b0 + d0)
    0 ≤ s ∧ s ≤ 1 ∧
    ∀ u : ℝ × ℝ, 0 ≤ u.2 →
      pdist2 (0, 0) u ^ 2 ≤
        (1 - s) * pdist2 b u ^ 2 + s * crossDist L d u ^ 2 -
        s * (1 - s) * (b0 + d0) ^ 2 := by
  have hbd_neg : b.2 * d.1 - d.2 * b.1 < 0 := by
    dsimp [cross2] at hbd; linarith
  have hb_ne : b ≠ (0, 0) := by
    intro h; rw [h] at hbd_neg; simp at hbd_neg
  have hd_ne : d ≠ (0, 0) := by
    intro h; rw [h] at hbd_neg; simp at hbd_neg
  have hb0_pos : 0 < pdist2 b (0, 0) := by
    by_contra h0
    have h0' : pdist2 b (0, 0) = 0 := le_antisymm (not_lt.mp h0) (pdist2_nonneg _ _)
    have hsq := sq_pdist2 b (0, 0); rw [h0', zero_pow (by norm_num)] at hsq
    exact hb_ne (Prod.ext (by nlinarith [sq_nonneg b.1, sq_nonneg b.2]) (by nlinarith [sq_nonneg b.1, sq_nonneg b.2]))
  have hd0_pos : 0 < pdist2 d (0, 0) := by
    by_contra h0
    have h0' : pdist2 d (0, 0) = 0 := le_antisymm (not_lt.mp h0) (pdist2_nonneg _ _)
    have hsq := sq_pdist2 d (0, 0); rw [h0', zero_pow (by norm_num)] at hsq
    exact hd_ne (Prod.ext (by nlinarith [sq_nonneg d.1, sq_nonneg d.2]) (by nlinarith [sq_nonneg d.1, sq_nonneg d.2]))
  have hnot0 : ¬ (d.2 = 0 ∧ b.2 = 0) := fun ⟨h1', h2'⟩ => by
    rw [h1', h2'] at hbd_neg; simp at hbd_neg
  have hcd_eq : crossDist L d b = pdist2 b (0, 0) + pdist2 (0, 0) d := by
    obtain ⟨t, ht0, _, ht⟩ := crossDist_exists_via hL hd hb
    have hle1 : crossDist L d b ≤ pdist2 d (0, 0) + pdist2 (0, 0) b :=
      crossDist_le_via hL hd hb le_rfl hL
    have hle2 : pdist2 d (0, 0) + pdist2 (0, 0) b ≤ pdist2 d (t, 0) + pdist2 (t, 0) b :=
      pdist2_zero_le_sum hd hb (le_of_lt hbd_neg) hnot0 ht0
    rw [← ht] at hle2
    linarith [pdist2_comm d (0, 0), pdist2_comm (0, 0) b]
  refine ⟨hcd_eq, ?_⟩
  dsimp
  have hs0 : 0 ≤ pdist2 b (0, 0) / (pdist2 b (0, 0) + pdist2 d (0, 0)) := by positivity
  have hs1 : pdist2 b (0, 0) / (pdist2 b (0, 0) + pdist2 d (0, 0)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [pdist2_nonneg d (0, 0)])
  refine ⟨hs0, hs1, fun u hu => ?_⟩
  let b0 := pdist2 b (0, 0)
  let d0 := pdist2 d (0, 0)
  let s := b0 / (b0 + d0)
  let r := d0 / b0
  let d' : ℝ × ℝ := (-r * b.1, -r * b.2)
  have h0_eq : ((0 : ℝ), (0 : ℝ)) = ((1 - s) * b.1 + s * d'.1, (1 - s) * b.2 + s * d'.2) := by
    dsimp [d', s, r, b0, d0]
    have hsum_ne : pdist2 b (0, 0) + pdist2 d (0, 0) ≠ 0 := by positivity
    have hb0_ne : pdist2 b (0, 0) ≠ 0 := ne_of_gt hb0_pos
    ext <;> field_simp <;> ring
  have hstew := stewart_sq b d' u s
  change pdist2 ((1 - s) * b.1 + s * d'.1, (1 - s) * b.2 + s * d'.2) u ^ 2 = _ at hstew
  rw [← h0_eq] at hstew
  have hbd' : pdist2 b d' = b0 + d0 := by
    dsimp [d', r, b0, d0, pdist2]
    rw [show (b.1 - -(Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1) ^ 2 +
        (b.2 - -(Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.2) ^ 2 =
        (1 + Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hb0_ne : Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) ≠ 0 := ne_of_gt hb0_pos
    rw [add_mul, one_mul, div_mul_cancel₀ _ hb0_ne]
  have hd'_norm : pdist2 d' (0, 0) = d0 := by
    dsimp [d', r, b0, d0, pdist2]
    rw [show (- (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1 - 0) ^ 2 +
        (- (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.2 - 0) ^ 2 =
        (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hb0_ne : Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) ≠ 0 := ne_of_gt hb0_pos
    field_simp
  have hdu_bound : pdist2 d' u ≤ crossDist L d u := by
    by_cases hud : 0 < u.2 * d.1 - d.2 * u.1
    · rw [pdist2_comm]
      exact le_trans (rot_opposite_ray_le hu hb hd hb0_pos hbd_neg hud) (by rw [pdist2_comm]; exact pdist2_le_crossDist hL hd hu)
    · push_neg at hud
      have htri : pdist2 d' u ≤ d0 + pdist2 (0, 0) u := by
        rw [← hd'_norm]; exact pdist2_triangle d' (0, 0) u
      have hd_le_0 : d.2 = 0 → d.1 ≤ 0 := by
        intro hd0
        by_contra hd1; push_neg at hd1
        rw [hd0, zero_mul, sub_zero] at hbd_neg
        have : 0 ≤ b.2 * d.1 := mul_nonneg hb (le_of_lt hd1)
        linarith
      have hcd : pdist2 d (0, 0) + pdist2 (0, 0) u ≤ crossDist L d u := by
        dsimp [crossDist]
        split_ifs with hif
        · rcases hif with ⟨hpos, h0, _⟩ | ⟨hd0, hu0, hmax, hmin⟩
          · have h00 : u.2 * d.1 - d.2 * u.1 = 0 := le_antisymm hud h0
            have hw : (0, (0 : ℝ)) = ((1 - (-d.2 / (u.2 - d.2))) * d.1 + (-d.2 / (u.2 - d.2)) * u.1,
                (1 - (-d.2 / (u.2 - d.2))) * d.2 + (-d.2 / (u.2 - d.2)) * u.2) := by
              ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
            exact le_of_eq (pdist2_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
              ((div_le_one hpos).mpr (by linarith)) hw)
          · have hd1 := hd_le_0 hd0
            rcases le_or_gt u.1 0 with hu1 | hu1
            · have hmax0 : max d.1 u.1 = 0 := le_antisymm (max_le hd1 hu1) hmax
              rcases max_eq_iff.mp hmax0 with ⟨hd0', _⟩ | ⟨hu0', _⟩
              · dsimp [pdist2]; rw [hd0, hu0, hd0']; simp
              · dsimp [pdist2]; rw [hd0, hu0, hu0']; simp
            · dsimp [pdist2]; rw [hd0, hu0]
              simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
              rw [abs_of_nonpos hd1, abs_of_pos hu1, abs_of_nonpos (by linarith : d.1 - u.1 ≤ 0)]
              linarith
        · refine le_min le_rfl ?_
          exact crossDist_eq_zero_of_neg hL hd hu hud (fun hd0 hu0 => by
            have hd1 := hd_le_0 hd0
            refine ⟨hd1, ?_⟩
            by_contra hu1; push_neg at hu1
            have hnot : ¬ (0 ≤ max d.1 u.1 ∧ min d.1 u.1 ≤ L) := fun h' =>
              hif (Or.inr ⟨hd0, hu0, h'.1, h'.2⟩)
            rcases not_and_or.mp hnot with h1 | h2
            · linarith [le_max_right d.1 u.1]
            · linarith [min_le_left d.1 u.1])
      exact le_trans htri (by linarith)
  have hsq_du : pdist2 d' u ^ 2 ≤ crossDist L d u ^ 2 :=
    sq_le_sq' (by linarith [pdist2_nonneg d' u, pdist2_nonneg d' (0, 0), pdist2_nonneg (0, 0) u])
      (by exact hdu_bound)
  rw [hstew, hbd']
  nlinarith [mul_nonneg hs0 (show 0 ≤ s by exact hs0)]

end CandidateGluing

private theorem strict_long_cycle (n : ℕ) (hn : 5 ≤ n) : CycleReduction.StrictModel n := by
  exact strict_long_cycle_model n hn

private theorem meetsComparison_of_long_cycle (n : ℕ) (hn : 5 ≤ n) {X : Type*} [PseudoMetricSpace X]
    (hX : IsZeroHyperbolic X) : MeetsComparison (cycleGraph n) X :=
  CycleReduction.comparison_of_strict (by omega) (strict_long_cycle n hn) hX

theorem meetsComparison_of_cycleGraph (n : ℕ) (hn : 4 ≤ n) {X : Type*} [PseudoMetricSpace X]
    (hX : IsZeroHyperbolic X) : MeetsComparison (cycleGraph n) X := by
  rcases eq_or_lt_of_le hn with rfl | h
  · exact meetsComparison1D_to_meetsComparison (meetsComparison1D_of_cycle4 hX)
  · exact meetsComparison_of_long_cycle n h hX

/-- Class (B): Every `IsCycleGraph Γ` satisfies `MeetsComparison Γ X` for every `0`-hyperbolic `X`. -/
theorem meetsComparison_of_isCycleGraph {V : Type*} {Γ : SimpleGraph V}
    (hB : IsCycleGraph Γ) {X : Type*} [PseudoMetricSpace X] (hX : IsZeroHyperbolic X) :
    MeetsComparison Γ X := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hB
  exact meetsComparison_iso e (meetsComparison_of_cycleGraph n hn hX)

end ClassB_ZeroHyperbolic

/-! ## Complete 5-Way Equivalence Theorem -/

section MainTheorem

private theorem comparison_by_cases {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (h5 : InFiveClasses Γ) {X : Type*} [PseudoMetricSpace X] (hX : IsZeroHyperbolic X)
    (hcycle : IsCycleGraph Γ → MeetsComparison Γ X) :
    MeetsComparison Γ X := by
  rcases h5 with hA | hB | hC | hD | hE
  · exact meetsComparison_of_isTrivialMultipath hA
  · exact hcycle hB
  · exact meetsComparison_of_isKmJoinC4 hC hX
  · obtain ⟨m, _, ⟨e⟩⟩ := hD
    exact meetsComparison_iso e (meetsComparison_of_compK2DisjK1m m hX)
  · exact meetsComparison_of_isOctahedron3 hE hX

theorem meetsComparison_of_inFiveClasses {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (h5 : InFiveClasses Γ) {X : Type*} [PseudoMetricSpace X] (hX : IsZeroHyperbolic X) :
    MeetsComparison Γ X :=
  comparison_by_cases h5 hX (fun hB => meetsComparison_of_isCycleGraph hB hX)

/-- `(4) → (5)` (with `T_3`, `K_1 ∨ P_4`, `K_{2,2,2}` forbidden):
Graph-theoretic classification into the five explicit classes. -/
theorem inFiveClasses_of_no_minors {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (hno : ¬ HasFusionMinor tripodGraph Γ)
    (hnoP4 : ¬ HasFusionMinor k1JoinP4 Γ)
    (hno222 : ¬ HasFusionMinor k222 Γ) :
    InFiveClasses Γ := by
  by_cases hC4 : HasInducedCycle Γ 4
  · obtain ⟨_, f, hf⟩ := hC4
    rcases classify_of_induced_c4 hconn hno f hf with hB | hC | hD | hE
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hC))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hE)))
  · by_cases hCge5 : ∃ k : ℕ, 5 ≤ k ∧ HasInducedCycle Γ k
    · obtain ⟨k, hk, _, f, hf⟩ := hCge5
      exact Or.inr (Or.inl (isCycleGraph_of_induced_ge5 hconn hno hk f hf))
    · push Not at hCge5
      have hchord : ∀ k : ℕ, 4 ≤ k → ¬ HasInducedCycle Γ k := by
        intro k hk
        rcases eq_or_lt_of_le hk with rfl | h5
        · exact hC4
        · exact hCge5 k h5
      exact Or.inl (isTrivialMultipath_of_chordal hconn hno hnoP4 hno222 hchord)

private lemma hasFusionMinor_trans {U V W : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {K : SimpleGraph W} (h1 : HasFusionMinor H G) (h2 : HasFusionMinor G K) :
    HasFusionMinor H K := by
  obtain ⟨S₁, hne1, hdisj1, hconn1, hadj1, hnon1⟩ := h1
  obtain ⟨S₂, hne2, hdisj2, hconn2, hadj2, hnon2⟩ := h2
  let S : U → Set W := fun u => ⋃ v ∈ S₁ u, S₂ v
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨v, hv⟩ := hne1 u
    obtain ⟨w, hw⟩ := hne2 v
    exact ⟨w, Set.mem_biUnion hv hw⟩
  · intro u₁ u₂ hu
    rw [Set.disjoint_left]
    intro w hw1 hw2
    rw [Set.mem_iUnion₂] at hw1 hw2
    obtain ⟨v₁, hv₁, hw₁⟩ := hw1
    obtain ⟨v₂, hv₂, hw₂⟩ := hw2
    have hvne : v₁ ≠ v₂ := by
      intro h; subst h
      exact Set.disjoint_left.mp (hdisj1 u₁ u₂ hu) hv₁ hv₂
    exact Set.disjoint_left.mp (hdisj2 v₁ v₂ hvne) hw₁ hw₂
  · intro u
    obtain ⟨v₀, hv₀⟩ := hne1 u
    obtain ⟨w₀, hw₀⟩ := hne2 v₀
    refine { nonempty := ⟨⟨w₀, Set.mem_biUnion hv₀ hw₀⟩⟩, preconnected := fun ⟨w, hw⟩ ⟨w', hw'⟩ => ?_ }
    rw [Set.mem_iUnion₂] at hw hw'
    obtain ⟨v, hv, hw_mem⟩ := hw
    obtain ⟨v', hv', hw'_mem⟩ := hw'
    have hreach_v : (G.induce (S₁ u)).Reachable ⟨v, hv⟩ ⟨v', hv'⟩ := (hconn1 u).preconnected _ _
    -- Lift walk in `G.induce (S₁ u)` to `K.induce (S u)`
    have lift_walk : ∀ {a b : S₁ u}, (G.induce (S₁ u)).Walk a b →
        ∀ {wa wb : W} (hwa : wa ∈ S₂ a.1) (hwb : wb ∈ S₂ b.1),
        (K.induce (S u)).Reachable ⟨wa, Set.mem_biUnion a.2 hwa⟩ ⟨wb, Set.mem_biUnion b.2 hwb⟩ := by
      intro a b walk
      induction walk with
      | @nil v' =>
        intro wa wb hwa hwb
        have hr : (K.induce (S₂ v'.1)).Reachable ⟨wa, hwa⟩ ⟨wb, hwb⟩ := (hconn2 v'.1).preconnected _ _
        obtain ⟨w_k⟩ := hr
        exact ⟨w_k.map (⟨fun z => ⟨z.1, Set.mem_biUnion v'.2 z.2⟩, fun h => h⟩ :
          K.induce (S₂ v'.1) →g K.induce (S u))⟩
      | @cons x y z hxy _ ih =>
        intro wa wb hwa hwb
        obtain ⟨wy, hwy, wy', hwy', hadj_y⟩ := hadj2 x.1 y.1 hxy
        have h1 : (K.induce (S u)).Reachable ⟨wa, Set.mem_biUnion x.2 hwa⟩ ⟨wy, Set.mem_biUnion x.2 hwy⟩ := by
          obtain ⟨w_k⟩ := (hconn2 x.1).preconnected ⟨wa, hwa⟩ ⟨wy, hwy⟩
          exact ⟨w_k.map (⟨fun t => ⟨t.1, Set.mem_biUnion x.2 t.2⟩, fun h => h⟩ :
            K.induce (S₂ x.1) →g K.induce (S u))⟩
        have h2 : (K.induce (S u)).Adj ⟨wy, Set.mem_biUnion x.2 hwy⟩ ⟨wy', Set.mem_biUnion y.2 hwy'⟩ := hadj_y
        exact (h1.trans h2.reachable).trans (ih hwy' hwb)
    obtain ⟨walk⟩ := hreach_v
    exact lift_walk walk hw_mem hw'_mem
  · intro u₁ u₂ hadj
    obtain ⟨v₁, hv₁, v₂, hv₂, hgv⟩ := hadj1 u₁ u₂ hadj
    obtain ⟨w₁, hw₁, w₂, hw₂, hkw⟩ := hadj2 v₁ v₂ hgv
    exact ⟨w₁, Set.mem_biUnion hv₁ hw₁, w₂, Set.mem_biUnion hv₂ hw₂, hkw⟩
  · intro u₁ u₂ hne hnon
    obtain ⟨v₁, hv₁, v₂, hv₂, hgn⟩ := hnon1 u₁ u₂ hne hnon
    have hvne : v₁ ≠ v₂ := by
      intro h; subst h
      exact Set.disjoint_left.mp (hdisj1 u₁ u₂ hne) hv₁ hv₂
    obtain ⟨w₁, hw₁, w₂, hw₂, hkn⟩ := hnon2 v₁ v₂ hvne hgn
    exact ⟨w₁, Set.mem_biUnion hv₁ hw₁, w₂, Set.mem_biUnion hv₂ hw₂, hkn⟩

private lemma k1JoinP4_has_tripod_minor : HasFusionMinor tripodGraph k1JoinP4 := by
  let c₀ : Unit ⊕ Fin 4 := .inl ()
  let a₀ : Unit ⊕ Fin 4 := .inr 0
  let a₁ : Unit ⊕ Fin 4 := .inr 1
  let a₂ : Unit ⊕ Fin 4 := .inr 2
  let a₃ : Unit ⊕ Fin 4 := .inr 3
  refine hasFusionMinor_tripod_of_finsets {c₀} {a₀} {a₁, a₂} {a₃}
    (by simp) (by simp) (by simp) (by simp)
    (by simp [c₀, a₀]) (by simp [c₀, a₁, a₂]) (by simp [c₀, a₃])
    (by simp [a₀, a₁, a₂]) (by simp [a₀, a₃]) (by simp [a₁, a₂, a₃])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine { nonempty := ⟨⟨c₀, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨a₀, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨a₁, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    have hadj : k1JoinP4.Adj a₁ a₂ := by simp [k1JoinP4, a₁, a₂]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj)
    · exact SimpleGraph.Adj.reachable (by exact hadj.symm)
    · exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨a₃, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _
  · exact ⟨c₀, by simp, a₀, by simp, by simp [k1JoinP4, c₀, a₀]⟩
  · exact ⟨c₀, by simp, a₁, by simp, by simp [k1JoinP4, c₀, a₁]⟩
  · exact ⟨c₀, by simp, a₃, by simp, by simp [k1JoinP4, c₀, a₃]⟩
  · exact ⟨a₀, by simp, a₂, by simp, by simp [k1JoinP4, a₀, a₂]⟩
  · exact ⟨a₀, by simp, a₃, by simp, by simp [k1JoinP4, a₀, a₃]⟩
  · exact ⟨a₁, by simp, a₃, by simp, by simp [k1JoinP4, a₁, a₃]⟩

private lemma k222_has_tripod_minor : HasFusionMinor tripodGraph k222 := by
  let c₀ : Fin 3 × Fin 2 := (1, 1)
  let a₀ : Fin 3 × Fin 2 := (0, 0)
  let a₁ : Fin 3 × Fin 2 := (2, 0)
  let b₀ : Fin 3 × Fin 2 := (0, 1)
  let b₁ : Fin 3 × Fin 2 := (1, 0)
  let b₂ : Fin 3 × Fin 2 := (2, 1)
  refine hasFusionMinor_tripod_of_finsets {c₀} {a₀} {a₁} {b₀, b₁, b₂}
    (by simp) (by simp) (by simp) (by simp)
    (by simp [c₀, a₀]) (by simp [c₀, a₁]) (by simp [c₀, b₀, b₁, b₂])
    (by simp [a₀, a₁]) (by simp [a₀, b₀, b₁, b₂]) (by simp [a₁, b₀, b₁, b₂])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine { nonempty := ⟨⟨c₀, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨a₀, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨a₁, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨b₀, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    have hadj01 : k222.Adj b₀ b₁ := by simp [k222, b₀, b₁]
    have hadj12 : k222.Adj b₁ b₂ := by simp [k222, b₁, b₂]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj01)
    · exact (SimpleGraph.Adj.reachable (by exact hadj01 : (k222.induce _).Adj ⟨b₀, by simp⟩ ⟨b₁, by simp⟩)).trans
        (SimpleGraph.Adj.reachable (by exact hadj12 : (k222.induce _).Adj ⟨b₁, by simp⟩ ⟨b₂, by simp⟩))
    · exact SimpleGraph.Adj.reachable (by exact hadj01.symm)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj12)
    · exact (SimpleGraph.Adj.reachable (by exact hadj12.symm : (k222.induce _).Adj ⟨b₂, by simp⟩ ⟨b₁, by simp⟩)).trans
        (SimpleGraph.Adj.reachable (by exact hadj01.symm : (k222.induce _).Adj ⟨b₁, by simp⟩ ⟨b₀, by simp⟩))
    · exact SimpleGraph.Adj.reachable (by exact hadj12.symm)
    · exact SimpleGraph.Reachable.refl _
  · exact ⟨c₀, by simp, a₀, by simp, by simp [k222, c₀, a₀]⟩
  · exact ⟨c₀, by simp, a₁, by simp, by simp [k222, c₀, a₁]⟩
  · exact ⟨c₀, by simp, b₀, by simp, by simp [k222, c₀, b₀]⟩
  · exact ⟨a₀, by simp, a₁, by simp, by simp [k222, a₀, a₁]⟩
  · exact ⟨a₀, by simp, b₂, by simp, by simp [k222, a₀, b₂]⟩
  · exact ⟨a₁, by simp, b₀, by simp, by simp [k222, a₁, b₀]⟩

/-- Graph classification independent of the metric comparison theorem for long cycles. -/
theorem no_tripod_minor_iff_five_classes {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} (hconn : Γ.Connected) :
    ¬ HasFusionMinor tripodGraph Γ ↔ InFiveClasses Γ := by
  constructor
  · intro hno
    exact inFiveClasses_of_no_minors hconn hno
      (fun h => hno (hasFusionMinor_trans k1JoinP4_has_tripod_minor h))
      (fun h => hno (hasFusionMinor_trans k222_has_tripod_minor h))
  · intro h5
    by_cases h : IsCycleGraph Γ
    · exact no_tripod_minor_of_cycle h
    · exact no_tripod_minor_of_unitTripod_meetsComparison
        (comparison_by_cases h5 unitTripod_isZeroHyperbolic (fun hc => (h hc).elim))

/-- The four-point test space characterizes the graph classes, including all cycles. -/
theorem unit_tripod_iff_five_classes {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} (hconn : Γ.Connected) :
    MeetsComparison Γ UnitTripod ↔ InFiveClasses Γ := by
  refine ⟨fun h => (no_tripod_minor_iff_five_classes hconn).mp
    (no_tripod_minor_of_unitTripod_meetsComparison h), fun h5 => ?_⟩
  apply comparison_by_cases h5 unitTripod_isZeroHyperbolic
  rintro ⟨n, hn, ⟨e⟩⟩
  let _ : NeZero n := ⟨by omega⟩
  exact meetsComparison_iso e (CycleTripod.unit_cycle n)

def FiveWayComparison {V : Type*} [Fintype V] (Γ : SimpleGraph V) : Prop :=
    List.TFAE [
      ∀ (X : Type) [PseudoMetricSpace X], IsZeroHyperbolic X → MeetsComparison Γ X,
      ∀ {ι : Type} [Fintype ι] (X : ι → Type) [∀ i, PseudoMetricSpace (X i)],
        (∀ i, IsZeroHyperbolic (X i)) → MeetsComparison Γ (L2Prod X),
      MeetsComparison Γ UnitTripod,
      ¬ HasFusionMinor tripodGraph Γ,
      InFiveClasses Γ
    ]

private theorem five_way_by_cases {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (hcycle : IsCycleGraph Γ → ∀ (X : Type) [PseudoMetricSpace X],
      IsZeroHyperbolic X → MeetsComparison Γ X) : FiveWayComparison Γ := by
  unfold FiveWayComparison
  tfae_have 1 → 2 := by
    intro h1 ι _ X _ hX
    exact meetsComparison_l2Prod X (fun i => h1 (X i) (hX i))
  tfae_have 2 → 3 := by
    intro h2
    let f_iso : UnitTripod → L2Prod (fun _ : Unit => UnitTripod) := fun x => ⟨fun _ => x⟩
    have hf_dist : ∀ x y : UnitTripod, dist (f_iso x) (f_iso y) = dist x y := by
      intro x y
      have hsq : dist (f_iso x) (f_iso y) = Real.sqrt (dist x y ^ 2) := by
        simp [f_iso, dist, l2Dist]
      rw [hsq, Real.sqrt_sq dist_nonneg]
    intro g
    obtain ⟨d, h, hadj, hnon⟩ := h2 (fun _ : Unit => UnitTripod) (fun _ => unitTripod_isZeroHyperbolic) (f_iso ∘ g)
    refine ⟨d, h, ?_, ?_⟩
    · intro u v huv
      simpa [hf_dist] using hadj u v huv
    · intro u v hne hn
      simpa [hf_dist] using hnon u v hne hn
  tfae_have 3 → 4 := no_tripod_minor_of_unitTripod_meetsComparison
  tfae_have 5 → 1 := fun h5 X _ hX => comparison_by_cases h5 hX (fun h => hcycle h X hX)
  tfae_have 4 → 5 := (no_tripod_minor_iff_five_classes hconn).mp
  tfae_finish

/-- Excludes only graphs that are themselves cycles of length at least five. -/
theorem five_way_except_long_cycles {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (hex : ∀ n : ℕ, 5 ≤ n → ¬ Nonempty (Γ ≃g cycleGraph n)) : FiveWayComparison Γ := by
  apply five_way_by_cases hconn
  rintro ⟨n, hn, ⟨e⟩⟩ X _ hX
  rcases eq_or_lt_of_le hn with rfl | h
  · exact meetsComparison_iso e (meetsComparison1D_to_meetsComparison (meetsComparison1D_of_cycle4 hX))
  · exact (hex n h ⟨e⟩).elim

theorem complete_five_way_equivalence {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} (hconn : Γ.Connected) : FiveWayComparison Γ :=
  five_way_by_cases hconn (fun h _ _ hX => meetsComparison_of_isCycleGraph h hX)

end MainTheorem

/-! ## Corollaries 1 & 2 -/

section Corollaries

/-- **Corollary 1 (1D Characterization of 0-Hyperbolicity)**:
A pseudometric space `X` is `0`-hyperbolic if and only if for every `m : ℕ`,
`X` satisfies `(K_m ∨ C_4)`-comparison with a 1-dimensional (`ℝ`) Euclidean model. -/
theorem zeroHyperbolic_iff_kmJoinC4_1D {X : Type*} [PseudoMetricSpace X] :
    IsZeroHyperbolic X ↔ ∀ m : ℕ, MeetsComparison1D (kmJoinC4 m) X := by
  constructor
  · intro hX m
    exact meetsComparison1D_of_kmJoinC4 m hX
  · intro h a b c d
    let f : Fin 4 ⊕ Fin 0 → X := fun v => match v with
      | .inl 0 => a
      | .inl 1 => c
      | .inl 2 => b
      | .inl 3 => d
      | .inr i => i.elim0
    obtain ⟨g, hadj, hnon⟩ := h 0 f
    have h01 : |g (.inl 0) - g (.inl 1)| ≤ dist a c := by
      simpa [f, Real.dist_eq] using hadj (.inl 0) (.inl 1) (by simp [kmJoinC4, cycleGraph])
    have h12 : |g (.inl 1) - g (.inl 2)| ≤ dist c b := by
      simpa [f, Real.dist_eq] using hadj (.inl 1) (.inl 2) (by simp [kmJoinC4, cycleGraph])
    have h23 : |g (.inl 2) - g (.inl 3)| ≤ dist b d := by
      simpa [f, Real.dist_eq] using hadj (.inl 2) (.inl 3) (by simp [kmJoinC4, cycleGraph])
    have h30 : |g (.inl 3) - g (.inl 0)| ≤ dist d a := by
      simpa [f, Real.dist_eq] using hadj (.inl 3) (.inl 0) (by simp [kmJoinC4, cycleGraph]; decide)
    have h02 : dist a b ≤ |g (.inl 0) - g (.inl 2)| := by
      simpa [f, Real.dist_eq] using hnon (.inl 0) (.inl 2) (by decide) (by simp [kmJoinC4, cycleGraph]; intro h; revert h; decide)
    have h13 : dist c d ≤ |g (.inl 1) - g (.inl 3)| := by
      simpa [f, Real.dist_eq] using hnon (.inl 1) (.inl 3) (by decide) (by simp [kmJoinC4, cycleGraph])
    rw [le_max_iff]
    have h1D : |g (.inl 0) - g (.inl 2)| + |g (.inl 1) - g (.inl 3)| ≤
        max (|g (.inl 0) - g (.inl 1)| + |g (.inl 2) - g (.inl 3)|)
            (|g (.inl 0) - g (.inl 3)| + |g (.inl 1) - g (.inl 2)|) := by
      rcases abs_cases (g (.inl 0) - g (.inl 2)) with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
      rcases abs_cases (g (.inl 1) - g (.inl 3)) with ⟨hB, _⟩ | ⟨hB, _⟩ <;>
      rcases abs_cases (g (.inl 0) - g (.inl 1)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (g (.inl 2) - g (.inl 3)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (g (.inl 0) - g (.inl 3)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (g (.inl 1) - g (.inl 2)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      simp only [le_max_iff] <;> first | (left; linarith) | (right; linarith)
    rcases le_max_iff.mp h1D with hL | hR
    · left; linarith [dist_comm c b]
    · right; linarith [abs_sub_comm (g (.inl 0)) (g (.inl 3)), dist_comm a d, dist_comm b c]

/-- **Corollary 2 (Sharp Cross-Polytope Threshold)**:
`O_3` holds on all `0`-hyperbolic spaces and their finite `ℓ₂`-products, while `K_1 ∨ O_3`
and `O_k` (`k ≥ 4`) all contain `T_3` as a fusion minor (and `O_k` contains `C_4`),
so `O_4`-comparison fails on `UnitTripod`. -/
theorem octahedron_sharp_threshold :
    (∀ (X : Type) [PseudoMetricSpace X], IsZeroHyperbolic X → MeetsComparison (octahedron 3) X) ∧
    (∀ {ι : Type} [Fintype ι] (X : ι → Type) [∀ i, PseudoMetricSpace (X i)],
      (∀ i, IsZeroHyperbolic (X i)) → MeetsComparison (octahedron 3) (L2Prod X)) ∧
    HasFusionMinor tripodGraph k1JoinO3 ∧
    (∀ k : ℕ, 4 ≤ k → HasFusionMinor tripodGraph (octahedron k) ∧ HasFusionMinor (cycleGraph 4) (octahedron k)) ∧
    ¬ MeetsComparison (octahedron 4) UnitTripod := by
  refine ⟨fun X _ hX => meetsComparison_of_octahedron3 hX,
    fun X _ hX => meetsComparison_l2Prod X (fun i => meetsComparison_of_octahedron3 (hX i)),
    k1JoinO3_has_tripod_minor,
    fun k hk => ⟨octahedron_ge4_has_tripod_minor k hk, octahedron_ge2_has_c4_minor k (by omega)⟩,
    ?_⟩
  intro h
  exact no_tripod_minor_of_unitTripod_meetsComparison h (octahedron_ge4_has_tripod_minor 4 le_rfl)

end Corollaries

/-! ## Concrete Non-Degenerate Examples -/

section Examples

example : MeetsComparison (octahedron 3) UnitTripod :=
  meetsComparison_of_octahedron3 unitTripod_isZeroHyperbolic

example : MeetsComparison (kmJoinC4 2) UnitTripod :=
  meetsComparison1D_to_meetsComparison (meetsComparison1D_of_kmJoinC4 2 unitTripod_isZeroHyperbolic)

example : MeetsComparison (compK2DisjK1m 3) UnitTripod :=
  meetsComparison_of_compK2DisjK1m 3 unitTripod_isZeroHyperbolic

example : ¬ MeetsComparison (octahedron 4) UnitTripod :=
  octahedron_sharp_threshold.2.2.2.2

example : HasFusionMinor tripodGraph k1JoinO3 :=
  k1JoinO3_has_tripod_minor

end Examples

