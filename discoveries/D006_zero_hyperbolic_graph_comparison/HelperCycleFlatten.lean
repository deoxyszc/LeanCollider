import HelperCycleStraighten
import HelperCycleStrict
import HelperGeom
import Mathlib.Tactic

namespace CycleFlatten

open CycleConvex

local instance : Sub (ℝ × ℝ) := ⟨fun a b => (a.1 - b.1, a.2 - b.2)⟩
local instance : Neg (ℝ × ℝ) := ⟨fun a => (-a.1, -a.2)⟩
local instance : Zero (ℝ × ℝ) := ⟨(0, 0)⟩

private noncomputable def toE (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

private lemma toE_dist (u v : ℝ × ℝ) : dist (toE u) (toE v) = pdist u v := by
  rw [EuclideanSpace.dist_eq]
  dsimp [pdist, sqdist, toE]
  congr 1
  simp [Fin.sum_univ_two, Real.dist_eq]

private lemma euclid_variance {d : ℕ} (a b c : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dist a ((1 - t) • b + t • c) ^ 2 =
      (1 - t) * dist a b ^ 2 + t * dist a c ^ 2 - t * (1 - t) * dist b c ^ 2 := by
  have hsq : ∀ u v : EuclideanSpace ℝ (Fin d),
      dist u v ^ 2 = ∑ i : Fin d, (u i - v i) ^ 2 := fun u v => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1; ext i; rw [Real.dist_eq, sq_abs]
  rw [hsq, hsq, hsq, hsq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma euclid_collinear_eq {d : ℕ} (a b m : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : dist a m ≤ s * dist a b) (h2 : dist m b ≤ (1 - s) * dist a b) :
    m = (1 - s) • a + s • b := by
  have hsq : dist m ((1 - s) • a + s • b) ^ 2 ≤ 0 := by
    rw [euclid_variance m a b s, dist_comm m a]
    have h1sq : dist a m ^ 2 ≤ (s * dist a b) ^ 2 :=
      sq_le_sq' (by linarith [dist_nonneg (x := a) (y := m), dist_nonneg (x := a) (y := b)]) h1
    have h2sq : dist m b ^ 2 ≤ ((1 - s) * dist a b) ^ 2 :=
      sq_le_sq' (by linarith [dist_nonneg (x := m) (y := b), dist_nonneg (x := a) (y := b)]) h2
    have h1' : (1 - s) * dist a m ^ 2 ≤ (1 - s) * (s * dist a b) ^ 2 :=
      mul_le_mul_of_nonneg_left h1sq (by linarith)
    have h2' : s * dist m b ^ 2 ≤ s * ((1 - s) * dist a b) ^ 2 :=
      mul_le_mul_of_nonneg_left h2sq hs0
    have hid : (1 - s) * (s * dist a b) ^ 2 + s * ((1 - s) * dist a b) ^ 2 -
        s * (1 - s) * dist a b ^ 2 = 0 := by ring
    linarith
  have hd0 : dist m ((1 - s) • a + s • b) = 0 := by
    nlinarith [sq_nonneg (dist m ((1 - s) • a + s • b)),
      dist_nonneg (x := m) (y := (1 - s) • a + s • b)]
  exact dist_eq_zero.mp hd0

private lemma crossing_sq_mono {s a b c a' b' c' : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c' ≤ c) :
    (1 - s) * a + s * b - s * (1 - s) * c ≤ (1 - s) * a' + s * b' - s * (1 - s) * c' := by
  have h1 : (1 - s) * a ≤ (1 - s) * a' := mul_le_mul_of_nonneg_left ha (by linarith)
  have h2 : s * b ≤ s * b' := mul_le_mul_of_nonneg_left hb hs0
  have h3 : s * (1 - s) * c' ≤ s * (1 - s) * c :=
    mul_le_mul_of_nonneg_left hc (mul_nonneg hs0 (by linarith))
  linarith

/-- Crossing diagonal lemma in any `C_4`-comparison space. -/
lemma c4_crossing_lemma {X : Type*} [PseudoMetricSpace X]
    (hC4 : MeetsComparison (cycleGraph 4) X)
    {x y z w : X} {x' y' z' w' : ℝ × ℝ}
    (hseg : SegIntersect x' z' y' w')
    (hxy : dist x y ≤ pdist x' y') (hyz : dist y z ≤ pdist y' z')
    (hzw : dist z w ≤ pdist z' w') (hwx : dist w x ≤ pdist w' x')
    (hxz : pdist x' z' ≤ dist x z) :
    dist y w ≤ pdist y' w' := by
  rcases hseg with ⟨s, t, hs0, hs1, ht0, ht1, hcross⟩
  by_contra hlt
  push Not at hlt
  let f : Fin 4 → X := ![x, y, z, w]
  obtain ⟨d, g, hedge, hnon⟩ := hC4 f
  have h01 : dist (g 0) (g 1) ≤ pdist x' y' :=
    le_trans (hedge 0 1 (by simp [cycleGraph])) (by simpa [f] using hxy)
  have h12 : dist (g 1) (g 2) ≤ pdist y' z' :=
    le_trans (hedge 1 2 (by simp [cycleGraph])) (by simpa [f] using hyz)
  have h23 : dist (g 2) (g 3) ≤ pdist z' w' :=
    le_trans (hedge 2 3 (by simp [cycleGraph])) (by simpa [f] using hzw)
  have h30 : dist (g 3) (g 0) ≤ pdist w' x' :=
    le_trans (hedge 3 0 ⟨by decide, Or.inr (by decide)⟩) (by simpa [f] using hwx)
  have h02 : pdist x' z' ≤ dist (g 0) (g 2) := by
    have h := hnon 0 2 (by decide) (by intro h; have := h.2; revert this; decide)
    have hf0 : f 0 = x := rfl; have hf2 : f 2 = z := rfl
    rw [hf0, hf2] at h; linarith
  have h13 : pdist y' w' < dist (g 1) (g 3) := by
    have h := hnon 1 3 (by decide) (by intro h; have := h.2; revert this; decide)
    have hf1 : f 1 = y := rfl; have hf3 : f 3 = w := rfl
    rw [hf1, hf3] at h; linarith
  have hd := toE_dist
  let p' : ℝ × ℝ := ((1 - s) * x'.1 + s * z'.1, (1 - s) * x'.2 + s * z'.2)
  have hp'_1 : toE p' = (1 - s) • toE x' + s • toE z' := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  have hp'_2 : toE p' = (1 - t) • toE y' + t • toE w' := by
    apply PiLp.ext; intro i; fin_cases i
    · exact congrArg Prod.fst hcross
    · exact congrArg Prod.snd hcross
  let q'' : EuclideanSpace ℝ (Fin d) := (1 - t) • g 1 + t • g 3
  have h1t : 0 ≤ 1 - t := by linarith
  have hsq_x : dist (g 0) q'' ^ 2 ≤ dist (toE x') (toE p') ^ 2 := by
    rw [euclid_variance (g 0) (g 1) (g 3) t, hp'_2, euclid_variance (toE x') (toE y') (toE w') t]
    have h1 : dist (g 0) (g 1) ^ 2 ≤ dist (toE x') (toE y') ^ 2 := by
      rw [hd]; exact sq_le_sq' (by linarith [dist_nonneg (x := g 0) (y := g 1), pdist_nonneg' x' y']) h01
    have h2 : dist (g 0) (g 3) ^ 2 ≤ dist (toE x') (toE w') ^ 2 := by
      rw [dist_comm (g 0) (g 3), hd, pdist_comm x' w']
      exact sq_le_sq' (by linarith [dist_nonneg (x := g 3) (y := g 0), pdist_nonneg' w' x']) h30
    have h3 : dist (toE y') (toE w') ^ 2 ≤ dist (g 1) (g 3) ^ 2 := by
      rw [hd]; exact sq_le_sq' (by linarith [pdist_nonneg' y' w', dist_nonneg (x := g 1) (y := g 3)]) (le_of_lt h13)
    nlinarith [mul_nonneg ht0 h1t]
  have hsq_z : dist (g 2) q'' ^ 2 ≤ dist (toE z') (toE p') ^ 2 := by
    rw [euclid_variance (g 2) (g 1) (g 3) t, hp'_2, euclid_variance (toE z') (toE y') (toE w') t]
    have h1 : dist (g 2) (g 1) ^ 2 ≤ dist (toE z') (toE y') ^ 2 := by
      rw [dist_comm (g 2) (g 1), hd, pdist_comm z' y']
      exact sq_le_sq' (by linarith [dist_nonneg (x := g 1) (y := g 2), pdist_nonneg' y' z']) h12
    have h2 : dist (g 2) (g 3) ^ 2 ≤ dist (toE z') (toE w') ^ 2 := by
      rw [hd]; exact sq_le_sq' (by linarith [dist_nonneg (x := g 2) (y := g 3), pdist_nonneg' z' w']) h23
    have h3 : dist (toE y') (toE w') ^ 2 ≤ dist (g 1) (g 3) ^ 2 := by
      rw [hd]; exact sq_le_sq' (by linarith [pdist_nonneg' y' w', dist_nonneg (x := g 1) (y := g 3)]) (le_of_lt h13)
    nlinarith [mul_nonneg ht0 h1t]
  have hle_x : dist (g 0) q'' ≤ dist (toE x') (toE p') := by
    nlinarith [dist_nonneg (x := g 0) (y := q''), dist_nonneg (x := toE x') (y := toE p')]
  have hle_z : dist (g 2) q'' ≤ dist (toE z') (toE p') := by
    nlinarith [dist_nonneg (x := g 2) (y := q''), dist_nonneg (x := toE z') (y := toE p')]
  have h_a : toE x' - ((1 - s) • toE x' + s • toE z') = s • (toE x' - toE z') := by
    apply PiLp.ext; intro i; simp; ring
  have h_b : ((1 - s) • toE x' + s • toE z') - toE z' = (1 - s) • (toE x' - toE z') := by
    apply PiLp.ext; intro i; simp; ring
  have hdxp : dist (toE x') (toE p') = s * pdist x' z' := by
    rw [hp'_1, dist_eq_norm, h_a, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm, hd]
  have hdzp : dist (toE p') (toE z') = (1 - s) * pdist x' z' := by
    rw [hp'_1, dist_eq_norm, h_b, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hd]
  have hp'_col : dist (toE x') (toE p') + dist (toE p') (toE z') = pdist x' z' := by
    rw [hdxp, hdzp]; ring
  by_cases ht_eq : t = 0 ∨ t = 1
  · rcases ht_eq with rfl | rfl
    · have hp_y : p' = y' := by
        have h1 := congrArg Prod.fst hcross; have h2 := congrArg Prod.snd hcross
        dsimp [p'] at *; ext <;> linarith
      have hg1 : g 1 = (1 - s) • g 0 + s • g 2 := euclid_collinear_eq (g 0) (g 2) (g 1) s hs0 hs1
        (le_trans h01 (by rw [← hp_y, ← toE_dist x' p', hdxp]; exact mul_le_mul_of_nonneg_left h02 hs0))
        (le_trans h12 (by rw [← hp_y, ← toE_dist p' z', hdzp]; exact mul_le_mul_of_nonneg_left h02 (by linarith)))
      have hsq_31 : dist (g 3) (g 1) ^ 2 ≤ pdist w' y' ^ 2 := by
        rw [hg1, euclid_variance (g 3) (g 0) (g 2) s, ← hd, ← hp_y, hp'_1,
          euclid_variance (toE w') (toE x') (toE z') s, hd, hd, hd]
        exact crossing_sq_mono hs0 hs1
          (sq_le_sq' (by linarith [dist_nonneg (x := g 3) (y := g 0), pdist_nonneg' w' x']) h30)
          (by rw [dist_comm (g 3) (g 2), pdist_comm w' z']; exact sq_le_sq' (by linarith [dist_nonneg (x := g 2) (y := g 3), pdist_nonneg' z' w']) h23)
          (sq_le_sq' (by linarith [pdist_nonneg' x' z', dist_nonneg (x := g 0) (y := g 2)]) h02)
      rw [dist_comm (g 3) (g 1), pdist_comm w' y'] at hsq_31
      have hsq_lt : pdist y' w' ^ 2 < dist (g 1) (g 3) ^ 2 :=
        sq_lt_sq' (by linarith [pdist_nonneg' y' w', dist_nonneg (x := g 1) (y := g 3)]) h13
      linarith
    · have hp_w : p' = w' := by
        have h1 := congrArg Prod.fst hcross; have h2 := congrArg Prod.snd hcross
        dsimp [p'] at *; ext <;> linarith
      have hg3 : g 3 = (1 - s) • g 0 + s • g 2 := euclid_collinear_eq (g 0) (g 2) (g 3) s hs0 hs1
        (by rw [dist_comm (g 0) (g 3)]; exact le_trans h30 (by rw [pdist_comm w' x', ← hp_w, ← toE_dist x' p', hdxp]; exact mul_le_mul_of_nonneg_left h02 hs0))
        (by rw [dist_comm (g 3) (g 2)]; exact le_trans h23 (by rw [pdist_comm z' w', ← hp_w, ← toE_dist p' z', hdzp]; exact mul_le_mul_of_nonneg_left h02 (by linarith)))
      have hsq_13 : dist (g 1) (g 3) ^ 2 ≤ pdist y' w' ^ 2 := by
        rw [hg3, euclid_variance (g 1) (g 0) (g 2) s, ← hd, ← hp_w, hp'_1,
          euclid_variance (toE y') (toE x') (toE z') s, hd, hd, hd]
        exact crossing_sq_mono hs0 hs1
          (by rw [dist_comm (g 1) (g 0), pdist_comm y' x']; exact sq_le_sq' (by linarith [dist_nonneg (x := g 0) (y := g 1), pdist_nonneg' x' y']) h01)
          (sq_le_sq' (by linarith [dist_nonneg (x := g 1) (y := g 2), pdist_nonneg' y' z']) h12)
          (sq_le_sq' (by linarith [pdist_nonneg' x' z', dist_nonneg (x := g 0) (y := g 2)]) h02)
      have hsq_lt : pdist y' w' ^ 2 < dist (g 1) (g 3) ^ 2 :=
        sq_lt_sq' (by linarith [pdist_nonneg' y' w', dist_nonneg (x := g 1) (y := g 3)]) h13
      linarith
  · have ht_pos : 0 < t * (1 - t) := by
      have : 0 < t := lt_of_le_of_ne ht0 (fun h => ht_eq (Or.inl h.symm))
      have : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 (fun h => ht_eq (Or.inr h))]
      positivity
    have hlt_x : dist (g 0) q'' < dist (toE x') (toE p') := by
      have h1 : dist (g 0) (g 1) ^ 2 ≤ dist (toE x') (toE y') ^ 2 := by
        rw [hd]; exact sq_le_sq' (by linarith [dist_nonneg (x := g 0) (y := g 1), pdist_nonneg' x' y']) h01
      have h2 : dist (g 0) (g 3) ^ 2 ≤ dist (toE x') (toE w') ^ 2 := by
        rw [dist_comm (g 0) (g 3), hd, pdist_comm x' w']
        exact sq_le_sq' (by linarith [dist_nonneg (x := g 3) (y := g 0), pdist_nonneg' w' x']) h30
      have h3 : dist (toE y') (toE w') ^ 2 < dist (g 1) (g 3) ^ 2 := by
        rw [hd]; exact sq_lt_sq' (by linarith [pdist_nonneg' y' w', dist_nonneg (x := g 1) (y := g 3)]) h13
      have hsq_lt : dist (g 0) q'' ^ 2 < dist (toE x') (toE p') ^ 2 := by
        rw [euclid_variance (g 0) (g 1) (g 3) t, hp'_2, euclid_variance (toE x') (toE y') (toE w') t]
        have h12_sq : (1 - t) * dist (g 0) (g 1) ^ 2 + t * dist (g 0) (g 3) ^ 2 ≤
            (1 - t) * dist (toE x') (toE y') ^ 2 + t * dist (toE x') (toE w') ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 h1t) (mul_le_mul_of_nonneg_left h2 ht0)
        have hstrict : 0 < t * (1 - t) * (dist (g 1) (g 3) ^ 2 - dist (toE y') (toE w') ^ 2) :=
          mul_pos ht_pos (sub_pos.mpr h3)
        linarith [h12_sq, hstrict]
      nlinarith [dist_nonneg (x := g 0) (y := q''), dist_nonneg (x := toE x') (y := toE p')]
    have hlt_sum : dist (g 0) (g 2) < pdist x' z' := by
      rw [← hp'_col, dist_comm (toE p') (toE z')]
      exact lt_of_le_of_lt (dist_triangle (g 0) q'' (g 2)) (by rw [dist_comm q'' (g 2)]; linarith)
    linarith

/-- Gluing dominance for any `C_4`-comparison space `X`:
when `P` is in `y ≥ 0` with `P 0 = (0,0)`, `P (m-1) = (L,0)` and `C` is in `y ≤ 0`,
`dist (f i) (f m) ≤ crossDist L C (P i)` for every `i < m`. -/
lemma c4_glue_dom {X : Type*} [PseudoMetricSpace X]
    (hC4 : MeetsComparison (cycleGraph 4) X)
    {x y z w : X} {L : ℝ} (hL : 0 < L) {p C : ℝ × ℝ}
    (hp : 0 ≤ p.2) (hC : C.2 ≤ 0)
    (hxz : dist x z = L)
    (hxy : dist x y ≤ pdist (0, 0) p) (hyz : dist y z ≤ pdist p (L, 0))
    (hzw : dist z w = pdist (L, 0) C) (hwx : dist w x = pdist C (0, 0)) :
    dist y w ≤ crossDist L C p := by
  dsimp [crossDist]
  split_ifs with hif
  · rw [pdist_comm C p]
    have hseg : SegIntersect (0, 0) (L, 0) p C := by
      rcases hif with ⟨hdiff, hlo, hhi⟩ | ⟨hC0, hp0, hmax, hmin⟩
      · let t := p.2 / (p.2 - C.2)
        let s := (p.2 * C.1 - C.2 * p.1) / (L * (p.2 - C.2))
        have ht0 : 0 ≤ t := div_nonneg hp (le_of_lt hdiff)
        have ht1 : t ≤ 1 := (div_le_one hdiff).mpr (by linarith)
        have hs0 : 0 ≤ s := div_nonneg hlo (mul_nonneg (le_of_lt hL) (le_of_lt hdiff))
        have hs1 : s ≤ 1 := (div_le_one (mul_pos hL hdiff)).mpr hhi
        refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
        have hL_ne : L ≠ 0 := ne_of_gt hL
        have hd_ne : p.2 - C.2 ≠ 0 := ne_of_gt hdiff
        ext <;> dsimp [s, t] <;> field_simp [hL_ne, hd_ne] <;> ring
      · -- Both on y = 0, with 0 ≤ max C.1 p.1 and min C.1 p.1 ≤ L
        let m := max (0 : ℝ) (min C.1 p.1)
        have hm0 : 0 ≤ m := le_max_left _ _
        have hmL : m ≤ L := max_le (le_of_lt hL) hmin
        have hm_lo : min p.1 C.1 ≤ m := by rw [min_comm]; exact le_max_right _ _
        have hm_hi : m ≤ max p.1 C.1 := by rw [max_comm]; exact max_le hmax min_le_max
        have hs0 : 0 ≤ m / L := div_nonneg hm0 (le_of_lt hL)
        have hs1 : m / L ≤ 1 := (div_le_one hL).mpr hmL
        by_cases hpc : p.1 = C.1
        · refine ⟨m / L, 0, hs0, hs1, le_rfl, zero_le_one, ?_⟩
          have hm_eq : m = p.1 := by
            rw [hpc] at hm_lo hm_hi; rw [min_self] at hm_lo; rw [max_self] at hm_hi; linarith
          ext
          · dsimp; rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hL)]; linarith
          · dsimp; rw [hp0, hC0]; ring
        · let t := (m - p.1) / (C.1 - p.1)
          have ht0 : 0 ≤ t := by
            dsimp [t]
            rcases lt_or_gt_of_ne hpc with hlt | hgt
            · rw [min_eq_left (le_of_lt hlt)] at hm_lo
              exact div_nonneg (by linarith) (by linarith)
            · rw [max_eq_left (le_of_lt hgt)] at hm_hi
              exact div_nonneg_of_nonpos (by linarith) (by linarith)
          have ht1 : t ≤ 1 := by
            dsimp [t]
            rcases lt_or_gt_of_ne hpc with hlt | hgt
            · rw [max_eq_right (le_of_lt hlt)] at hm_hi
              exact (div_le_one (by linarith)).mpr (by linarith)
            · rw [min_eq_right (le_of_lt hgt)] at hm_lo
              rw [div_le_iff_of_neg (by linarith)]; linarith
          refine ⟨m / L, t, hs0, hs1, ht0, ht1, ?_⟩
          have hne : C.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hpc)
          ext
          · dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hL)]
            field_simp [hne]; ring
          · dsimp [t]; rw [hp0, hC0]; ring
    have hL_pdist : pdist (0, 0) (L, 0) = L := by
      dsimp [pdist, sqdist]; simp [Real.sqrt_sq (le_of_lt hL)]
    exact c4_crossing_lemma hC4 hseg hxy hyz (le_of_eq hzw) (le_of_eq hwx) (by rw [hL_pdist, hxz])
  · refine le_min ?_ ?_
    · have htri := dist_triangle y x w
      rw [dist_comm y x, dist_comm x w] at htri
      linarith [pdist_comm C (0, 0)]
    · have htri := dist_triangle y z w
      rw [pdist_comm C (L, 0), pdist_comm (L, 0) p]
      linarith

set_option maxHeartbeats 800000 in
/-- Main inductive theorem: every `n ≥ 3` points with positive pairwise distances in any
`C_4`-comparison pseudometric space admit a convex planar cycle model with exact cycle edges
and non-shortened pairwise distances. -/
theorem convex_cycle_model (n : ℕ) (hn : 3 ≤ n) :
    ∀ (X : Type) [PseudoMetricSpace X], MeetsComparison (cycleGraph 4) X →
    ∀ f : Fin n → X, (∀ i j : Fin n, i ≠ j → 0 < dist (f i) (f j)) →
    ∃ P : Fin n → ℝ × ℝ,
      IsConvexCycle P ∧
      (∀ i : Fin n, pdist (P i) (P ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) =
        dist (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i j : Fin n, dist (f i) (f j) ≤ pdist (P i) (P j)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    intro X _ hC4 f hfpos
    by_cases hm3 : m < 3
    · -- Base case m + 1 = 3
      have hm2 : m = 2 := by omega
      subst hm2
      let L := dist (f 0) (f 2)
      let a := dist (f 0) (f 1)
      let b := dist (f 2) (f 1)
      have hL : 0 ≤ L := dist_nonneg
      have ha : 0 ≤ a := dist_nonneg
      have hb : 0 ≤ b := dist_nonneg
      have h1 : L ≤ a + b := by
        dsimp [L, a, b]; rw [dist_comm (f 2) (f 1)]; exact dist_triangle (f 0) (f 1) (f 2)
      have h2 : a ≤ L + b := by
        dsimp [L, a, b]; exact dist_triangle (f 0) (f 2) (f 1)
      have h3 : b ≤ L + a := by
        dsimp [L, a, b]; rw [dist_comm (f 0) (f 2)]; exact dist_triangle (f 2) (f 0) (f 1)
      obtain ⟨x, y, hy, h01, h21⟩ := exists_triangle_upper ha hb hL h1 h2 h3
      let P : Fin 3 → ℝ × ℝ := ![(0, 0), (x, y), (L, 0)]
      have h02 : pdist (0, 0) (L, 0) = L := by
        dsimp [pdist, sqdist]; simp [Real.sqrt_sq hL]
      refine ⟨P, isConvexCycle_three hL rfl rfl hy, fun i => ?_, fun i j => ?_⟩
      · fin_cases i
        · exact h01
        · change pdist (x, y) (L, 0) = dist (f 1) (f 2)
          rw [pdist_comm, h21, dist_comm]
        · change pdist (L, 0) (0, 0) = dist (f 2) (f 0)
          rw [pdist_comm, h02, dist_comm]
      · fin_cases i <;> fin_cases j <;> simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, pdist_self, dist_self, le_rfl]
        · exact le_of_eq h01.symm
        · exact le_of_eq h02.symm
        · rw [pdist_comm, dist_comm]; exact le_of_eq h01.symm
        · rw [pdist_comm, dist_comm]; exact le_of_eq h21.symm
        · rw [pdist_comm, dist_comm]; exact le_of_eq h02.symm
        · exact le_of_eq h21.symm
    · -- Inductive step: 3 ≤ m, build for m + 1
      have hm : 3 ≤ m := by omega
      have : NeZero m := ⟨by omega⟩
      let f' : Fin m → X := fun i => f i.castSucc
      have hf'_pos : ∀ i j : Fin m, i ≠ j → 0 < dist (f' i) (f' j) := fun i j hij =>
        hfpos i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective m h))
      obtain ⟨P₀, hP₀_conv, hP₀_edges, hP₀_dom⟩ := ih hm X hC4 f' hf'_pos
      have hL_pos : 0 < dist (f 0) (f ⟨m - 1, by omega⟩) :=
        hfpos 0 ⟨m - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      have hP₀_L : pdist (P₀ 0) (P₀ ⟨m - 1, by omega⟩) = dist (f 0) (f ⟨m - 1, by omega⟩) := by
        have hlast := hP₀_edges ⟨m - 1, by omega⟩
        have hmod : (⟨((m - 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = 0 := by
          ext; dsimp; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
        rw [hmod, pdist_comm, dist_comm] at hlast
        exact hlast
      obtain ⟨P, hP_conv, hP0, hPm, hPy, hP_iso⟩ :=
        normalize_upper_convex hm hP₀_conv (by rw [hP₀_L]; exact hL_pos)
      let L := dist (f 0) (f ⟨m - 1, by omega⟩)
      rw [hP₀_L] at hPm
      have hP_edges : ∀ i : Fin m,
          pdist (P i) (P ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) =
          dist (f' i) (f' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := fun i => by
        rw [hP_iso]; exact hP₀_edges i
      have hP_dom : ∀ i j : Fin m, dist (f' i) (f' j) ≤ pdist (P i) (P j) := fun i j => by
        rw [hP_iso]; exact hP₀_dom i j
      have hP_inj : ∀ i j : Fin m, i ≠ j → P i ≠ P j := fun i j hij heq => by
        have h1 := hf'_pos i j hij
        have h2 := hP_dom i j
        rw [heq, pdist_self] at h2; linarith
      -- Place C in y ≤ 0
      let aC := dist (f 0) (f ⟨m, by omega⟩)
      let bC := dist (f ⟨m - 1, by omega⟩) (f ⟨m, by omega⟩)
      have haC_pos : 0 < aC := hfpos 0 ⟨m, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      have hbC_pos : 0 < bC := hfpos ⟨m - 1, by omega⟩ ⟨m, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      have htri1 : L ≤ aC + bC := by
        dsimp [L, aC, bC]; rw [dist_comm (f ⟨m - 1, by omega⟩) (f ⟨m, by omega⟩)]
        exact dist_triangle (f 0) (f ⟨m, by omega⟩) (f ⟨m - 1, by omega⟩)
      have htri2 : aC ≤ L + bC := dist_triangle (f 0) (f ⟨m - 1, by omega⟩) (f ⟨m, by omega⟩)
      have htri3 : bC ≤ L + aC := by
        dsimp [L, aC, bC]; rw [dist_comm (f 0) (f ⟨m - 1, by omega⟩)]
        exact dist_triangle (f ⟨m - 1, by omega⟩) (f 0) (f ⟨m, by omega⟩)
      obtain ⟨cx, cy, hcy_nn, hC0_dist, hCL_dist⟩ :=
        exists_triangle_upper (le_of_lt haC_pos) (le_of_lt hbC_pos) (le_of_lt hL_pos) htri1 htri2 htri3
      let C : ℝ × ℝ := (cx, -cy)
      have hCy : C.2 ≤ 0 := by dsimp [C]; linarith
      have hC0_eq : pdist (0, 0) C = aC := by
        rw [← hC0_dist]; dsimp [C, pdist, sqdist]; congr 1; ring
      have hCL_eq : pdist (L, 0) C = bC := by
        rw [← hCL_dist]; dsimp [C, pdist, sqdist]; congr 1; ring
      have hC0_ne : C ≠ (0, 0) := by
        intro h; rw [h, pdist_self] at hC0_eq; linarith
      have hCL_ne : C ≠ (L, 0) := by
        intro h; rw [h, pdist_self] at hCL_eq; linarith
      -- Gluing dominance for all i : Fin m
      have hglue_dom : ∀ i : Fin m, dist (f i.castSucc) (f ⟨m, by omega⟩) ≤ crossDist L C (P i) := by
        intro i
        exact c4_glue_dom hC4 hL_pos (hPy i) hCy rfl
          (by rw [← hP0]; exact hP_dom 0 i)
          (by rw [← hPm]; exact hP_dom i ⟨m - 1, by omega⟩)
          (by rw [hCL_eq])
          (by rw [pdist_comm, hC0_eq, dist_comm])
      -- Build the glued configuration g : Fin (m + 1) → GluedPlane L (le_of_lt hL_pos)
      let _ : PseudoMetricSpace (GluedPlane L (le_of_lt hL_pos)) :=
        gluedPlanePseudoMetric L (le_of_lt hL_pos)
      let g : Fin (m + 1) → GluedPlane L (le_of_lt hL_pos) := fun i =>
        if hi : i.val < m then ⟨true, P ⟨i.val, hi⟩, hPy ⟨i.val, hi⟩⟩
        else ⟨false, C, hCy⟩
      have hg_dom : ∀ i j : Fin (m + 1), dist (f i) (f j) ≤ dist (g i) (g j) := by
        intro i j
        by_cases hi : i.val < m <;> by_cases hj : j.val < m
        · simp only [g, hi, hj, ↓reduceDIte]
          change dist (f i) (f j) ≤ pdist (P ⟨i.val, hi⟩) (P ⟨j.val, hj⟩)
          exact hP_dom ⟨i.val, hi⟩ ⟨j.val, hj⟩
        · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]
          simp only [g, hi, lt_irrefl, ↓reduceDIte]
          change dist (f i) (f ⟨m, by omega⟩) ≤ crossDist L C (P ⟨i.val, hi⟩)
          exact hglue_dom ⟨i.val, hi⟩
        · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq]
          simp only [g, hj, lt_irrefl, ↓reduceDIte]
          rw [dist_comm]
          change dist (f j) (f ⟨m, by omega⟩) ≤ crossDist L C (P ⟨j.val, hj⟩)
          exact hglue_dom ⟨j.val, hj⟩
        · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, hj_eq]; simp
      have hg_pos : ∀ i j : Fin (m + 1), i ≠ j → 0 < dist (g i) (g j) := fun i j hij =>
        lt_of_lt_of_le (hfpos i j hij) (hg_dom i j)
      -- Case split on convexity at 0 and at m - 1
      by_cases hconv0 : cross2 (P ⟨1, by omega⟩) C ≤ 0 ∧
          ((P ⟨1, by omega⟩).2 = 0 ∧ C.2 = 0 → ¬ ((P ⟨1, by omega⟩).1 < 0 ∧ C.1 < 0))
      · by_cases hconvL : cross2 (C - (L, 0)) (P ⟨m - 2, by omega⟩ - (L, 0)) ≤ 0 ∧
            ((P ⟨m - 2, by omega⟩).2 = 0 ∧ C.2 = 0 → ¬ (L < (P ⟨m - 2, by omega⟩).1 ∧ L < C.1))
        · -- Case 3: Convex at BOTH ends -> direct gluing!
          obtain ⟨hsnoc_conv, hsnoc_cd⟩ :=
            isConvexCycle_glue_ends hm hL_pos hP_conv hP0 hPm hPy hP_inj hCy hC0_ne hCL_ne hconv0 hconvL
          refine ⟨Fin.snoc P C, hsnoc_conv, fun i => ?_, fun i j => ?_⟩
          · by_cases hi : i.val < m - 1
            · have hi_m : i.val < m := by omega
              have hnext : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
                  Fin.castSucc ⟨i.val + 1, by omega⟩ := by
                ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
              rw [hnext, Fin.snoc_castSucc]
              change pdist (Fin.snoc (α := fun _ : Fin (m + 1) => ℝ × ℝ) P C
                (Fin.castSucc ⟨i.val, hi_m⟩)) _ = _
              rw [Fin.snoc_castSucc]
              have he := hP_edges ⟨i.val, hi_m⟩
              have hmod : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, by omega⟩ := by
                ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at he; exact he
            · by_cases hi1 : i.val = m - 1
              · have hi' : i = Fin.castSucc ⟨m - 1, by omega⟩ := Fin.ext hi1
                have hnext : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
                    Fin.last m := by
                  ext; dsimp; rw [hi1, show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
                rw [hnext, hi', Fin.snoc_castSucc, Fin.snoc_last, hPm, hCL_eq]
                rfl
              · have hi' : i = Fin.last m := Fin.ext (by dsimp; omega)
                have hnext : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
                    Fin.castSucc 0 := by
                  ext; dsimp; have : i.val = m := by have := i.isLt; omega
                  rw [this, Nat.mod_self]
                rw [hnext, hi', Fin.snoc_last, Fin.snoc_castSucc, hP0, pdist_comm, hC0_eq, dist_comm]
                rfl
          · induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last => simp [pdist_self]
              | cast j' =>
                rw [Fin.snoc_last, Fin.snoc_castSucc, ← hsnoc_cd j', dist_comm]
                exact hglue_dom j'
            | cast i' =>
              induction j using Fin.lastCases with
              | last =>
                rw [Fin.snoc_castSucc, Fin.snoc_last, pdist_comm, ← hsnoc_cd i']
                exact hglue_dom i'
              | cast j' =>
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hP_dom i' j'
        · -- Case 2: Non-convex at (L, 0) -> drop vertex m - 1, apply IH, reinsert!
          have hncL : 0 < cross2 (C - (L, 0)) (P ⟨m - 2, by omega⟩ - (L, 0)) ∨
              ((P ⟨m - 2, by omega⟩).2 = 0 ∧ C.2 = 0 ∧ L < (P ⟨m - 2, by omega⟩).1 ∧ L < C.1) := by
            by_contra h
            push Not at h
            exact hconvL ⟨h.1, fun h0 h1 => not_le.mpr h1.2 (h.2 h0.1 h0.2 h1.1)⟩
          have hPm2_ne : P ⟨m - 2, by omega⟩ ≠ (L, 0) := by
            rw [← hPm]
            exact hP_inj ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          have hstL := glued_straighten_L_full (le_of_lt hL_pos) (hPy ⟨m - 2, by omega⟩) hCy
            hPm2_ne hCL_ne hncL
          rcases hstL with ⟨hcd_L, hsL0, hsL1, hstew_L⟩
          let bL := pdist (P ⟨m - 2, by omega⟩) (L, 0)
          let dL := pdist C (L, 0)
          let sL := bL / (bL + dL)
          have hbL_eq : bL = dist (f ⟨m - 2, by omega⟩) (f ⟨m - 1, by omega⟩) := by
            dsimp [bL]; rw [← hPm]
            have he := hP_edges ⟨m - 2, by omega⟩
            have hmod : (⟨((m - 2) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
              ext; dsimp; rw [show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at he; exact he
          have hdL_eq : dL = dist (f ⟨m - 1, by omega⟩) (f ⟨m, by omega⟩) := by
            dsimp [dL]; rw [pdist_comm, hCL_eq]
          have hsum_pos : 0 < bL + dL := by
            rw [hbL_eq, hdL_eq]
            linarith [hfpos ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                      hfpos ⟨m - 1, by omega⟩ ⟨m, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
          let g2 : Fin m → GluedPlane L (le_of_lt hL_pos) := fun i =>
            if hi : i.val < m - 1 then g ⟨i.val, by omega⟩ else g ⟨m, by omega⟩
          have hg2_pos : ∀ i j : Fin m, i ≠ j → 0 < dist (g2 i) (g2 j) := by
            intro i j hij
            by_cases hi : i.val < m - 1 <;> by_cases hj : j.val < m - 1
            · simp only [g2, hi, hj, ↓reduceDIte]
              exact hg_pos ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
                (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
            · simp only [g2, hi, hj, ↓reduceDIte]
              exact hg_pos ⟨i.val, by omega⟩ ⟨m, by omega⟩
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            · simp only [g2, hi, hj, ↓reduceDIte]
              exact hg_pos ⟨m, by omega⟩ ⟨j.val, by omega⟩
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            · exfalso; apply hij; ext; omega
          obtain ⟨Q, hQ_conv, hQ_edges, hQ_dom⟩ :=
            ih hm (GluedPlane L (le_of_lt hL_pos)) (gluedPlane_cycl4 (le_of_lt hL_pos)) g2 hg2_pos
          have hQ_gap : pdist (Q ⟨m - 2, by omega⟩) (Q ⟨m - 1, by omega⟩) = bL + dL := by
            have he := hQ_edges ⟨m - 2, by omega⟩
            have hmod : (⟨((m - 2) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
              ext; dsimp; rw [show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at he
            have hg2_m2 : g2 ⟨m - 2, by omega⟩ = ⟨true, P ⟨m - 2, by omega⟩, hPy ⟨m - 2, by omega⟩⟩ := by
              dsimp [g2, g]; simp [show m - 2 < m - 1 by omega, show m - 2 < m by omega]
            have hg2_m1 : g2 ⟨m - 1, by omega⟩ = ⟨false, C, hCy⟩ := by
              dsimp [g2, g]; simp [show ¬ m - 1 < m - 1 by omega]
            rw [he, hg2_m2, hg2_m1]
            change crossDist L C (P ⟨m - 2, by omega⟩) = bL + dL
            rw [hcd_L, pdist_comm (L, 0) C]
          let Rn1 : ℝ × ℝ := ((1 - sL) * (Q ⟨m - 2, by omega⟩).1 + sL * (Q ⟨m - 1, by omega⟩).1,
                              (1 - sL) * (Q ⟨m - 2, by omega⟩).2 + sL * (Q ⟨m - 1, by omega⟩).2)
          let R : Fin (m + 1) → ℝ × ℝ := fun i =>
            if hi : i.val < m - 1 then Q ⟨i.val, by omega⟩
            else if i.val = m - 1 then Rn1
            else Q ⟨m - 1, by omega⟩
          have hR_conv : IsConvexCycle R := isConvexCycle_insert_penult hm hQ_conv hsL0 hsL1
          have hcol := pdist_collinear_part (A := Q ⟨m - 2, by omega⟩) (B := Q ⟨m - 1, by omega⟩) hsL0 hsL1
          have hR_m2_m1 : pdist (Q ⟨m - 2, by omega⟩) Rn1 = bL := by
            rw [hcol.1, hQ_gap]; change bL / (bL + dL) * (bL + dL) = bL
            field_simp [ne_of_gt hsum_pos]
          have hR_m1_m : pdist Rn1 (Q ⟨m - 1, by omega⟩) = dL := by
            rw [hcol.2, hQ_gap]; change (1 - bL / (bL + dL)) * (bL + dL) = dL
            field_simp [ne_of_gt hsum_pos]; ring
          refine ⟨R, hR_conv, fun i => ?_, fun i j => ?_⟩
          · by_cases hi : i.val < m - 2
            · have hi_m1 : i.val < m - 1 := by omega
              have hnext : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
                  ⟨i.val + 1, by omega⟩ := by ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
              rw [hnext]
              simp only [R, hi_m1, show i.val + 1 < m - 1 by omega, ↓reduceDIte]
              have he := hQ_edges ⟨i.val, by omega⟩
              have hmod : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, by omega⟩ := by
                ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at he; rw [he]
              simp only [g2, hi_m1, show i.val + 1 < m - 1 by omega, ↓reduceDIte]
              simp only [g, show i.val < m by omega, show i.val + 1 < m by omega, ↓reduceDIte]
              change pdist (P ⟨i.val, by omega⟩) (P ⟨i.val + 1, by omega⟩) = _
              have hp := hP_edges ⟨i.val, by omega⟩
              rw [hmod] at hp; exact hp
            · by_cases hi2 : i.val = m - 2
              · have hnext : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
                    ⟨m - 1, by omega⟩ := by
                  ext; dsimp; rw [hi2, show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                rw [hnext]
                have hi_eq : i = ⟨m - 2, by omega⟩ := Fin.ext hi2
                rw [hi_eq]
                simp only [R, show m - 2 < m - 1 by omega, lt_irrefl, ↓reduceDIte, ↓reduceIte]
                rw [hR_m2_m1, hbL_eq]
              · by_cases hi1 : i.val = m - 1
                · have hnext : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
                      ⟨m, by omega⟩ := by
                    ext; dsimp; rw [hi1, show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
                  rw [hnext]
                  have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hi1
                  rw [hi_eq]
                  simp only [R, lt_irrefl, show ¬ m < m - 1 by omega, show ¬ m = m - 1 by omega, ↓reduceDIte, ↓reduceIte]
                  rw [hR_m1_m, hdL_eq]
                · have him : i.val = m := by have := i.isLt; omega
                  have hnext : (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = 0 := by
                    ext; dsimp; rw [him, Nat.mod_self]
                  rw [hnext]
                  have hi_eq : i = ⟨m, by omega⟩ := Fin.ext him
                  rw [hi_eq]
                  simp only [R, show ¬ m < m - 1 by omega, show ¬ m = m - 1 by omega,
                    show (0 : Fin (m + 1)).val < m - 1 by dsimp; omega, ↓reduceDIte, ↓reduceIte]
                  have he := hQ_edges ⟨m - 1, by omega⟩
                  have hmod : (⟨((m - 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = 0 := by
                    ext; dsimp; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
                  rw [hmod] at he
                  have h0m : (⟨(0 : Fin (m + 1)).val, by dsimp; omega⟩ : Fin m) = 0 := Fin.ext rfl
                  rw [h0m, he]
                  simp only [g2, lt_irrefl, show (0 : Fin m).val < m - 1 by dsimp; omega, ↓reduceDIte]
                  simp only [g, Fin.val_zero, lt_irrefl, show 0 < m by omega, ↓reduceDIte]
                  change crossDist L C (P 0) = dist (f ⟨m, by omega⟩) (f 0)
                  rw [hP0]
                  have hcd0 : crossDist L C (0, 0) = pdist C (0, 0) := by
                    dsimp [crossDist]
                    apply ite_eq_left
                    by_cases hC2 : C.2 = 0
                    · right; exact ⟨hC2, rfl, le_max_right _ _, le_trans (min_le_right _ _) (le_of_lt hL_pos)⟩
                    · left; refine ⟨by linarith [lt_of_le_of_ne hCy hC2], by simp, ?_⟩
                      simp; nlinarith
                  rw [hcd0, pdist_comm, hC0_eq, dist_comm]
          · -- Pairwise distance dominance for R
            have hR_m1_dom : ∀ k : Fin (m + 1), dist (f ⟨m - 1, by omega⟩) (f k) ≤ pdist Rn1 (R k) := by
              intro k
              by_cases hk : k.val < m - 1
              · simp only [R, hk, ↓reduceDIte]
                have hst := stewart_sq (Q ⟨m - 2, by omega⟩) (Q ⟨m - 1, by omega⟩) (Q ⟨k.val, by omega⟩) sL
                change pdist Rn1 (Q ⟨k.val, by omega⟩) ^ 2 = _ at hst
                have hq1 : pdist (P ⟨m - 2, by omega⟩) (P ⟨k.val, by omega⟩) ≤
                    pdist (Q ⟨m - 2, by omega⟩) (Q ⟨k.val, by omega⟩) := by
                  have h := hQ_dom ⟨m - 2, by omega⟩ ⟨k.val, by omega⟩
                  simp only [g2, show m - 2 < m - 1 by omega, hk, ↓reduceDIte,
                    g, show m - 2 < m by omega, show k.val < m by omega] at h
                  exact h
                have hq2 : crossDist L C (P ⟨k.val, by omega⟩) ≤
                    pdist (Q ⟨m - 1, by omega⟩) (Q ⟨k.val, by omega⟩) := by
                  have h := hQ_dom ⟨m - 1, by omega⟩ ⟨k.val, by omega⟩
                  simp only [g2, lt_irrefl, hk, ↓reduceDIte, g, show k.val < m by omega] at h
                  exact h
                have hsq1 : pdist (P ⟨m - 2, by omega⟩) (P ⟨k.val, by omega⟩) ^ 2 ≤
                    pdist (Q ⟨m - 2, by omega⟩) (Q ⟨k.val, by omega⟩) ^ 2 :=
                  sq_le_sq' (by linarith [pdist_nonneg' (P ⟨m - 2, by omega⟩) (P ⟨k.val, by omega⟩),
                    pdist_nonneg' (Q ⟨m - 2, by omega⟩) (Q ⟨k.val, by omega⟩)]) hq1
                have hsq2 : crossDist L C (P ⟨k.val, by omega⟩) ^ 2 ≤
                    pdist (Q ⟨m - 1, by omega⟩) (Q ⟨k.val, by omega⟩) ^ 2 :=
                  sq_le_sq' (by linarith [pdist_nonneg' C (P ⟨k.val, by omega⟩),
                    pdist_le_crossDist L C (P ⟨k.val, by omega⟩),
                    pdist_nonneg' (Q ⟨m - 1, by omega⟩) (Q ⟨k.val, by omega⟩)]) hq2
                have hlow := hstew_L (P ⟨k.val, by omega⟩) (hPy ⟨k.val, by omega⟩)
                have hsq_le : pdist (L, 0) (P ⟨k.val, by omega⟩) ^ 2 ≤ pdist Rn1 (Q ⟨k.val, by omega⟩) ^ 2 := by
                  rw [hst, hQ_gap]; nlinarith
                have hlin : pdist (L, 0) (P ⟨k.val, by omega⟩) ≤ pdist Rn1 (Q ⟨k.val, by omega⟩) := by
                  nlinarith [pdist_nonneg' (L, 0) (P ⟨k.val, by omega⟩),
                    pdist_nonneg' Rn1 (Q ⟨k.val, by omega⟩)]
                rw [← hPm] at hlin
                exact le_trans (hP_dom ⟨m - 1, by omega⟩ ⟨k.val, by omega⟩) hlin
              · by_cases hk1 : k.val = m - 1
                · have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext hk1; rw [hk_eq]
                  simp only [R, lt_irrefl, ↓reduceDIte, ↓reduceIte, dist_self, pdist_self, le_rfl]
                · have hkm : k.val = m := by have := k.isLt; omega
                  have hk_eq : k = ⟨m, by omega⟩ := Fin.ext hkm; rw [hk_eq]
                  simp only [R, show ¬ m < m - 1 by omega, show ¬ m = m - 1 by omega, ↓reduceDIte, ↓reduceIte]
                  rw [hR_m1_m, hdL_eq]
            by_cases hi1 : i.val = m - 1
            · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hi1; rw [hi_eq]
              simp only [R, lt_irrefl, ↓reduceDIte, ↓reduceIte]
              exact hR_m1_dom j
            · by_cases hj1 : j.val = m - 1
              · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext hj1; rw [hj_eq]
                simp only [R, lt_irrefl, ↓reduceDIte, ↓reduceIte]
                rw [dist_comm, pdist_comm]; exact hR_m1_dom i
              · by_cases hi : i.val < m - 1 <;> by_cases hj : j.val < m - 1
                · simp only [R, hi, hj, ↓reduceDIte]
                  have h := hQ_dom ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
                  simp only [g2, hi, hj, ↓reduceDIte] at h
                  exact le_trans (hg_dom i j) h
                · have hjm : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hjm]
                  simp only [R, hi, show ¬ m < m - 1 by omega, show ¬ m = m - 1 by omega, ↓reduceDIte, ↓reduceIte]
                  have h := hQ_dom ⟨i.val, by omega⟩ ⟨m - 1, by omega⟩
                  simp only [g2, hi, lt_irrefl, ↓reduceDIte] at h
                  exact le_trans (hg_dom i ⟨m, by omega⟩) h
                · have him : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [him]
                  simp only [R, hj, show ¬ m < m - 1 by omega, show ¬ m = m - 1 by omega, ↓reduceDIte, ↓reduceIte]
                  have h := hQ_dom ⟨m - 1, by omega⟩ ⟨j.val, by omega⟩
                  simp only [g2, hj, lt_irrefl, ↓reduceDIte] at h
                  exact le_trans (hg_dom ⟨m, by omega⟩ j) h
                · have him : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hjm : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [him, hjm]; simp [pdist_self]
      · -- Case 1: Non-convex at (0, 0) -> drop vertex 0, apply IH, reinsert!
        have hnc0 : 0 < cross2 (P ⟨1, by omega⟩) C ∨
            ((P ⟨1, by omega⟩).2 = 0 ∧ C.2 = 0 ∧ (P ⟨1, by omega⟩).1 < 0 ∧ C.1 < 0) := by
          by_contra h
          push Not at h
          exact hconv0 ⟨h.1, fun h0 h1 => not_le.mpr h1.2 (h.2 h0.1 h0.2 h1.1)⟩
        have hP1_ne : P ⟨1, by omega⟩ ≠ (0, 0) := by
          rw [← hP0]
          exact hP_inj ⟨1, by omega⟩ 0
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        have hst0 := glued_straighten_zero_full (le_of_lt hL_pos) (hPy ⟨1, by omega⟩) hCy
          hP1_ne hC0_ne hnc0
        rcases hst0 with ⟨hcd_0, hs0_0, hs0_1, hstew_0⟩
        let b0 := pdist (P ⟨1, by omega⟩) (0, 0)
        let d0 := pdist C (0, 0)
        let s0 := b0 / (b0 + d0)
        have hb0_eq : b0 = dist (f 0) (f ⟨1, by omega⟩) := by
          dsimp [b0]; rw [pdist_comm, ← hP0]
          have he := hP_edges 0
          have hmod : (⟨((0 : Fin m).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨1, by omega⟩ := by
            ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at he; exact he
        have hd0_eq : d0 = dist (f 0) (f ⟨m, by omega⟩) := by
          dsimp [d0]; rw [pdist_comm, hC0_eq]
        have hsum_pos : 0 < b0 + d0 := by
          rw [hb0_eq, hd0_eq]
          linarith [hfpos 0 ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                    hfpos 0 ⟨m, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
        let g1 : Fin m → GluedPlane L (le_of_lt hL_pos) := fun i => g i.succ
        have hg1_pos : ∀ i j : Fin m, i ≠ j → 0 < dist (g1 i) (g1 j) := fun i j hij =>
          hg_pos i.succ j.succ (fun h => hij (Fin.succ_injective m h))
        obtain ⟨Q, hQ_conv, hQ_edges, hQ_dom⟩ :=
          ih hm (GluedPlane L (le_of_lt hL_pos)) (gluedPlane_cycl4 (le_of_lt hL_pos)) g1 hg1_pos
        have hQ_gap : pdist (Q 0) (Q ⟨m - 1, by omega⟩) = b0 + d0 := by
          have he := hQ_edges ⟨m - 1, by omega⟩
          have hmod : (⟨((m - 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = 0 := by
            ext; dsimp; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [hmod] at he
          rw [pdist_comm, he]
          have hg1_last : g1 ⟨m - 1, by omega⟩ = ⟨false, C, hCy⟩ := by
            dsimp [g1, g]; simp [show ¬ m - 1 + 1 < m by omega]
          have hg1_0 : g1 0 = ⟨true, P ⟨1, by omega⟩, hPy ⟨1, by omega⟩⟩ := by
            dsimp [g1, g]; simp [show 1 < m by omega]
          rw [hg1_last, hg1_0]
          change crossDist L C (P ⟨1, by omega⟩) = b0 + d0
          rw [hcd_0, pdist_comm (0, 0) C]
        let R0 : ℝ × ℝ := ((1 - s0) * (Q 0).1 + s0 * (Q ⟨m - 1, by omega⟩).1,
                           (1 - s0) * (Q 0).2 + s0 * (Q ⟨m - 1, by omega⟩).2)
        let R : Fin (m + 1) → ℝ × ℝ := Fin.cons R0 Q
        have hR_conv : IsConvexCycle R := isConvexCycle_insert_zero hm hQ_conv hs0_0 hs0_1
        have hcol := pdist_collinear_part (A := Q 0) (B := Q ⟨m - 1, by omega⟩) hs0_0 hs0_1
        have hR_0_1 : pdist R0 (Q 0) = b0 := by
          rw [pdist_comm, hcol.1, hQ_gap]; change b0 / (b0 + d0) * (b0 + d0) = b0
          field_simp [ne_of_gt hsum_pos]
        have hR_m_0 : pdist (Q ⟨m - 1, by omega⟩) R0 = d0 := by
          rw [pdist_comm, hcol.2, hQ_gap]; change (1 - b0 / (b0 + d0)) * (b0 + d0) = d0
          field_simp [ne_of_gt hsum_pos]; ring
        refine ⟨R, hR_conv, fun i => ?_, fun i j => ?_⟩
        · induction i using Fin.cases with
          | zero =>
            have hnext : (⟨(0 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = (0 : Fin m).succ := by
              ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
            change pdist (R 0) (R ⟨(0 + 1) % (m + 1), _⟩) = dist (f 0) (f ⟨(0 + 1) % (m + 1), _⟩)
            rw [hnext]; change pdist R0 (Q 0) = dist (f 0) (f ⟨1, by omega⟩)
            rw [hR_0_1, hb0_eq]
          | succ i' =>
            by_cases hi : i'.val < m - 1
            · have hnext : (⟨(i'.succ.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
                  (⟨i'.val + 1, by omega⟩ : Fin m).succ := by
                ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
              rw [hnext]; change pdist (Q i') (Q ⟨i'.val + 1, by omega⟩) = _
              have he := hQ_edges i'
              have hmod : (⟨(i'.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i'.val + 1, by omega⟩ := by
                ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at he; rw [he]
              dsimp [g1, g]
              by_cases hi2 : i'.val + 1 < m - 1
              · simp only [show i'.val + 1 < m by omega, show i'.val + 1 + 1 < m by omega, ↓reduceDIte]
                change pdist (P ⟨i'.val + 1, by omega⟩) (P ⟨i'.val + 1 + 1, by omega⟩) = _
                have hp := hP_edges ⟨i'.val + 1, by omega⟩
                have hmod2 : (⟨((i'.val + 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                    ⟨i'.val + 1 + 1, by omega⟩ := by
                  ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
                rw [hmod2] at hp; exact hp
              · have hi_eq : i'.val = m - 2 := by omega
                simp only [show i'.val + 1 < m by omega, show ¬ i'.val + 1 + 1 < m by omega, ↓reduceDIte]
                change crossDist L C (P ⟨i'.val + 1, by omega⟩) = _
                have hp_eq : (⟨i'.val + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hp_eq, hPm]
                have hcdL : crossDist L C (L, 0) = pdist C (L, 0) := by
                  dsimp [crossDist]
                  apply ite_eq_left
                  by_cases hC2 : C.2 = 0
                  · right; exact ⟨hC2, rfl, le_trans (le_of_lt hL_pos) (le_max_right _ _), min_le_right _ _⟩
                  · left; refine ⟨by linarith [lt_of_le_of_ne hCy hC2], ?_, ?_⟩
                    · simp; nlinarith
                    · simp [mul_comm]
                rw [hcdL, pdist_comm, hCL_eq]
                dsimp [bC]
                congr 2 <;> apply Fin.ext <;> dsimp <;> omega
            · have hi_eq : i' = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq]
              have hnext : (⟨((⟨m - 1, by omega⟩ : Fin m).succ.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = 0 := by
                ext; dsimp; rw [show m - 1 + 1 + 1 = m + 1 by omega, Nat.mod_self]
              rw [hnext]
              change pdist (Q ⟨m - 1, by omega⟩) R0 = _
              have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, by omega⟩ := by ext; dsimp; omega
              rw [hlast, hR_m_0, hd0_eq, dist_comm]
        · -- Pairwise distance dominance for R = Fin.cons R0 Q
          have hR_0_dom : ∀ k : Fin m, dist (f 0) (f k.succ) ≤ pdist R0 (Q k) := by
            intro k
            by_cases hk : k.val < m - 1
            · have hst := stewart_sq (Q 0) (Q ⟨m - 1, by omega⟩) (Q k) s0
              change pdist R0 (Q k) ^ 2 = _ at hst
              have hq1 : pdist (P ⟨1, by omega⟩) (P ⟨k.val + 1, by omega⟩) ≤ pdist (Q 0) (Q k) := by
                have h := hQ_dom 0 k
                simp only [g1, g, Fin.val_succ, Fin.val_zero, zero_add, show 1 < m by omega,
                  show k.val + 1 < m by omega, ↓reduceDIte] at h
                exact h
              have hq2 : crossDist L C (P ⟨k.val + 1, by omega⟩) ≤ pdist (Q ⟨m - 1, by omega⟩) (Q k) := by
                have h := hQ_dom ⟨m - 1, by omega⟩ k
                simp only [g1, g, Fin.val_succ, show ¬ m - 1 + 1 < m by omega,
                  show k.val + 1 < m by omega, ↓reduceDIte] at h
                exact h
              have hsq1 : pdist (P ⟨1, by omega⟩) (P ⟨k.val + 1, by omega⟩) ^ 2 ≤ pdist (Q 0) (Q k) ^ 2 :=
                sq_le_sq' (by linarith [pdist_nonneg' (P ⟨1, by omega⟩) (P ⟨k.val + 1, by omega⟩),
                  pdist_nonneg' (Q 0) (Q k)]) hq1
              have hsq2 : crossDist L C (P ⟨k.val + 1, by omega⟩) ^ 2 ≤ pdist (Q ⟨m - 1, by omega⟩) (Q k) ^ 2 :=
                sq_le_sq' (by linarith [pdist_nonneg' C (P ⟨k.val + 1, by omega⟩),
                  pdist_le_crossDist L C (P ⟨k.val + 1, by omega⟩),
                  pdist_nonneg' (Q ⟨m - 1, by omega⟩) (Q k)]) hq2
              have hlow := hstew_0 (P ⟨k.val + 1, by omega⟩) (hPy ⟨k.val + 1, by omega⟩)
              have hsq_le : pdist (0, 0) (P ⟨k.val + 1, by omega⟩) ^ 2 ≤ pdist R0 (Q k) ^ 2 := by
                rw [hst, hQ_gap]; nlinarith
              have hlin : pdist (0, 0) (P ⟨k.val + 1, by omega⟩) ≤ pdist R0 (Q k) := by
                nlinarith [pdist_nonneg' (0, 0) (P ⟨k.val + 1, by omega⟩), pdist_nonneg' R0 (Q k)]
              rw [← hP0] at hlin
              exact le_trans (hP_dom 0 ⟨k.val + 1, by omega⟩) hlin
            · have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hk_eq, pdist_comm, hR_m_0, hd0_eq]
              have : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, by omega⟩ := by ext; dsimp; omega
              rw [this]
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => simp [pdist_self]
            | succ j' => exact hR_0_dom j'
          | succ i' =>
            induction j using Fin.cases with
            | zero => rw [dist_comm, pdist_comm]; exact hR_0_dom i'
            | succ j' => exact le_trans (hg_dom i'.succ j'.succ) (hQ_dom i' j')

end CycleFlatten

/-- Main theorem: every strict zero-hyperbolic `n`-point configuration (`5 ≤ n`)
admits a 2D Euclidean model for `cycleGraph n`. -/
theorem strict_long_cycle_model (n : ℕ) (hn : 5 ≤ n) : CycleReduction.StrictModel n := by
  intro Y _ hY f hfinj _
  have hC4 : MeetsComparison (cycleGraph 4) Y :=
    meetsComparison1D_to_meetsComparison (meetsComparison1D_of_cycle4 hY)
  have hpos : ∀ i j : Fin n, i ≠ j → 0 < dist (f i) (f j) := fun i j hij =>
    dist_pos.mpr (fun h => hij (hfinj h))
  obtain ⟨P, _, hedges, hdom⟩ := CycleFlatten.convex_cycle_model n (by omega) Y hC4 f hpos
  let toE : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]
  have htoE : ∀ u v : ℝ × ℝ, dist (toE u) (toE v) = pdist u v := fun u v => by
    rw [EuclideanSpace.dist_eq]; dsimp [pdist, sqdist, toE]; congr 1
    simp [Fin.sum_univ_two, Real.dist_eq]
  letI : NeZero n := ⟨by omega⟩
  have next_of_sub (i j : Fin n) (h : (i - j).val = 1) :
      i = ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    calc
      i.val = (i - j + j).val := by rw [sub_add_cancel]
      _ = (j.val + 1) % n := by rw [Fin.val_add, h, Nat.add_comm]
  refine ⟨fun i => toE (P i), fun i j hadj => ?_, fun i j => ?_⟩
  · rw [htoE]
    rcases hadj.2 with h1 | h2
    · rw [next_of_sub i j h1, pdist_comm, dist_comm, hedges j]
    · rw [next_of_sub j i h2, hedges i]
  · rw [htoE]; exact hdom i j
