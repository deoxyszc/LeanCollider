import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import HelperBase
import HelperGeom

open Classical

section ClassB_Cycle

noncomputable def sqdist (u v : ℝ × ℝ) : ℝ :=
  (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

noncomputable def pdist (u v : ℝ × ℝ) : ℝ :=
  Real.sqrt (sqdist u v)

private lemma sqdist_nonneg (u v : ℝ × ℝ) : 0 ≤ sqdist u v := by
  dsimp [sqdist]; positivity

private lemma pdist_nonneg (u v : ℝ × ℝ) : 0 ≤ pdist u v :=
  Real.sqrt_nonneg _

lemma pdist_self (u : ℝ × ℝ) : pdist u u = 0 := by
  simp [pdist, sqdist]

lemma pdist_comm (u v : ℝ × ℝ) : pdist u v = pdist v u := by
  dsimp [pdist, sqdist]
  rw [show (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 by ring]

private lemma sq_pdist (u v : ℝ × ℝ) : pdist u v ^ 2 = sqdist u v :=
  Real.sq_sqrt (sqdist_nonneg u v)

private noncomputable def toE (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then p.1 else p.2)

private lemma toE_dist (a b : ℝ × ℝ) : dist (toE a) (toE b) = pdist a b := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [toE, pdist, sqdist, Real.norm_eq_abs]

lemma pdist_triangle (u v w : ℝ × ℝ) : pdist u w ≤ pdist u v + pdist v w := by
  rw [← toE_dist u w, ← toE_dist u v, ← toE_dist v w]
  exact dist_triangle (toE u) (toE v) (toE w)

private def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private def IsConvexNGon {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin n, 0 < (j - i).val → (j - i).val < (k - i).val →
    0 ≤ cross (P j - P i) (P k - P i)

/-- Triangle point in `ℝ × ℝ` at distance `a` from `(0, 0)` and `b` from `(L, 0)`,
with `y`-sign `s ∈ {1, -1}` (when `L > 0`). -/
private noncomputable def triPoint (L a b s : ℝ) : ℝ × ℝ :=
  if L = 0 then (0, s * a)
  else
    let x := (L ^ 2 + a ^ 2 - b ^ 2) / (2 * L)
    (x, s * Real.sqrt (max 0 (a ^ 2 - x ^ 2)))

private lemma triPoint_dists {L a b s : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s = 1 ∨ s = -1) (h1 : L ≤ a + b) (h2 : a ≤ L + b) (h3 : b ≤ L + a) :
    pdist (0, 0) (triPoint L a b s) = a ∧ pdist (L, 0) (triPoint L a b s) = b := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  by_cases hL0 : L = 0
  · subst hL0
    have hab : a = b := by linarith
    subst hab
    dsimp [triPoint, pdist, sqdist]
    rw [if_pos rfl]
    rw [show (0 - (0 : ℝ)) ^ 2 + (0 - s * a) ^ 2 = s ^ 2 * a ^ 2 by ring, hs2, one_mul,
      Real.sqrt_sq ha]
    exact ⟨rfl, rfl⟩
  · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    let x := (L ^ 2 + a ^ 2 - b ^ 2) / (2 * L)
    have hrad : 0 ≤ a ^ 2 - x ^ 2 := by
      dsimp [x]
      have hfac : a ^ 2 - ((L ^ 2 + a ^ 2 - b ^ 2) / (2 * L)) ^ 2 =
          ((a + b + L) * (a + b - L) * (L + a - b) * (L + b - a)) / (4 * L ^ 2) := by
        field_simp; ring
      rw [hfac]
      have p1 : 0 ≤ a + b + L := by linarith
      have p2 : 0 ≤ a + b - L := by linarith
      have p3 : 0 ≤ L + a - b := by linarith
      have p4 : 0 ≤ L + b - a := by linarith
      positivity
    dsimp [triPoint, pdist, sqdist]
    rw [if_neg hL0, max_eq_right hrad]
    constructor
    · rw [show (0 - x) ^ 2 + (0 - s * Real.sqrt (a ^ 2 - x ^ 2)) ^ 2 =
          x ^ 2 + s ^ 2 * (Real.sqrt (a ^ 2 - x ^ 2)) ^ 2 by ring,
        hs2, one_mul, Real.sq_sqrt hrad, show x ^ 2 + (a ^ 2 - x ^ 2) = a ^ 2 by ring,
        Real.sqrt_sq ha]
    · have hid : (L - x) ^ 2 + (0 - s * Real.sqrt (a ^ 2 - x ^ 2)) ^ 2 = b ^ 2 := by
        rw [show (L - x) ^ 2 + (0 - s * Real.sqrt (a ^ 2 - x ^ 2)) ^ 2 =
            (L - x) ^ 2 + s ^ 2 * (Real.sqrt (a ^ 2 - x ^ 2)) ^ 2 by ring,
          hs2, one_mul, Real.sq_sqrt hrad]
        dsimp [x]; field_simp; ring
      rw [hid, Real.sqrt_sq hb]

/-- Euclidean variance identity in `EuclideanSpace ℝ (Fin d)`. -/
private lemma euclid_variance {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dist u ((1 - t) • v + t • w) ^ 2 =
      (1 - t) * dist u v ^ 2 + t * dist u w ^ 2 - t * (1 - t) * dist v w ^ 2 := by
  simp only [dist_eq_norm, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  simp only [show ∀ a b c : ℝ, (a - ((1 - t) * b + t * c)) ^ 2 =
      (1 - t) * (a - b) ^ 2 + t * (a - c) ^ 2 - t * (1 - t) * (b - c) ^ 2 from
    fun a b c => by ring]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma euclid_collinear_eq {d : ℕ} (a b u : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : dist a u ≤ s * dist a b) (hb : dist u b ≤ (1 - s) * dist a b) :
    u = (1 - s) • a + s • b := by
  let m := (1 - s) • a + s • b
  have h1s : 0 ≤ 1 - s := by linarith
  have hs1s : 0 ≤ s * (1 - s) := mul_nonneg hs0 h1s
  have hsq : dist u m ^ 2 ≤ 0 := by
    rw [euclid_variance u a b s]
    have h1 : dist u a ^ 2 ≤ (s * dist a b) ^ 2 := by
      rw [dist_comm]; exact sq_le_sq' (by linarith [dist_nonneg (x := a) (y := u), dist_nonneg (x := a) (y := b)]) ha
    have h2 : dist u b ^ 2 ≤ ((1 - s) * dist a b) ^ 2 :=
      sq_le_sq' (by linarith [dist_nonneg (x := u) (y := b), dist_nonneg (x := a) (y := b)]) hb
    nlinarith [sq_nonneg (dist a b)]
  exact dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := u) (y := m)]) dist_nonneg)

private lemma crossing_sq_mono {a0 a1 a2 b0 b1 b2 s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : b2 ≤ a2) :
    (1 - s) * a0 + s * a1 - s * (1 - s) * a2 ≤ (1 - s) * b0 + s * b1 - s * (1 - s) * b2 := by
  have hs1s : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
  nlinarith

/-- `Lemma 1.13` / `Corollary 5.1` of Toyoda (`κ = 0`): if `X` satisfies `C_4`-comparison
and `[x', z'] ∩ [y', w'] ≠ ∅` in `ℝ × ℝ`, with `d(x,y) ≤ |x'-y'|`, `d(y,z) ≤ |y'-z'|`,
`d(z,w) ≤ |z'-w'|`, `d(w,x) ≤ |w'-x'|`, and `|x'-z'| ≤ d(x,z)`, then `d(y,w) ≤ |y'-w'|`. -/
private lemma cycl4_crossing_lemma {X : Type*} [PseudoMetricSpace X]
    (hC4 : MeetsComparison (cycleGraph 4) X)
    {x y z w : X} {x' y' z' w' : ℝ × ℝ} {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcross : ((1 - s) * x'.1 + s * z'.1, (1 - s) * x'.2 + s * z'.2) =
      ((1 - t) * y'.1 + t * w'.1, (1 - t) * y'.2 + t * w'.2))
    (hxy : dist x y ≤ pdist x' y') (hyz : dist y z ≤ pdist y' z')
    (hzw : dist z w ≤ pdist z' w') (hwx : dist w x ≤ pdist w' x')
    (hxz : pdist x' z' ≤ dist x z) :
    dist y w ≤ pdist y' w' := by
  by_contra hlt
  push_neg at hlt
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
    have hne : (0 : Fin 4) ≠ 2 := by decide
    have hna : ¬ (cycleGraph 4).Adj 0 2 := by
      intro h; cases h with | intro _ h2 => rcases h2 with h2 | h2 <;> revert h2 <;> decide
    have h := hnon 0 2 hne hna
    have hf0 : f 0 = x := rfl
    have hf2 : f 2 = z := rfl
    rw [hf0, hf2] at h; linarith
  have h13 : pdist y' w' < dist (g 1) (g 3) := by
    have h := hnon 1 3 (by decide) (by intro h; have := h.2; revert this; decide)
    have hf1 : f 1 = y := rfl
    have hf3 : f 3 = w := rfl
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
      rw [hd]; exact sq_le_sq' (by linarith [dist_nonneg (x := g 0) (y := g 1), pdist_nonneg x' y']) h01
    have h2 : dist (g 0) (g 3) ^ 2 ≤ dist (toE x') (toE w') ^ 2 := by
      rw [dist_comm (g 0) (g 3), hd, pdist_comm x' w']
      exact sq_le_sq' (by linarith [dist_nonneg (x := g 3) (y := g 0), pdist_nonneg w' x']) h30
    have h3 : dist (toE y') (toE w') ^ 2 ≤ dist (g 1) (g 3) ^ 2 := by
      rw [hd]; exact sq_le_sq' (by linarith [pdist_nonneg y' w', dist_nonneg (x := g 1) (y := g 3)]) (le_of_lt h13)
    nlinarith [mul_nonneg ht0 h1t]
  have hsq_z : dist (g 2) q'' ^ 2 ≤ dist (toE z') (toE p') ^ 2 := by
    rw [euclid_variance (g 2) (g 1) (g 3) t, hp'_2, euclid_variance (toE z') (toE y') (toE w') t]
    have h1 : dist (g 2) (g 1) ^ 2 ≤ dist (toE z') (toE y') ^ 2 := by
      rw [dist_comm (g 2) (g 1), hd, pdist_comm z' y']
      exact sq_le_sq' (by linarith [dist_nonneg (x := g 1) (y := g 2), pdist_nonneg y' z']) h12
    have h2 : dist (g 2) (g 3) ^ 2 ≤ dist (toE z') (toE w') ^ 2 := by
      rw [hd]; exact sq_le_sq' (by linarith [dist_nonneg (x := g 2) (y := g 3), pdist_nonneg z' w']) h23
    have h3 : dist (toE y') (toE w') ^ 2 ≤ dist (g 1) (g 3) ^ 2 := by
      rw [hd]; exact sq_le_sq' (by linarith [pdist_nonneg y' w', dist_nonneg (x := g 1) (y := g 3)]) (le_of_lt h13)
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
          (sq_le_sq' (by linarith [dist_nonneg (x := g 3) (y := g 0), pdist_nonneg w' x']) h30)
          (by rw [dist_comm (g 3) (g 2), pdist_comm w' z']; exact sq_le_sq' (by linarith [dist_nonneg (x := g 2) (y := g 3), pdist_nonneg z' w']) h23)
          (sq_le_sq' (by linarith [pdist_nonneg x' z', dist_nonneg (x := g 0) (y := g 2)]) h02)
      rw [dist_comm (g 3) (g 1), pdist_comm w' y'] at hsq_31
      have hsq_lt : pdist y' w' ^ 2 < dist (g 1) (g 3) ^ 2 :=
        sq_lt_sq' (by linarith [pdist_nonneg y' w', dist_nonneg (x := g 1) (y := g 3)]) h13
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
          (by rw [dist_comm (g 1) (g 0), pdist_comm y' x']; exact sq_le_sq' (by linarith [dist_nonneg (x := g 0) (y := g 1), pdist_nonneg x' y']) h01)
          (sq_le_sq' (by linarith [dist_nonneg (x := g 1) (y := g 2), pdist_nonneg y' z']) h12)
          (sq_le_sq' (by linarith [pdist_nonneg x' z', dist_nonneg (x := g 0) (y := g 2)]) h02)
      have hsq_lt : pdist y' w' ^ 2 < dist (g 1) (g 3) ^ 2 :=
        sq_lt_sq' (by linarith [pdist_nonneg y' w', dist_nonneg (x := g 1) (y := g 3)]) h13
      linarith
  · have ht_pos : 0 < t * (1 - t) := by
      have : 0 < t := lt_of_le_of_ne ht0 (fun h => ht_eq (Or.inl h.symm))
      have : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 (fun h => ht_eq (Or.inr h))]
      positivity
    have hlt_x : dist (g 0) q'' < dist (toE x') (toE p') := by
      have h1 : dist (g 0) (g 1) ^ 2 ≤ dist (toE x') (toE y') ^ 2 := by
        rw [hd]; exact sq_le_sq' (by linarith [dist_nonneg (x := g 0) (y := g 1), pdist_nonneg x' y']) h01
      have h2 : dist (g 0) (g 3) ^ 2 ≤ dist (toE x') (toE w') ^ 2 := by
        rw [dist_comm (g 0) (g 3), hd, pdist_comm x' w']
        exact sq_le_sq' (by linarith [dist_nonneg (x := g 3) (y := g 0), pdist_nonneg w' x']) h30
      have h3 : dist (toE y') (toE w') ^ 2 < dist (g 1) (g 3) ^ 2 := by
        rw [hd]; exact sq_lt_sq' (by linarith [pdist_nonneg y' w', dist_nonneg (x := g 1) (y := g 3)]) h13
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

noncomputable def crossDist (L : ℝ) (u v : ℝ × ℝ) : ℝ :=
  if (0 < v.2 - u.2 ∧ 0 ≤ v.2 * u.1 - u.2 * v.1 ∧ v.2 * u.1 - u.2 * v.1 ≤ L * (v.2 - u.2)) ∨
     (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max u.1 v.1 ∧ min u.1 v.1 ≤ L)
  then pdist u v
  else min (pdist u (0, 0) + pdist (0, 0) v) (pdist u (L, 0) + pdist (L, 0) v)

private lemma pdist_zero_le_sum {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2)
    (hneg : v.2 * u.1 - u.2 * v.1 ≤ 0) (hnot0 : ¬ (u.2 = 0 ∧ v.2 = 0))
    {t : ℝ} (ht : 0 ≤ t) :
    pdist u (0, 0) + pdist (0, 0) v ≤ pdist u (t, 0) + pdist (t, 0) v := by
  by_cases hu0 : pdist u (0, 0) = 0
  · have hu_eq : u = (0, 0) := by
      have hsq : sqdist u (0, 0) = 0 := by rw [← sq_pdist, hu0, zero_pow (by norm_num)]
      dsimp [sqdist] at hsq
      exact Prod.ext (by nlinarith [sq_nonneg u.1, sq_nonneg u.2]) (by nlinarith [sq_nonneg u.1, sq_nonneg u.2])
    rw [hu_eq, pdist_self, zero_add]
    exact pdist_triangle (0, 0) (t, 0) v
  by_cases hv0 : pdist (0, 0) v = 0
  · have hv_eq : v = (0, 0) := by
      have hsq : sqdist (0, 0) v = 0 := by rw [← sq_pdist, hv0, zero_pow (by norm_num)]
      dsimp [sqdist] at hsq
      exact Prod.ext (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]) (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
    rw [hv_eq, pdist_self, add_zero]
    exact pdist_triangle u (t, 0) (0, 0)
  have hdu : 0 < pdist u (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hu0)
  have hdv : 0 < pdist (0, 0) v := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hv0)
  have h1 : ∀ (a : ℝ × ℝ), pdist a (0, 0) ^ 2 - t * a.1 ≤ pdist a (0, 0) * pdist a (t, 0) := by
    intro a
    by_cases hle : pdist a (0, 0) ^ 2 - t * a.1 ≤ 0
    · exact le_trans hle (mul_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _))
    · push_neg at hle
      have hsq : (pdist a (0, 0) ^ 2 - t * a.1) ^ 2 ≤ (pdist a (0, 0) * pdist a (t, 0)) ^ 2 := by
        rw [mul_pow, sq_pdist, sq_pdist]
        dsimp [sqdist]; nlinarith [sq_nonneg (t * a.2)]
      nlinarith [mul_nonneg (pdist_nonneg a (0, 0)) (pdist_nonneg a (t, 0))]
  have h1u := h1 u
  have h1v := h1 v
  rw [pdist_comm v (0, 0), pdist_comm v (t, 0)] at h1v
  have hcross : pdist (0, 0) v * u.1 + pdist u (0, 0) * v.1 ≤ 0 := by
    rcases le_or_gt u.1 0 with hu1 | hu1 <;> rcases le_or_gt v.1 0 with hv1 | hv1
    · nlinarith [pdist_nonneg u (0, 0), pdist_nonneg (0, 0) v]
    · have hprod : pdist u (0, 0) * v.1 ≤ pdist (0, 0) v * (-u.1) := by
        have hsq : (pdist u (0, 0) * v.1) ^ 2 ≤ (pdist (0, 0) v * (-u.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist, sq_pdist]
          dsimp [sqdist]
          have hmul : 0 ≤ (v.2 * (-u.1)) ^ 2 - ((-u.2) * v.1) ^ 2 := by
            have ha : 0 ≤ v.2 * (-u.1) - (-u.2) * v.1 := by linarith
            have hb : 0 ≤ v.2 * (-u.1) + (-u.2) * v.1 := by nlinarith
            nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist_nonneg (0, 0) v) (by linarith : 0 ≤ -u.1),
          mul_nonneg (pdist_nonneg u (0, 0)) (le_of_lt hv1)]
      linarith
    · have hprod : pdist (0, 0) v * u.1 ≤ pdist u (0, 0) * (-v.1) := by
        have hsq : (pdist (0, 0) v * u.1) ^ 2 ≤ (pdist u (0, 0) * (-v.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist, sq_pdist]
          dsimp [sqdist]
          have hmul : 0 ≤ ((-u.2) * (-v.1)) ^ 2 - (v.2 * u.1) ^ 2 := by
            have ha : 0 ≤ (-u.2) * (-v.1) - v.2 * u.1 := by linarith
            have hb : 0 ≤ (-u.2) * (-v.1) + v.2 * u.1 := by nlinarith
            nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist_nonneg u (0, 0)) (by linarith : 0 ≤ -v.1),
          mul_nonneg (pdist_nonneg (0, 0) v) (le_of_lt hu1)]
      linarith
    · exfalso; apply hnot0
      have h1' : v.2 * u.1 = 0 := by nlinarith
      have h2' : (-u.2) * v.1 = 0 := by nlinarith
      exact ⟨by nlinarith [mul_eq_zero.mp h2'], by nlinarith [mul_eq_zero.mp h1']⟩
  have hmul : pdist (0, 0) v * pdist u (0, 0) * (pdist u (0, 0) + pdist (0, 0) v) ≤
      pdist (0, 0) v * pdist u (0, 0) * (pdist u (t, 0) + pdist (t, 0) v) := by
    have ha := mul_le_mul_of_nonneg_left h1u (le_of_lt hdv)
    have hb := mul_le_mul_of_nonneg_left h1v (le_of_lt hdu)
    nlinarith
  exact le_of_mul_le_mul_left hmul (mul_pos hdv hdu)

private lemma pdist_zero_lt_sum {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2)
    (hneg : v.2 * u.1 - u.2 * v.1 < 0)
    {t : ℝ} (ht : 0 < t) :
    pdist u (0, 0) + pdist (0, 0) v < pdist u (t, 0) + pdist (t, 0) v := by
  have hu0 : pdist u (0, 0) ≠ 0 := by
    intro h0
    have hsq : sqdist u (0, 0) = 0 := by rw [← sq_pdist, h0, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    have hu1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have hu2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    rw [hu1, hu2, mul_zero, zero_mul, sub_zero] at hneg; exact lt_irrefl 0 hneg
  have hv0 : pdist (0, 0) v ≠ 0 := by
    intro h0
    have hsq : sqdist (0, 0) v = 0 := by rw [← sq_pdist, h0, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    rw [hv1, hv2, mul_zero, zero_mul, sub_zero] at hneg; exact lt_irrefl 0 hneg
  have hdu : 0 < pdist u (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hu0)
  have hdv : 0 < pdist (0, 0) v := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hv0)
  have h1 : ∀ (a : ℝ × ℝ), pdist a (0, 0) ^ 2 - t * a.1 ≤ pdist a (0, 0) * pdist a (t, 0) := by
    intro a
    by_cases hle : pdist a (0, 0) ^ 2 - t * a.1 ≤ 0
    · exact le_trans hle (mul_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _))
    · push_neg at hle
      have hsq : (pdist a (0, 0) ^ 2 - t * a.1) ^ 2 ≤ (pdist a (0, 0) * pdist a (t, 0)) ^ 2 := by
        rw [mul_pow, sq_pdist, sq_pdist]
        dsimp [sqdist]; nlinarith [sq_nonneg (t * a.2)]
      nlinarith [mul_nonneg (pdist_nonneg a (0, 0)) (pdist_nonneg a (t, 0))]
  have h1u := h1 u
  have h1v := h1 v
  rw [pdist_comm v (0, 0), pdist_comm v (t, 0)] at h1v
  have hcross : pdist (0, 0) v * u.1 + pdist u (0, 0) * v.1 < 0 := by
    rcases le_or_gt u.1 0 with hu1 | hu1 <;> rcases le_or_gt v.1 0 with hv1 | hv1
    · rcases eq_or_lt_of_le hu1 with hu1' | hu1'
      · rw [hu1', mul_zero, zero_sub] at hneg
        have hv1' : v.1 < 0 := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hu hv1]
        nlinarith [mul_nonneg (le_of_lt hdu) (le_of_lt (neg_pos.mpr hv1'))]
      · nlinarith [pdist_nonneg u (0, 0), pdist_nonneg (0, 0) v]
    · have hprod : pdist u (0, 0) * v.1 < pdist (0, 0) v * (-u.1) := by
        have hsq : (pdist u (0, 0) * v.1) ^ 2 < (pdist (0, 0) v * (-u.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist, sq_pdist]
          dsimp [sqdist]
          have ha : 0 < v.2 * (-u.1) - (-u.2) * v.1 := by linarith
          have hb : 0 ≤ v.2 * (-u.1) + (-u.2) * v.1 := by nlinarith
          have hpos : 0 < v.2 * (-u.1) + (-u.2) * v.1 := by
            have hnn1 : 0 ≤ v.2 * (-u.1) := mul_nonneg hv (by linarith)
            have hnn2 : 0 ≤ (-u.2) * v.1 := mul_nonneg (by linarith) (le_of_lt hv1)
            linarith
          have hmul : 0 < (v.2 * (-u.1)) ^ 2 - ((-u.2) * v.1) ^ 2 := by nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist_nonneg (0, 0) v) (by linarith : 0 ≤ -u.1),
          mul_nonneg (pdist_nonneg u (0, 0)) (le_of_lt hv1)]
      linarith
    · have hprod : pdist (0, 0) v * u.1 < pdist u (0, 0) * (-v.1) := by
        have hsq : (pdist (0, 0) v * u.1) ^ 2 < (pdist u (0, 0) * (-v.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist, sq_pdist]
          dsimp [sqdist]
          have ha : 0 < (-u.2) * (-v.1) - v.2 * u.1 := by linarith
          have hb : 0 < (-u.2) * (-v.1) + v.2 * u.1 := by
            have : 0 ≤ v.2 * u.1 := mul_nonneg hv (le_of_lt hu1)
            linarith
          have hmul : 0 < ((-u.2) * (-v.1)) ^ 2 - (v.2 * u.1) ^ 2 := by nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist_nonneg u (0, 0)) (by linarith : 0 ≤ -v.1),
          mul_nonneg (pdist_nonneg (0, 0) v) (le_of_lt hu1)]
      linarith
    · exfalso
      have h0_not : ¬ (u.2 = 0 ∧ v.2 = 0) := fun ⟨h1', h2'⟩ => by rw [h1', h2'] at hneg; simp at hneg
      have : v.2 * u.1 - u.2 * v.1 ≥ 0 := by nlinarith
      linarith
  have hmul : pdist (0, 0) v * pdist u (0, 0) * (pdist u (0, 0) + pdist (0, 0) v) <
      pdist (0, 0) v * pdist u (0, 0) * (pdist u (t, 0) + pdist (t, 0) v) := by
    have ha := mul_le_mul_of_nonneg_left h1u (le_of_lt hdv)
    have hb := mul_le_mul_of_nonneg_left h1v (le_of_lt hdu)
    have hlt' : 0 < -t * (pdist (0, 0) v * u.1 + pdist u (0, 0) * v.1) := by nlinarith
    nlinarith
  exact lt_of_mul_lt_mul_left hmul (mul_nonneg (le_of_lt hdv) (le_of_lt hdu))

lemma crossDist_le_via {L : ℝ} (hL : 0 ≤ L) {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2)
    {t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ L) :
    crossDist L u v ≤ pdist u (t, 0) + pdist (t, 0) v := by
  dsimp [crossDist]
  split_ifs with h
  · exact pdist_triangle u (t, 0) v
  · rw [min_le_iff]
    by_cases h0 : u.2 = 0 ∧ v.2 = 0
    · have hnot : ¬ (0 ≤ max u.1 v.1 ∧ min u.1 v.1 ≤ L) := fun h' => h (Or.inr ⟨h0.1, h0.2, h'.1, h'.2⟩)
      have hu0 : u.2 = 0 := h0.1
      have hv0 : v.2 = 0 := h0.2
      have hpu : ∀ a : ℝ, pdist u (a, 0) = |u.1 - a| := fun a => by
        dsimp [pdist, sqdist]; rw [hu0, sub_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      have hpv : ∀ a : ℝ, pdist (a, 0) v = |a - v.1| := fun a => by
        dsimp [pdist, sqdist]; rw [hv0, zero_sub, neg_sq, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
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
      · left; exact pdist_zero_le_sum hu hv (le_of_lt hneg) h0 ht0
      · right
        have hgt : L * (v.2 - u.2) < v.2 * u.1 - u.2 * v.1 := lt_of_not_ge (fun hle => hnot ⟨hge, hle⟩)
        let u' : ℝ × ℝ := (L - u.1, u.2)
        let v' : ℝ × ℝ := (L - v.1, v.2)
        have hL_eq : ∀ a : ℝ × ℝ, pdist a (L, 0) = pdist (L - a.1, a.2) (0, 0) := fun a => by
          dsimp [pdist, sqdist]; rw [show (a.1 - L) ^ 2 + (a.2 - 0) ^ 2 = (L - a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 by ring]
        have hL_eq' : ∀ a : ℝ × ℝ, pdist (L, 0) a = pdist (0, 0) (L - a.1, a.2) := fun a => by
          rw [pdist_comm, hL_eq, pdist_comm]
        have ht_eq : ∀ a : ℝ × ℝ, pdist a (t, 0) = pdist (L - a.1, a.2) (L - t, 0) := fun a => by
          dsimp [pdist, sqdist]; rw [show (a.1 - t) ^ 2 + (a.2 - 0) ^ 2 = (L - a.1 - (L - t)) ^ 2 + (a.2 - 0) ^ 2 by ring]
        have ht_eq' : ∀ a : ℝ × ℝ, pdist (t, 0) a = pdist (L - t, 0) (L - a.1, a.2) := fun a => by
          rw [pdist_comm, ht_eq, pdist_comm]
        rw [hL_eq u, hL_eq' v, ht_eq u, ht_eq' v]
        exact pdist_zero_le_sum (u := (L - u.1, u.2)) (v := (L - v.1, v.2)) hu hv
          (by dsimp; linarith) h0 (by linarith)

private lemma pdist_collinear_add {u v w : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : w = ((1 - s) * u.1 + s * v.1, (1 - s) * u.2 + s * v.2)) :
    pdist u w + pdist w v = pdist u v := by
  have h1 : pdist u w = s * pdist u v := by
    rw [hw]; dsimp [pdist, sqdist]
    rw [show (u.1 - ((1 - s) * u.1 + s * v.1)) ^ 2 + (u.2 - ((1 - s) * u.2 + s * v.2)) ^ 2 =
        s ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0]
  have h2 : pdist w v = (1 - s) * pdist u v := by
    rw [hw]; dsimp [pdist, sqdist]
    rw [show (((1 - s) * u.1 + s * v.1) - v.1) ^ 2 + (((1 - s) * u.2 + s * v.2) - v.2) ^ 2 =
        (1 - s) ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg (1 - s)), Real.sqrt_sq (by linarith)]
  rw [h1, h2]; ring

lemma crossDist_exists_via {L : ℝ} (hL : 0 ≤ L) {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧ crossDist L u v = pdist u (t, 0) + pdist (t, 0) v := by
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
      exact (pdist_collinear_add hs0 hs1 hw).symm
    · let t : ℝ := max 0 (min u.1 v.1)
      have ht0 : 0 ≤ t := le_max_left _ _
      have htL : t ≤ L := max_le hL hmin
      refine ⟨t, ht0, htL, ?_⟩
      have hpu : pdist u (t, 0) = |u.1 - t| := by
        dsimp [pdist, sqdist]; rw [hu0, sub_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      have hpv : pdist (t, 0) v = |t - v.1| := by
        dsimp [pdist, sqdist]; rw [hv0, zero_sub, neg_sq, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      have hpuv : pdist u v = |u.1 - v.1| := by
        dsimp [pdist, sqdist]; rw [hu0, hv0, sub_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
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
  · rcases le_total (pdist u (0, 0) + pdist (0, 0) v) (pdist u (L, 0) + pdist (L, 0) v) with hle | hle
    · exact ⟨0, le_rfl, hL, min_eq_left hle⟩
    · exact ⟨L, hL, le_rfl, min_eq_right hle⟩

structure GluedPlane (L : ℝ) (hL : 0 ≤ L) where
  side : Bool -- false: lower (y ≤ 0), true: upper (y ≥ 0)
  pt : ℝ × ℝ
  hy : if side then 0 ≤ pt.2 else pt.2 ≤ 0

noncomputable def gluedDist {L : ℝ} {hL : 0 ≤ L} (a b : GluedPlane L hL) : ℝ :=
  if a.side = b.side then pdist a.pt b.pt
  else if a.side = false then crossDist L a.pt b.pt
  else crossDist L b.pt a.pt

private lemma gluedDist_self {L : ℝ} {hL : 0 ≤ L} (a : GluedPlane L hL) : gluedDist a a = 0 := by
  simp [gluedDist, pdist_self]

private lemma gluedDist_comm {L : ℝ} {hL : 0 ≤ L} (a b : GluedPlane L hL) :
    gluedDist a b = gluedDist b a := by
  dsimp [gluedDist]
  cases ha : a.side <;> cases hb : b.side <;> simp [pdist_comm]

private lemma gluedDist_nonneg {L : ℝ} {hL : 0 ≤ L} (a b : GluedPlane L hL) : 0 ≤ gluedDist a b := by
  have hy_false : ∀ x : GluedPlane L hL, x.side = false → x.pt.2 ≤ 0 := fun x hx => by
    have h := x.hy; rw [hx] at h; dsimp at h; exact h
  have hy_true : ∀ x : GluedPlane L hL, x.side = true → 0 ≤ x.pt.2 := fun x hx => by
    have h := x.hy; rw [hx] at h; dsimp at h; exact h
  cases ha : a.side <;> cases hb : b.side <;> simp only [gluedDist, ha, hb, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · exact pdist_nonneg _ _
  · obtain ⟨_, _, _, ht⟩ := crossDist_exists_via hL (hy_false a ha) (hy_true b hb)
    rw [ht]; exact add_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _)
  · obtain ⟨_, _, _, ht⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true a ha)
    rw [ht]; exact add_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _)
  · exact pdist_nonneg _ _

private lemma gluedDist_triangle {L : ℝ} {hL : 0 ≤ L} (a b c : GluedPlane L hL) :
    gluedDist a c ≤ gluedDist a b + gluedDist b c := by
  have hy_false : ∀ x : GluedPlane L hL, x.side = false → x.pt.2 ≤ 0 := fun x hx => by
    have h := x.hy; rw [hx] at h; dsimp at h; exact h
  have hy_true : ∀ x : GluedPlane L hL, x.side = true → 0 ≤ x.pt.2 := fun x hx => by
    have h := x.hy; rw [hx] at h; dsimp at h; exact h
  cases ha : a.side <;> cases hb : b.side <;> cases hc : c.side
  · -- f, f, f
    simp [gluedDist, ha, hb, hc]; exact pdist_triangle _ _ _
  · -- f, f, t
    simp only [gluedDist, ha, hb, hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht0, htL, h⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true c hc)
    rw [h]
    exact le_trans (crossDist_le_via hL (hy_false a ha) (hy_true c hc) ht0 htL)
      (by linarith [pdist_triangle a.pt b.pt (t, 0)])
  · -- f, t, f
    simp [gluedDist, ha, hb, hc]
    obtain ⟨t1, _, _, h1⟩ := crossDist_exists_via hL (hy_false a ha) (hy_true b hb)
    obtain ⟨t2, _, _, h2⟩ := crossDist_exists_via hL (hy_false c hc) (hy_true b hb)
    rw [pdist_comm (t2, 0) b.pt, pdist_comm c.pt (t2, 0)] at h2
    rw [h1, h2]
    have htri1 := pdist_triangle a.pt (t1, 0) c.pt
    have htri2 := pdist_triangle (t1, 0) b.pt (t2, 0)
    have htri3 := pdist_triangle (t1, 0) (t2, 0) c.pt
    linarith
  · -- f, t, t
    simp only [gluedDist, ha, hb, hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht0, htL, h⟩ := crossDist_exists_via hL (hy_false a ha) (hy_true b hb)
    rw [h]
    exact le_trans (crossDist_le_via hL (hy_false a ha) (hy_true c hc) ht0 htL)
      (by linarith [pdist_triangle (t, 0) b.pt c.pt])
  · -- t, f, f
    simp only [gluedDist, ha, hb, hc, Bool.true_eq_false, ↓reduceIte]
    obtain ⟨t, ht0, htL, h⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true a ha)
    rw [h]
    exact le_trans (crossDist_le_via hL (hy_false c hc) (hy_true a ha) ht0 htL)
      (by linarith [pdist_triangle c.pt b.pt (t, 0), pdist_comm c.pt b.pt, pdist_comm c.pt (t, 0), pdist_comm (t, 0) a.pt])
  · -- t, f, t
    simp [gluedDist, ha, hb, hc]
    obtain ⟨t1, _, _, h1⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true a ha)
    obtain ⟨t2, _, _, h2⟩ := crossDist_exists_via hL (hy_false b hb) (hy_true c hc)
    rw [pdist_comm (t1, 0) a.pt, pdist_comm b.pt (t1, 0)] at h1
    rw [h1, h2]
    have htri1 := pdist_triangle a.pt (t1, 0) c.pt
    have htri2 := pdist_triangle (t1, 0) b.pt (t2, 0)
    have htri3 := pdist_triangle (t1, 0) (t2, 0) c.pt
    linarith
  · -- t, t, f
    simp only [gluedDist, ha, hb, hc, Bool.true_eq_false, ↓reduceIte]
    obtain ⟨t, ht0, htL, h⟩ := crossDist_exists_via hL (hy_false c hc) (hy_true b hb)
    rw [h]
    exact le_trans (crossDist_le_via hL (hy_false c hc) (hy_true a ha) ht0 htL)
      (by linarith [pdist_triangle (t, 0) b.pt a.pt, pdist_comm b.pt a.pt, pdist_comm (t, 0) a.pt])
  · -- t, t, t
    simp [gluedDist, ha, hb, hc]; exact pdist_triangle _ _ _

noncomputable instance gluedPlanePseudoMetric (L : ℝ) (hL : 0 ≤ L) :
    PseudoMetricSpace (GluedPlane L hL) where
  dist := gluedDist
  dist_self := gluedDist_self
  dist_comm := gluedDist_comm
  dist_triangle := gluedDist_triangle

private lemma pdist_le_crossDist {L : ℝ} (hL : 0 ≤ L) {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2) :
    pdist u v ≤ crossDist L u v := by
  obtain ⟨t, _, _, h⟩ := crossDist_exists_via hL hu hv
  rw [h]; exact pdist_triangle u (t, 0) v

private lemma rot_opposite_ray_le {u b d : ℝ × ℝ} (hu : 0 ≤ u.2) (hb : 0 ≤ b.2) (hd : d.2 ≤ 0)
    (hb0 : 0 < pdist b (0, 0))
    (hbd : b.2 * d.1 - d.2 * b.1 < 0) (hud : 0 < u.2 * d.1 - d.2 * u.1) :
    let s := pdist d (0, 0) / pdist b (0, 0)
    let d' : ℝ × ℝ := (-s * b.1, -s * b.2)
    pdist u d' ≤ pdist u d := by
  intro s d'
  have hd'_norm : pdist d' (0, 0) = pdist d (0, 0) := by
    dsimp [d', s, pdist, sqdist]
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
    have hmul : pdist b (0, 0) * (u.1 * d.1 + u.2 * d.2) ≤
        pdist d (0, 0) * -(u.1 * b.1 + u.2 * b.2) := by
      by_cases hd0 : pdist d (0, 0) = 0
      · have hd_eq : d = (0, 0) := by
          have hsq : sqdist d (0, 0) = 0 := by rw [← sq_pdist, hd0, zero_pow (by norm_num)]
          dsimp [sqdist] at hsq
          exact Prod.ext (by nlinarith [sq_nonneg d.1, sq_nonneg d.2]) (by nlinarith [sq_nonneg d.1, sq_nonneg d.2])
        rw [hd_eq, pdist_self]; simp
      · have hd_pos : 0 < pdist d (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hd0)
        rcases le_or_gt (u.1 * d.1 + u.2 * d.2) 0 with hud_dot | hud_dot
        · rcases le_or_gt (u.1 * b.1 + u.2 * b.2) 0 with hub_dot | hub_dot
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb0) hud_dot)
              (mul_nonneg (le_of_lt hd_pos) (by linarith))
          · -- Both sides ≤ 0, so we need ‖d‖^2 ⟨u, b⟩^2 ≤ ‖b‖^2 ⟨u, d⟩^2.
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
            have hsq : (pdist d (0, 0) * -(u.1 * b.1 + u.2 * b.2)) ^ 2 ≤
                (pdist b (0, 0) * (u.1 * d.1 + u.2 * d.2)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_pdist, sq_pdist]
              dsimp [sqdist]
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
              have hb2_pos : 0 < b.2 := lt_of_le_of_ne hb (fun h => by rw [← h, zero_mul] at hbd; exact lt_irrefl 0 hbd)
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
          have hsq : (pdist b (0, 0) * (u.1 * d.1 + u.2 * d.2)) ^ 2 ≤
              (pdist d (0, 0) * -(u.1 * b.1 + u.2 * b.2)) ^ 2 := by
            rw [mul_pow, mul_pow, sq_pdist, sq_pdist]
            dsimp [sqdist]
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
    rw [mul_comm (pdist b (0, 0)), mul_div_cancel_right₀ _ (ne_of_gt hb0)] at hdiv
    refine le_trans hdiv (le_of_eq (by ring))
  have hsq : pdist u d' ^ 2 ≤ pdist u d ^ 2 := by
    rw [sq_pdist, sq_pdist]
    have h1 : d'.1 ^ 2 + d'.2 ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by
      have hsq' := congrArg (· ^ 2) hd'_norm
      rw [sq_pdist, sq_pdist] at hsq'
      dsimp [sqdist] at hsq'
      simp only [sub_zero] at hsq'
      exact hsq'
    dsimp [sqdist]
    linarith [h1, hdot,
      show (u.1 - d'.1) ^ 2 + (u.2 - d'.2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 + (d'.1 ^ 2 + d'.2 ^ 2) - 2 * (u.1 * d'.1 + u.2 * d'.2) by ring,
      show (u.1 - d.1) ^ 2 + (u.2 - d.2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 + (d.1 ^ 2 + d.2 ^ 2) - 2 * (u.1 * d.1 + u.2 * d.2) by ring]
  nlinarith [pdist_nonneg u d', pdist_nonneg u d]

private lemma meetsComparison_of_prod2_fin4 {X : Type*} [PseudoMetricSpace X]
    {f : Fin 4 → X} (P : Fin 4 → ℝ × ℝ)
    (h01 : pdist (P 0) (P 1) ≤ dist (f 0) (f 1))
    (h12 : pdist (P 1) (P 2) ≤ dist (f 1) (f 2))
    (h23 : pdist (P 2) (P 3) ≤ dist (f 2) (f 3))
    (h30 : pdist (P 3) (P 0) ≤ dist (f 3) (f 0))
    (h02 : dist (f 0) (f 2) ≤ pdist (P 0) (P 2))
    (h13 : dist (f 1) (f 3) ≤ pdist (P 1) (P 3)) :
    ∃ (d : ℕ) (g : Fin 4 → EuclideanSpace ℝ (Fin d)),
      (∀ u v, (cycleGraph 4).Adj u v → dist (g u) (g v) ≤ dist (f u) (f v)) ∧
      (∀ u v, u ≠ v → ¬ (cycleGraph 4).Adj u v → dist (f u) (f v) ≤ dist (g u) (g v)) := by
  refine ⟨2, fun i => toE (P i), ?_, ?_⟩
  · intro u v huv
    rw [toE_dist]
    fin_cases u <;> fin_cases v
    all_goals try (exfalso; exact absurd huv (by intro h; have := h.2; revert this; decide))
    · exact h01
    · rw [pdist_comm, dist_comm]; exact h30
    · rw [pdist_comm, dist_comm]; exact h01
    · exact h12
    · rw [pdist_comm, dist_comm]; exact h12
    · exact h23
    · exact h30
    · rw [pdist_comm, dist_comm]; exact h23
  · intro u v hne hnon
    rw [toE_dist]
    fin_cases u <;> fin_cases v
    all_goals try (exfalso; exact hne rfl)
    all_goals try (exfalso; apply hnon; exact ⟨by decide, Or.inl (by decide)⟩)
    all_goals try (exfalso; apply hnon; exact ⟨by decide, Or.inr (by decide)⟩)
    · exact h02
    · exact h13
    · rw [pdist_comm, dist_comm]; exact h02
    · rw [pdist_comm, dist_comm]; exact h13

private lemma crossDist_eq_zero_of_neg {L : ℝ} (hL : 0 ≤ L) {d u : ℝ × ℝ} (hd : d.2 ≤ 0) (hu : 0 ≤ u.2)
    (hud : u.2 * d.1 - d.2 * u.1 ≤ 0)
    (hzero : d.2 = 0 → u.2 = 0 → d.1 ≤ 0 ∧ u.1 ≤ 0) :
    pdist d (0, 0) + pdist (0, 0) u ≤ pdist d (L, 0) + pdist (L, 0) u := by
  have h1 : ∀ t : ℝ, 0 ≤ t → pdist d (0, 0) + pdist (0, 0) u ≤ pdist d (t, 0) + pdist (t, 0) u := by
    intro t ht
    by_cases h0 : d.2 = 0 ∧ u.2 = 0
    · obtain ⟨hd1, hu1⟩ := hzero h0.1 h0.2
      dsimp [pdist, sqdist]; rw [h0.1, h0.2]
      simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
      rw [abs_of_nonpos hd1, abs_of_nonpos hu1, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · exact pdist_zero_le_sum hd hu hud h0 ht
  exact h1 L hL

private lemma glued_case_3_1_zero {L : ℝ} (hL : 0 ≤ L) (a b c d : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : 0 ≤ c.2) (hd : d.2 ≤ 0)
    (hdb : crossDist L d b = pdist d (0, 0) + pdist (0, 0) b) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist a b ∧ pdist (P 1) (P 2) ≤ pdist b c ∧
      pdist (P 2) (P 3) ≤ crossDist L d c ∧ pdist (P 3) (P 0) ≤ crossDist L d a ∧
      pdist a c ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  by_cases hpd : pdist d b = crossDist L d b
  · refine ⟨![a, b, c, d], le_rfl, le_rfl, ?_, ?_, le_rfl, ?_⟩
    · rw [pdist_comm]; exact pdist_le_crossDist hL hd hc
    · exact pdist_le_crossDist hL hd ha
    · change crossDist L d b ≤ pdist b d; rw [pdist_comm, hpd]
  · have hlt : pdist d b < crossDist L d b := lt_of_le_of_ne (pdist_le_crossDist hL hd hb) hpd
    have hb0 : 0 < pdist b (0, 0) := by
      by_contra h0
      have hb_eq : b = (0, 0) := by
        have h0' : pdist b (0, 0) = 0 := le_antisymm (not_lt.mp h0) (pdist_nonneg _ _)
        have hsq : sqdist b (0, 0) = 0 := by rw [← sq_pdist, h0', zero_pow (by norm_num)]
        dsimp [sqdist] at hsq
        exact Prod.ext (by nlinarith [sq_nonneg b.1, sq_nonneg b.2]) (by nlinarith [sq_nonneg b.1, sq_nonneg b.2])
      rw [hb_eq] at hdb
      have hself : pdist (0, 0) (0, 0) = 0 := pdist_self (0, 0)
      rw [hself, add_zero] at hdb
      rw [hb_eq] at hpd
      exact hpd hdb.symm
    let s := pdist d (0, 0) / pdist b (0, 0)
    let d' : ℝ × ℝ := (-s * b.1, -s * b.2)
    have hd'_norm : pdist (0, 0) d' = pdist d (0, 0) := by
      dsimp [d', s, pdist, sqdist]
      rw [show (0 - - (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
            Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1) ^ 2 +
          (0 - - (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
            Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.2) ^ 2 =
          (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
            Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      have hb0' : Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) ≠ 0 := ne_of_gt hb0
      field_simp
    have hbd' : pdist b d' = pdist d (0, 0) + pdist (0, 0) b := by
      dsimp [d', s, pdist, sqdist]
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
    have hd'_bound : ∀ u : ℝ × ℝ, 0 ≤ u.2 → pdist u d' ≤ crossDist L d u := by
      intro u hu
      have htri : pdist u d' ≤ pdist u (0, 0) + pdist d (0, 0) := by
        rw [← hd'_norm]; exact pdist_triangle u (0, 0) d'
      by_cases hL0 : L = 0
      · subst hL0
        by_cases h0' : d.2 = 0 ∧ u.2 = 0
        · by_cases hdu : 0 ≤ max d.1 u.1 ∧ min d.1 u.1 ≤ 0
          · have hcd : crossDist 0 d u = pdist d u := by
              dsimp [crossDist]; rw [if_pos (Or.inr ⟨h0'.1, h0'.2, hdu.1, hdu.2⟩)]
            have hsum : pdist d u = pdist d (0, 0) + pdist (0, 0) u := by
              dsimp [pdist, sqdist]; rw [h0'.1, h0'.2]
              simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs]
              rcases le_total d.1 u.1 with h1 | h1
              · have hd1 : d.1 ≤ 0 := by rw [min_eq_left h1] at hdu; exact hdu.2
                have hu1 : 0 ≤ u.1 := by rw [max_eq_right h1] at hdu; exact hdu.1
                rw [abs_of_nonpos hd1, abs_neg, abs_of_nonneg hu1, abs_of_nonpos (by linarith : d.1 - u.1 ≤ 0)]; ring
              · have hu1 : u.1 ≤ 0 := by rw [min_eq_right h1] at hdu; exact hdu.2
                have hd1 : 0 ≤ d.1 := by rw [max_eq_left h1] at hdu; exact hdu.1
                rw [abs_of_nonneg hd1, abs_neg, abs_of_nonpos hu1, abs_of_nonneg (by linarith : 0 ≤ d.1 - u.1)]; ring
            rw [hcd, hsum]; linarith [htri, pdist_comm (0, 0) u]
          · have hcd : crossDist 0 d u = pdist d (0, 0) + pdist (0, 0) u := by
              dsimp [crossDist]; rw [if_neg (fun h => by
                rcases h with ⟨hpos, _⟩ | ⟨_, _, h1, h2⟩
                · linarith [h0'.1, h0'.2]
                · exact hdu ⟨h1, h2⟩)]
              exact min_self _
            rw [hcd]; linarith [htri, pdist_comm (0, 0) u]
        · have hcd : crossDist 0 d u = pdist d (0, 0) + pdist (0, 0) u := by
            dsimp [crossDist]
            by_cases hpos : 0 < u.2 - d.2
            · by_cases h00 : u.2 * d.1 - d.2 * u.1 = 0
              · have h1 : pdist d u = pdist d (0, 0) + pdist (0, 0) u := by
                  have hw : (0, (0 : ℝ)) = ((1 - (-d.2 / (u.2 - d.2))) * d.1 + (-d.2 / (u.2 - d.2)) * u.1,
                      (1 - (-d.2 / (u.2 - d.2))) * d.2 + (-d.2 / (u.2 - d.2)) * u.2) := by
                    ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
                  exact (pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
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
          rw [hcd]; linarith [htri, pdist_comm (0, 0) u]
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
          · have h1 : crossDist L d b = pdist d b := by
              dsimp [crossDist]; rw [if_pos (Or.inl ⟨hpos, le_of_lt hgt, hL'⟩)]
            exact hpd h1.symm
          · push_neg at hL'
            have h1 := pdist_zero_lt_sum (u := (L - d.1, d.2)) (v := (L - b.1, b.2)) hd hb
              (by dsimp; linarith) hL_pos
            have hL_eq : ∀ x : ℝ × ℝ, pdist x (L, 0) = pdist (L - x.1, x.2) (0, 0) := fun x => by
              dsimp [pdist, sqdist]; rw [show (x.1 - L) ^ 2 + (x.2 - 0) ^ 2 = (L - x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 by ring]
            have hL_eq' : ∀ x : ℝ × ℝ, pdist (L, 0) x = pdist (0, 0) (L - x.1, x.2) := fun x => by
              rw [pdist_comm, hL_eq, pdist_comm]
            have h0_eq : ∀ x : ℝ × ℝ, pdist x (0, 0) = pdist (L - x.1, x.2) (L, 0) := fun x => by
              dsimp [pdist, sqdist]; rw [show (x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 = (L - x.1 - L) ^ 2 + (x.2 - 0) ^ 2 by ring]
            have h0_eq' : ∀ x : ℝ × ℝ, pdist (0, 0) x = pdist (L, 0) (L - x.1, x.2) := fun x => by
              rw [pdist_comm, h0_eq, pdist_comm]
            rw [← hL_eq d, ← hL_eq' b, ← h0_eq d, ← h0_eq' b] at h1
            have hle : pdist d (0, 0) + pdist (0, 0) b ≤ pdist d (L, 0) + pdist (L, 0) b := by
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
            · have hcd : crossDist L d b = pdist d b := by
                dsimp [crossDist]; rw [if_pos (Or.inr ⟨hd0, hb2, le_trans (le_of_lt hd1) (le_max_left _ _), hmin⟩)]
              exact hpd hcd.symm
            · push_neg at hmin
              have hlt' : pdist d (L, 0) + pdist (L, 0) b < pdist d (0, 0) + pdist (0, 0) b := by
                dsimp [pdist, sqdist]; rw [hd0, hb2]
                simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                  zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
                rw [abs_of_pos hd1, abs_of_pos hb1',
                  abs_of_pos (by linarith [min_le_left d.1 b.1]),
                  abs_of_neg (by linarith [min_le_right d.1 b.1])]
                linarith
              have hle' : pdist d (0, 0) + pdist (0, 0) b ≤ pdist d (L, 0) + pdist (L, 0) b := by
                rw [← hdb]; dsimp [crossDist]
                rw [if_neg (fun h => by rcases h with ⟨hpos, _⟩ | ⟨_, _, _, h2⟩; linarith; exact absurd h2 (not_le_of_gt hmin))]
                exact min_le_right _ _
              linarith
          have hcol : pdist d b = pdist d (0, 0) + pdist (0, 0) b := by
            dsimp [pdist, sqdist]; rw [hd0, hb2]
            simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg,
              abs_of_pos hd1, abs_of_nonpos hb1, abs_of_pos (by linarith : 0 < d.1 - b.1)]
            ring
          rw [hcol] at hpd
          exact hpd hdb.symm
        by_cases hud : 0 < u.2 * d.1 - d.2 * u.1
        · by_cases hbd_strict : b.2 * d.1 - d.2 * b.1 < 0
          · have hrot : pdist u d' ≤ pdist u d := by
              dsimp [d', s]; exact rot_opposite_ray_le hu hb hd hb0 hbd_strict hud
            exact le_trans hrot (by rw [pdist_comm]; exact pdist_le_crossDist hL hd hu)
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
              have hcol := pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
                ((div_le_one hpos).mpr (by linarith)) hw
              rw [hcol] at hdb
              exact hpd hdb.symm
        · push_neg at hud
          have hcd : pdist d (0, 0) + pdist (0, 0) u ≤ crossDist L d u := by
            dsimp [crossDist]
            split_ifs with hif
            · rcases hif with ⟨hpos, h0, _⟩ | ⟨hd0, hu0, hmax, hmin⟩
              · have h00 : u.2 * d.1 - d.2 * u.1 = 0 := le_antisymm hud h0
                have hw : (0, (0 : ℝ)) = ((1 - (-d.2 / (u.2 - d.2))) * d.1 + (-d.2 / (u.2 - d.2)) * u.1,
                    (1 - (-d.2 / (u.2 - d.2))) * d.2 + (-d.2 / (u.2 - d.2)) * u.2) := by
                  ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
                exact le_of_eq (pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
                  ((div_le_one hpos).mpr (by linarith)) hw)
              · have hd1 := hd_le_0 hd0
                rcases le_or_gt u.1 0 with hu1 | hu1
                · have hmax0 : max d.1 u.1 = 0 := le_antisymm (max_le hd1 hu1) hmax
                  rcases max_eq_iff.mp hmax0 with ⟨hd0', _⟩ | ⟨hu0', _⟩
                  · dsimp [pdist, sqdist]; rw [hd0, hu0, hd0']
                    simp
                  · dsimp [pdist, sqdist]; rw [hd0, hu0, hu0']
                    simp
                · dsimp [pdist, sqdist]; rw [hd0, hu0]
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
          exact le_trans htri (by linarith [hcd, pdist_comm (0, 0) u])
    refine ⟨![a, b, c, d'], le_rfl, le_rfl, ?_, ?_, le_rfl, ?_⟩
    · change pdist c d' ≤ crossDist L d c; exact hd'_bound c hc
    · change pdist d' a ≤ crossDist L d a; rw [pdist_comm]; exact hd'_bound a ha
    · change crossDist L d b ≤ pdist b d'; rw [hdb, hbd']

private lemma crossDist_flip {L : ℝ} {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2) :
    crossDist L (L - u.1, u.2) (L - v.1, v.2) = crossDist L u v := by
  let fl : ℝ × ℝ → ℝ × ℝ := fun p => (L - p.1, p.2)
  have hfl_p : ∀ x y, pdist (fl x) (fl y) = pdist x y := fun x y => by
    dsimp [fl, pdist, sqdist]; rw [show (L - x.1 - (L - y.1)) ^ 2 + (x.2 - y.2) ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 by ring]
  have h0_L : ∀ x : ℝ × ℝ, pdist (fl x) (0, 0) = pdist x (L, 0) := fun x => by
    dsimp [fl, pdist, sqdist]; rw [show (L - x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 = (x.1 - L) ^ 2 + (x.2 - 0) ^ 2 by ring]
  have h0_L' : ∀ x : ℝ × ℝ, pdist (0, 0) (fl x) = pdist (L, 0) x := fun x => by
    rw [pdist_comm, h0_L, pdist_comm]
  have hL_0 : ∀ x : ℝ × ℝ, pdist (fl x) (L, 0) = pdist x (0, 0) := fun x => by
    dsimp [fl, pdist, sqdist]; rw [show (L - x.1 - L) ^ 2 + (x.2 - 0) ^ 2 = (x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 by ring]
  have hL_0' : ∀ x : ℝ × ℝ, pdist (L, 0) (fl x) = pdist (0, 0) x := fun x => by
    rw [pdist_comm, hL_0, pdist_comm]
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
      pdist (P 0) (P 1) ≤ pdist a b ∧ pdist (P 1) (P 2) ≤ pdist b c ∧
      pdist (P 2) (P 3) ≤ crossDist L d c ∧ pdist (P 3) (P 0) ≤ crossDist L d a ∧
      pdist a c ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  by_cases hpd : pdist d b = crossDist L d b
  · refine ⟨![a, b, c, d], le_rfl, le_rfl, ?_, ?_, le_rfl, ?_⟩
    · change pdist c d ≤ crossDist L d c; rw [pdist_comm]; exact pdist_le_crossDist hL hd hc
    · change pdist d a ≤ crossDist L d a; exact pdist_le_crossDist hL hd ha
    · change crossDist L d b ≤ pdist b d; rw [pdist_comm, hpd]
  · have hcd : crossDist L d b = min (pdist d (0, 0) + pdist (0, 0) b) (pdist d (L, 0) + pdist (L, 0) b) := by
      dsimp [crossDist] at hpd ⊢
      split_ifs at hpd ⊢
      · exact absurd rfl hpd
      · rfl
    rcases min_cases (pdist d (0, 0) + pdist (0, 0) b) (pdist d (L, 0) + pdist (L, 0) b) with ⟨h0, _⟩ | ⟨hL', _⟩
    · exact glued_case_3_1_zero hL a b c d ha hb hc hd (hcd.trans h0)
    · -- Reflect x ↦ L - x!
      let fl : ℝ × ℝ → ℝ × ℝ := fun p => (L - p.1, p.2)
      have hfl_p : ∀ u v, pdist (fl u) (fl v) = pdist u v := fun u v => by
        dsimp [fl, pdist, sqdist]; rw [show (L - u.1 - (L - v.1)) ^ 2 + (u.2 - v.2) ^ 2 = (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 by ring]
      have hfl_c : ∀ u v, u.2 ≤ 0 → 0 ≤ v.2 → crossDist L (fl u) (fl v) = crossDist L u v := by
        intro u v hu hv
        -- crossDist is symmetric under x ↦ L - x
        have h0_L : ∀ x : ℝ × ℝ, pdist (fl x) (0, 0) = pdist x (L, 0) := fun x => by
          dsimp [fl, pdist, sqdist]; rw [show (L - x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 = (x.1 - L) ^ 2 + (x.2 - 0) ^ 2 by ring]
        have h0_L' : ∀ x : ℝ × ℝ, pdist (0, 0) (fl x) = pdist (L, 0) x := fun x => by
          rw [pdist_comm, h0_L, pdist_comm]
        have hL_0 : ∀ x : ℝ × ℝ, pdist (fl x) (L, 0) = pdist x (0, 0) := fun x => by
          dsimp [fl, pdist, sqdist]; rw [show (L - x.1 - L) ^ 2 + (x.2 - 0) ^ 2 = (x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 by ring]
        have hL_0' : ∀ x : ℝ × ℝ, pdist (L, 0) (fl x) = pdist (0, 0) x := fun x => by
          rw [pdist_comm, hL_0, pdist_comm]
        dsimp [crossDist, fl]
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
      have hdb_fl : crossDist L (fl d) (fl b) = pdist (fl d) (0, 0) + pdist (0, 0) (fl b) := by
        rw [hfl_c d b hd hb, hcd.trans hL']
        dsimp [fl, pdist, sqdist]
        rw [show (L - d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring,
          show (0 - (L - b.1)) ^ 2 + (0 - b.2) ^ 2 = (L - b.1) ^ 2 + (0 - b.2) ^ 2 by ring]
      obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := glued_case_3_1_zero hL (fl a) (fl b) (fl c) (fl d) ha hb hc hd hdb_fl
      refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hfl_p] using h1
      · simpa [hfl_p] using h2
      · simpa [hfl_c d c hd hc] using h3
      · simpa [hfl_c d a hd ha] using h4
      · simpa [hfl_p] using h5
      · simpa [hfl_c d b hd hb] using h6

private lemma crossDist_zero_left {L : ℝ} (hL : 0 ≤ L) {u : ℝ × ℝ} (hu : u.2 ≤ 0) :
    crossDist L u (0, 0) = pdist u (0, 0) := by
  apply le_antisymm
  · have h := @crossDist_le_via L hL u (0, 0) hu le_rfl 0 le_rfl hL
    rwa [pdist_self, add_zero] at h
  · exact pdist_le_crossDist hL hu le_rfl

private lemma crossDist_zero_right {L : ℝ} (hL : 0 ≤ L) {v : ℝ × ℝ} (hv : 0 ≤ v.2) :
    crossDist L (0, 0) v = pdist (0, 0) v := by
  apply le_antisymm
  · have h := @crossDist_le_via L hL (0, 0) v le_rfl hv 0 le_rfl hL
    rwa [pdist_self, zero_add] at h
  · exact pdist_le_crossDist hL le_rfl hv

private lemma dot_bisector_le_zero {b c d : ℝ × ℝ} (hb : 0 < b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0)
    (hbd : b.2 * d.1 - d.2 * b.1 ≤ 0) (hbc : 0 < b.2 * c.1 - c.2 * b.1) :
    pdist d (0, 0) * (b.1 * c.1 + b.2 * c.2) + pdist b (0, 0) * (c.1 * d.1 + c.2 * d.2) ≤ 0 := by
  let rb := pdist b (0, 0)
  let rd := pdist d (0, 0)
  let v1 := rd * b.1 + rb * d.1
  let v2 := rd * b.2 + rb * d.2
  have hrb_nn : 0 ≤ rb := pdist_nonneg _ _
  have hrd_nn : 0 ≤ rd := pdist_nonneg _ _
  have hv1_le : v1 ≤ 0 := by
    dsimp [v1]
    rcases le_or_gt b.1 0 with hb1 | hb1 <;> rcases le_or_gt d.1 0 with hd1 | hd1
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hrd_nn hb1) (mul_nonpos_of_nonneg_of_nonpos hrb_nn hd1)
    · have hsq : (rb * d.1) ^ 2 ≤ (rd * (-b.1)) ^ 2 := by
        rw [mul_pow, mul_pow]; dsimp [rd, rb]; rw [sq_pdist, sq_pdist]; dsimp [sqdist]
        have h1 : 0 ≤ (-d.2) * (-b.1) - b.2 * d.1 := by linarith
        have h2 : 0 ≤ (-d.2) * (-b.1) + b.2 * d.1 := by nlinarith
        have hmul : 0 ≤ ((-d.2) * (-b.1)) ^ 2 - (b.2 * d.1) ^ 2 := by nlinarith
        nlinarith
      have : rb * d.1 ≤ rd * (-b.1) := by
        nlinarith [mul_nonneg hrb_nn (le_of_lt hd1), mul_nonneg hrd_nn (by linarith : 0 ≤ -b.1)]
      linarith
    · have hsq : (rd * b.1) ^ 2 ≤ (rb * (-d.1)) ^ 2 := by
        rw [mul_pow, mul_pow]; dsimp [rd, rb]; rw [sq_pdist, sq_pdist]; dsimp [sqdist]
        have h1 : 0 ≤ b.2 * (-d.1) - (-d.2) * b.1 := by linarith
        have h2 : 0 ≤ b.2 * (-d.1) + (-d.2) * b.1 := by nlinarith
        have hmul : 0 ≤ (b.2 * (-d.1)) ^ 2 - ((-d.2) * b.1) ^ 2 := by nlinarith
        nlinarith
      have : rd * b.1 ≤ rb * (-d.1) := by
        nlinarith [mul_nonneg hrd_nn (le_of_lt hb1), mul_nonneg hrb_nn (by linarith : 0 ≤ -d.1)]
      linarith
    · exfalso; have h1 : 0 < b.2 * d.1 := mul_pos hb hd1; have h2 : d.2 * b.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd (le_of_lt hb1); linarith
  have hvb_nn : 0 ≤ v1 * b.1 + v2 * b.2 := by
    dsimp [v1, v2]
    have hcs : -(b.1 * d.1 + b.2 * d.2) ≤ rb * rd := by
      have hsq : (-(b.1 * d.1 + b.2 * d.2)) ^ 2 ≤ (rb * rd) ^ 2 := by
        rw [mul_pow]; dsimp [rb, rd]; rw [sq_pdist, sq_pdist]; dsimp [sqdist]
        nlinarith [sq_nonneg (b.1 * d.2 - b.2 * d.1)]
      nlinarith [mul_nonneg hrb_nn hrd_nn]
    have hrb_sq : rb ^ 2 = b.1 ^ 2 + b.2 ^ 2 := by dsimp [rb]; rw [sq_pdist]; dsimp [sqdist]; ring
    have hid : (rd * b.1 + rb * d.1) * b.1 + (rd * b.2 + rb * d.2) * b.2 =
        rb * (rb * rd + (b.1 * d.1 + b.2 * d.2)) := by
      calc (rd * b.1 + rb * d.1) * b.1 + (rd * b.2 + rb * d.2) * b.2
          = rd * (b.1 ^ 2 + b.2 ^ 2) + rb * (b.1 * d.1 + b.2 * d.2) := by ring
        _ = rd * rb ^ 2 + rb * (b.1 * d.1 + b.2 * d.2) := by rw [hrb_sq]
        _ = rb * (rb * rd + (b.1 * d.1 + b.2 * d.2)) := by ring
    rw [hid]; exact mul_nonneg hrb_nn (by linarith)
  have hid : (-c.2) * (v1 * b.1 + v2 * b.2) + b.2 * (v1 * c.1 + v2 * c.2) =
      v1 * (b.2 * c.1 - c.2 * b.1) := by ring
  have hrhs : v1 * (b.2 * c.1 - c.2 * b.1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv1_le (le_of_lt hbc)
  have h1 : 0 ≤ (-c.2) * (v1 * b.1 + v2 * b.2) := mul_nonneg (by linarith) hvb_nn
  have h2 : b.2 * (v1 * c.1 + v2 * c.2) ≤ 0 := by linarith
  have hvc : v1 * c.1 + v2 * c.2 ≤ 0 := nonpos_of_mul_nonpos_right h2 hb
  change v1 * c.1 + v2 * c.2 ≤ 0 at *
  linarith [show rd * (b.1 * c.1 + b.2 * c.2) + rb * (c.1 * d.1 + c.2 * d.2) = v1 * c.1 + v2 * c.2 by
    dsimp [v1, v2]; ring]

private lemma pdist_lt_sum_of_cross_ne {d b : ℝ × ℝ} (h0 : b.2 * d.1 - d.2 * b.1 ≠ 0) :
    pdist d b < pdist d (0, 0) + pdist (0, 0) b := by
  have hsq : pdist d b ^ 2 < (pdist d (0, 0) + pdist (0, 0) b) ^ 2 := by
    rw [add_sq, pdist_comm (0, 0) b, sq_pdist, sq_pdist, sq_pdist]; dsimp [sqdist]
    have hcs : -(d.1 * b.1 + d.2 * b.2) < pdist d (0, 0) * pdist b (0, 0) := by
      by_contra hge; push_neg at hge
      have hsq' : (pdist d (0, 0) * pdist b (0, 0)) ^ 2 ≤ (-(d.1 * b.1 + d.2 * b.2)) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (pdist_nonneg d (0, 0)) (pdist_nonneg b (0, 0))]) hge
      rw [mul_pow, sq_pdist, sq_pdist] at hsq'; dsimp [sqdist] at hsq'
      have hsq_id : (pdist d (0, 0) * pdist b (0, 0)) ^ 2 - (-(d.1 * b.1 + d.2 * b.2)) ^ 2 =
          ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) - (-(d.1 * b.1 + d.2 * b.2)) ^ 2 := by
        rw [mul_pow, sq_pdist, sq_pdist]; rfl
      have h00 : b.2 * d.1 - d.2 * b.1 = 0 := by nlinarith [sq_nonneg (d.1 * b.2 - d.2 * b.1)]
      exact h0 h00
    linarith [show (d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2 = ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) +
        2 * -(d.1 * b.1 + d.2 * b.2) + ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring]
  nlinarith [pdist_nonneg d b, pdist_nonneg d (0, 0), pdist_nonneg (0, 0) b]

private lemma pdist_scale_convex {p w : ℝ × ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pdist p ((1 - t) * 0 + t * w.1, (1 - t) * 0 + t * w.2) ≤
      (1 - t) * pdist p (0, 0) + t * pdist p w := by
  have h1 : pdist (0, 0) ((1 - t) * (-p.1), (1 - t) * (-p.2)) = (1 - t) * pdist p (0, 0) := by
    dsimp [pdist, sqdist]
    rw [show (0 - (1 - t) * -p.1) ^ 2 + (0 - (1 - t) * -p.2) ^ 2 = (1 - t) ^ 2 * ((p.1 - 0) ^ 2 + (p.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have h2 : pdist ((1 - t) * (-p.1), (1 - t) * (-p.2)) (t * w.1 - p.1, t * w.2 - p.2) = t * pdist p w := by
    dsimp [pdist, sqdist]
    rw [show ((1 - t) * -p.1 - (t * w.1 - p.1)) ^ 2 + ((1 - t) * -p.2 - (t * w.2 - p.2)) ^ 2 =
        t ^ 2 * ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht0]
  have htri := pdist_triangle (0, 0) ((1 - t) * (-p.1), (1 - t) * (-p.2)) (t * w.1 - p.1, t * w.2 - p.2)
  have heq : pdist p ((1 - t) * 0 + t * w.1, (1 - t) * 0 + t * w.2) = pdist (0, 0) (t * w.1 - p.1, t * w.2 - p.2) := by
    dsimp [pdist, sqdist]; congr 1; ring
  rw [heq]; linarith

private lemma crossDist_lt_sum_of_pos_cross {L : ℝ} {d b : ℝ × ℝ}
    (hL : 0 < L) (hd : d.2 ≤ 0) (hb : 0 < b.2)
    (hL' : L * (b.2 - d.2) < b.2 * d.1 - d.2 * b.1) (hlt : pdist d b < pdist d (0, 0) + pdist (0, 0) b) :
    crossDist L d b < pdist d (0, 0) + pdist (0, 0) b := by
  have hpos : 0 < b.2 - d.2 := by linarith
  let xw := (b.2 * d.1 - d.2 * b.1) / (b.2 - d.2)
  have hw_pos : 0 < xw := div_pos (lt_trans (mul_pos hL hpos) hL') hpos
  have hLxw : L < xw := (lt_div_iff₀ hpos).mpr hL'
  let t := L / xw
  have ht0 : 0 < t := div_pos hL hw_pos
  have ht1 : t ≤ 1 := (div_le_one hw_pos).mpr (le_of_lt hLxw)
  have hw_col : (xw, (0 : ℝ)) = ((1 - (-d.2 / (b.2 - d.2))) * d.1 + (-d.2 / (b.2 - d.2)) * b.1,
      (1 - (-d.2 / (b.2 - d.2))) * d.2 + (-d.2 / (b.2 - d.2)) * b.2) := by
    apply Prod.ext <;> dsimp [xw] <;> field_simp [ne_of_gt hpos] <;> ring
  have hdb_w : pdist d (xw, 0) + pdist (xw, 0) b = pdist d b :=
    pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos)) ((div_le_one hpos).mpr (by linarith)) hw_col
  have hL_pt : (L, (0 : ℝ)) = ((1 - t) * 0 + t * xw, (1 - t) * 0 + t * (0 : ℝ)) := by
    apply Prod.ext
    · dsimp [t]; field_simp [ne_of_gt hw_pos]; ring
    · ring
  have hc1 := pdist_scale_convex (p := d) (w := (xw, 0)) (le_of_lt ht0) ht1
  have hc2 := pdist_scale_convex (p := b) (w := (xw, 0)) (le_of_lt ht0) ht1
  rw [← hL_pt] at hc1 hc2
  have hsum : pdist d (L, 0) + pdist (L, 0) b < pdist d (0, 0) + pdist (0, 0) b := by
    rw [pdist_comm (xw, 0) b] at hdb_w
    have hmul : t * pdist d b < t * (pdist d (0, 0) + pdist b (0, 0)) := by
      rw [pdist_comm b (0, 0)]; exact mul_lt_mul_of_pos_left hlt ht0
    have hdb_w' : t * pdist d b = t * pdist d (xw, 0) + t * pdist b (xw, 0) := by rw [← hdb_w]; ring
    rw [pdist_comm (0, 0) b, pdist_comm (L, 0) b]
    linarith [hc1, hc2, hdb_w', hmul,
      show (1 - t) * pdist d (0, 0) = pdist d (0, 0) - t * pdist d (0, 0) by ring,
      show (1 - t) * pdist b (0, 0) = pdist b (0, 0) - t * pdist b (0, 0) by ring]
  exact lt_of_le_of_lt (crossDist_le_via (le_of_lt hL) hd (le_of_lt hb) (le_of_lt hL) le_rfl) hsum

private lemma glued_zero_b2_eq0 {L : ℝ} (hL : 0 ≤ L) {b c d : ℝ × ℝ}
    (hb2_0 : b.2 = 0) (hb1_gt : 0 < b.1) (hc2_neg : c.2 < 0) (hd : d.2 ≤ 0)
    (hd12_lt : crossDist L c b < pdist c (0, 0) + pdist (0, 0) b)
    (hbd : crossDist L d b = pdist d (0, 0) + pdist (0, 0) b) :
    pdist d (0, 0) * (b.1 * c.1 + b.2 * c.2) + pdist b (0, 0) * (c.1 * d.1 + c.2 * d.2) ≤ 0 := by
  have hc : c.2 ≤ 0 := le_of_lt hc2_neg
  let rd := pdist d (0, 0)
  let rb := pdist b (0, 0)
  have hL_pos : 0 < L := by
    by_contra hL0; push_neg at hL0
    have hL_eq : L = 0 := le_antisymm hL0 hL
    have h1 : pdist c (0, 0) + pdist (0, 0) b ≤ crossDist L c b := by
      dsimp [crossDist]
      split_ifs with hif
      · rcases hif with ⟨_, _, hL'⟩ | ⟨hc0, _⟩
        · rw [hL_eq, zero_mul, hb2_0, zero_mul, zero_sub] at hL'
          have : 0 < -c.2 * b.1 := mul_pos (by linarith) hb1_gt; linarith
        · linarith
      · exact le_min le_rfl (by rw [hL_eq])
    linarith
  have hd2_eq0 : d.2 = 0 := by
    by_contra hd0'
    have hd0 : d.2 < 0 := lt_of_le_of_ne hd hd0'
    have hpos : 0 < b.2 - d.2 := by linarith
    have hgt : 0 < b.2 * d.1 - d.2 * b.1 := by
      rw [hb2_0, zero_mul, zero_sub]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hd0 hb1_gt)
    have hlt_p : pdist d b < rd + rb := by
      dsimp [rd, rb]; rw [pdist_comm b (0, 0)]; exact pdist_lt_sum_of_cross_ne (ne_of_gt hgt)
    by_cases hL' : b.2 * d.1 - d.2 * b.1 ≤ L * (b.2 - d.2)
    · have h1 : crossDist L d b = pdist d b := by dsimp [crossDist]; rw [if_pos (Or.inl ⟨hpos, le_of_lt hgt, hL'⟩)]
      dsimp [rd, rb] at hlt_p; rw [pdist_comm b (0, 0)] at hlt_p; linarith
    · push_neg at hL'
      rw [hb2_0, zero_mul, zero_sub, zero_sub] at hL'
      have hLb : L < b.1 := by nlinarith
      have hpbL : pdist (L, 0) b = rb - L := by
        dsimp [pdist, sqdist, rb]; rw [hb2_0]
        simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
          add_zero, Real.sqrt_sq_eq_abs, abs_of_pos hb1_gt]
        exact (abs_of_neg (by linarith : L - b.1 < 0)).trans (by ring)
      have hpdL : pdist d (L, 0) < rd + L := by
        have hsq : pdist d (L, 0) ^ 2 < (rd + L) ^ 2 := by
          rw [add_sq]; dsimp [rd]; rw [sq_pdist, sq_pdist]; dsimp [sqdist]
          have hlt_L : -L * d.1 < L * pdist d (0, 0) := by
            have h1 : |d.1| < pdist d (0, 0) := by
              rw [← Real.sqrt_sq_eq_abs]
              dsimp [pdist, sqdist]
              apply Real.sqrt_lt_sqrt (sq_nonneg _)
              have : 0 < (d.2 - 0) ^ 2 := sq_pos_of_ne_zero (by linarith : d.2 - 0 ≠ 0)
              linarith [show (d.1 - 0) ^ 2 = d.1 ^ 2 by ring]
            nlinarith [neg_le_abs d.1]
          dsimp [rd] at *; nlinarith
        nlinarith [pdist_nonneg d (L, 0), pdist_nonneg d (0, 0)]
      have hle := crossDist_le_via hL hd (by rw [hb2_0]) hL le_rfl
      have hmin : crossDist L d b < rd + rb := by
        dsimp [rd, rb]; linarith [hle, hpbL, hpdL]
      dsimp [rd, rb] at hmin; rw [pdist_comm b (0, 0)] at hmin; linarith
  have hd1_le : d.1 ≤ 0 := by
    by_contra hd1; push_neg at hd1
    have hlt' : crossDist L d b < rd + rb := by
      dsimp [crossDist]
      split_ifs with hif
      · dsimp [pdist, sqdist, rd, rb]; rw [hd2_eq0, hb2_0]
        simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0),
          add_zero, Real.sqrt_sq_eq_abs, abs_of_pos hd1, abs_of_pos hb1_gt]
        rcases le_total d.1 b.1 with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      · have hmin_gt : L < min d.1 b.1 := by
          by_contra hle; push_neg at hle
          exact hif (Or.inr ⟨hd2_eq0, hb2_0, le_trans (le_of_lt hd1) (le_max_left _ _), hle⟩)
        have hLd : L < d.1 := lt_of_lt_of_le hmin_gt (min_le_left _ _)
        have hLb : L < b.1 := lt_of_lt_of_le hmin_gt (min_le_right _ _)
        have hsum : pdist d (L, 0) + pdist (L, 0) b < rd + rb := by
          have h1 : pdist d (L, 0) = d.1 - L := by
            dsimp [pdist, sqdist]; rw [hd2_eq0]
            simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
            exact abs_of_pos (by linarith)
          have h2 : pdist (L, 0) b = b.1 - L := by
            dsimp [pdist, sqdist]; rw [hb2_0]
            simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
            exact (abs_of_neg (by linarith)).trans (by ring)
          have h3 : rd = d.1 := by
            dsimp [rd, pdist, sqdist]; rw [hd2_eq0]
            simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
            exact abs_of_pos hd1
          have h4 : rb = b.1 := by
            dsimp [rb, pdist, sqdist]; rw [hb2_0]
            simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
            exact abs_of_pos hb1_gt
          linarith
        have hle := crossDist_le_via hL hd (le_of_eq hb2_0.symm) hL le_rfl
        dsimp [rd, rb] at hsum; rw [pdist_comm b (0, 0)] at hsum; linarith [hle, hsum]
    dsimp [rd, rb] at hlt'; rw [pdist_comm b (0, 0)] at hlt'; linarith
  have hrd_eq : pdist d (0, 0) = -d.1 := by
    dsimp [pdist, sqdist]; rw [hd2_eq0]
    simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    exact abs_of_nonpos hd1_le
  have hrb_eq : pdist b (0, 0) = b.1 := by
    dsimp [pdist, sqdist]; rw [hb2_0]
    simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    exact abs_of_pos hb1_gt
  rw [hrd_eq, hrb_eq, hb2_0, hd2_eq0]; ring_nf; exact le_rfl

private lemma glued_zero_b2_pos {L : ℝ} (hL : 0 ≤ L) {b c d : ℝ × ℝ}
    (hb2_pos : 0 < b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0)
    (hd12_lt : crossDist L c b < pdist c (0, 0) + pdist (0, 0) b)
    (hbd : crossDist L d b = pdist d (0, 0) + pdist (0, 0) b) :
    pdist d (0, 0) * (b.1 * c.1 + b.2 * c.2) + pdist b (0, 0) * (c.1 * d.1 + c.2 * d.2) ≤ 0 := by
  have hbc_pos : 0 < b.2 * c.1 - c.2 * b.1 := by
    by_contra hle; push_neg at hle
    have h1 : pdist b (0, 0) + pdist c (0, 0) ≤ crossDist L c b := by
      rw [pdist_comm b (0, 0), add_comm]
      dsimp [crossDist]
      split_ifs with hif
      · rcases hif with ⟨hpos, h0, _⟩ | ⟨hc0, hb0', _⟩
        · have h00 : b.2 * c.1 - c.2 * b.1 = 0 := le_antisymm hle h0
          have hw : (0, (0 : ℝ)) = ((1 - (-c.2 / (b.2 - c.2))) * c.1 + (-c.2 / (b.2 - c.2)) * b.1,
              (1 - (-c.2 / (b.2 - c.2))) * c.2 + (-c.2 / (b.2 - c.2)) * b.2) := by
            apply Prod.ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
          exact le_of_eq (pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
            ((div_le_one hpos).mpr (by linarith)) hw)
        · linarith
      · exact le_min le_rfl (crossDist_eq_zero_of_neg hL hc (le_of_lt hb2_pos) hle (fun _ hb0' => by linarith))
    rw [pdist_comm (0, 0) b] at hd12_lt; linarith
  have hL_pos : 0 < L := by
    by_contra hL0; push_neg at hL0
    have hL_eq : L = 0 := le_antisymm hL0 hL
    have h1 : pdist c (0, 0) + pdist (0, 0) b ≤ crossDist L c b := by
      dsimp [crossDist]
      split_ifs with hif
      · rcases hif with ⟨_, _, hL'⟩ | ⟨_, hb0', _⟩
        · rw [hL_eq, zero_mul] at hL'; linarith
        · linarith
      · exact le_min le_rfl (by rw [hL_eq])
    linarith
  have hbd_le : b.2 * d.1 - d.2 * b.1 ≤ 0 := by
    by_contra hgt; push_neg at hgt
    have hpos : 0 < b.2 - d.2 := by linarith
    have hlt' : pdist d b < pdist d (0, 0) + pdist (0, 0) b := pdist_lt_sum_of_cross_ne (ne_of_gt hgt)
    by_cases hL' : b.2 * d.1 - d.2 * b.1 ≤ L * (b.2 - d.2)
    · have h1 : crossDist L d b = pdist d b := by dsimp [crossDist]; rw [if_pos (Or.inl ⟨hpos, le_of_lt hgt, hL'⟩)]
      linarith
    · push_neg at hL'
      have h1 := crossDist_lt_sum_of_pos_cross hL_pos hd hb2_pos hL' hlt'
      linarith
  exact dot_bisector_le_zero hb2_pos hc hd hbd_le hbc_pos

private lemma glued_zero_b2_eq0_c2_eq0 {L : ℝ} (hL : 0 ≤ L) {b c d : ℝ × ℝ}
    (hb2_0 : b.2 = 0) (hb1_gt : 0 < b.1) (hc2_0 : c.2 = 0) (hd : d.2 ≤ 0)
    (hd12_lt : crossDist L c b < pdist c (0, 0) + pdist (0, 0) b)
    (hbd : crossDist L d b = pdist d (0, 0) + pdist (0, 0) b) :
    pdist d (0, 0) * (b.1 * c.1 + b.2 * c.2) + pdist b (0, 0) * (c.1 * d.1 + c.2 * d.2) ≤ 0 := by
  have hc : c.2 ≤ 0 := le_of_eq hc2_0
  have hb : 0 ≤ b.2 := le_of_eq hb2_0.symm
  have hc1_pos : 0 < c.1 := by
    by_contra hc1; push_neg at hc1
    have h1 : pdist c (0, 0) + pdist (0, 0) b ≤ crossDist L c b := by
      have hcb_eq : pdist c b = pdist c (0, 0) + pdist (0, 0) b := by
        dsimp [pdist, sqdist]; rw [hc2_0, hb2_0]
        simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hb1_gt, abs_of_nonpos hc1, abs_of_nonpos (by linarith : c.1 - b.1 ≤ 0)]
        ring
      have hcb_L : pdist c (0, 0) + pdist (0, 0) b ≤ pdist c (L, 0) + pdist (L, 0) b := by
        dsimp [pdist, sqdist]; rw [hc2_0, hb2_0]
        simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hb1_gt, abs_of_nonpos hc1, abs_of_nonpos (by linarith : c.1 - L ≤ 0)]
        linarith [neg_le_abs (L - b.1), le_abs_self (L - b.1)]
      dsimp [crossDist]; split_ifs
      · exact le_of_eq hcb_eq.symm
      · exact le_min le_rfl hcb_L
    linarith [h1, hd12_lt]
  have hL_pos : 0 < L := by
    by_contra hL0; push_neg at hL0
    have hL_eq : L = 0 := le_antisymm hL0 hL
    have h1 : pdist c (0, 0) + pdist (0, 0) b ≤ crossDist L c b := by
      have hiff_f : ¬ ((0 < b.2 - c.2 ∧ 0 ≤ b.2 * c.1 - c.2 * b.1 ∧ b.2 * c.1 - c.2 * b.1 ≤ L * (b.2 - c.2)) ∨
          (c.2 = 0 ∧ b.2 = 0 ∧ 0 ≤ max c.1 b.1 ∧ min c.1 b.1 ≤ L)) := by
        rintro (⟨hpos, _⟩ | ⟨_, _, _, hmin⟩)
        · rw [hb2_0, hc2_0, sub_self] at hpos; exact lt_irrefl 0 hpos
        · rw [hL_eq] at hmin; exact not_le.mpr (lt_min hc1_pos hb1_gt) hmin
      dsimp [crossDist]; rw [if_neg hiff_f]
      exact le_min le_rfl (by rw [hL_eq])
    linarith [h1, hd12_lt]
  have hd2_0 : d.2 = 0 := by
    by_contra hd2
    have hd2_neg : d.2 < 0 := lt_of_le_of_ne hd hd2
    by_cases hbL : b.1 ≤ L
    · have h1 : crossDist L d b = pdist d b := by
        dsimp [crossDist]; rw [if_pos (Or.inl ⟨by linarith,
          by rw [hb2_0, zero_mul, zero_sub]; nlinarith,
          by rw [hb2_0, zero_mul, zero_sub]; nlinarith⟩)]
      have h2 : pdist d b < pdist d (0, 0) + pdist (0, 0) b :=
        pdist_lt_sum_of_cross_ne (ne_of_gt (by rw [hb2_0, zero_mul, zero_sub]; nlinarith))
      linarith
    · push_neg at hbL
      have hpbL : pdist (L, 0) b = pdist (0, 0) b - L := by
        dsimp [pdist, sqdist]; rw [hb2_0]
        simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hb1_gt]
        exact (abs_of_neg (by linarith : L - b.1 < 0)).trans (by ring)
      have hpdL : pdist d (L, 0) < pdist d (0, 0) + L := by
        have hsq : pdist d (L, 0) ^ 2 < (pdist d (0, 0) + L) ^ 2 := by
          rw [add_sq, sq_pdist, sq_pdist]; dsimp [sqdist]
          have hlt_L : -L * d.1 < L * pdist d (0, 0) := by
            have h1 : |d.1| < pdist d (0, 0) := by
              rw [← Real.sqrt_sq_eq_abs]; dsimp [pdist, sqdist]; apply Real.sqrt_lt_sqrt (sq_nonneg _)
              have : 0 < (d.2 - 0) ^ 2 := sq_pos_of_ne_zero (ne_of_lt (by linarith : d.2 - 0 < 0))
              linarith [show (d.1 - 0) ^ 2 = d.1 ^ 2 by ring]
            nlinarith [neg_le_abs d.1]
          nlinarith
        nlinarith [pdist_nonneg d (L, 0), pdist_nonneg d (0, 0)]
      have hle := crossDist_le_via hL hd hb (le_of_lt hL_pos) le_rfl
      linarith
  have hd1_le : d.1 ≤ 0 := by
    by_contra hd1; push_neg at hd1
    have h1 : crossDist L d b < pdist d (0, 0) + pdist (0, 0) b := by
      dsimp [crossDist]
      split_ifs with hif
      · dsimp [pdist, sqdist]; rw [hd2_0, hb2_0]
        simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hd1, abs_of_pos hb1_gt]
        rcases le_total d.1 b.1 with h | h <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> linarith
      · have hmin_gt : L < min d.1 b.1 := by
          by_contra hle; push_neg at hle
          exact hif (Or.inr ⟨hd2_0, hb2_0, le_trans (le_of_lt hd1) (le_max_left _ _), hle⟩)
        have hL_pos' : 0 < L := hL_pos
        have hLd : L < d.1 := lt_of_lt_of_le hmin_gt (min_le_left _ _)
        have hLb : L < b.1 := lt_of_lt_of_le hmin_gt (min_le_right _ _)
        have h1' : pdist d (L, 0) = d.1 - L := by
          dsimp [pdist, sqdist]; rw [hd2_0]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact abs_of_pos (by linarith)
        have h2' : pdist (L, 0) b = b.1 - L := by
          dsimp [pdist, sqdist]; rw [hb2_0]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact (abs_of_neg (by linarith [hLb] : L - b.1 < 0)).trans (by ring)
        have h3' : pdist d (0, 0) = d.1 := by
          dsimp [pdist, sqdist]; rw [hd2_0]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact abs_of_pos hd1
        have h4' : pdist (0, 0) b = b.1 := by
          dsimp [pdist, sqdist]; rw [hb2_0]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hb1_gt]
        have hle := crossDist_le_via hL hd hb (le_of_lt hL_pos') le_rfl
        linarith [hle, h1', h2', h3', h4', hL_pos']
    linarith
  have hpd0 : pdist d (0, 0) = -d.1 := by
    dsimp [pdist, sqdist]; rw [hd2_0]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos hd1_le]
  have hpb0 : pdist b (0, 0) = b.1 := by
    dsimp [pdist, sqdist]; rw [hb2_0]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_of_pos hb1_gt]
  rw [hpd0, hpb0, hb2_0, hc2_0, hd2_0]
  linarith [show -d.1 * (b.1 * c.1 + 0 * 0) + b.1 * (c.1 * d.1 + 0 * 0) = 0 by ring]

set_option maxHeartbeats 400000 in
private lemma glued_zero_at_0 {L : ℝ} (hL : 0 ≤ L) (b c d : ℝ × ℝ)
    (hb : 0 ≤ b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0)
    (hbd : crossDist L d b = pdist d (0, 0) + pdist (0, 0) b) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist (0, 0) b ∧ pdist (P 1) (P 2) ≤ crossDist L c b ∧
      pdist (P 2) (P 3) ≤ pdist c d ∧ pdist (P 3) (P 0) ≤ crossDist L d (0, 0) ∧
      crossDist L c (0, 0) ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  have pdist_zero_eq : ∀ x : ℝ × ℝ, pdist x (0, 0) = 0 → x = (0, 0) := fun x hx => by
    have hsq : sqdist x (0, 0) = 0 := by rw [← sq_pdist, hx, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    exact Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
  let rb := pdist b (0, 0)
  let rd := pdist d (0, 0)
  let d12 := crossDist L c b
  let d23 := pdist c d
  have htri1 : rb + rd ≤ d12 + d23 := by
    have h1 := gluedDist_triangle (L := L) (hL := hL) ⟨true, b, hb⟩ ⟨false, c, hc⟩ ⟨false, d, hd⟩
    simp [gluedDist] at h1
    dsimp [rb, rd, d12, d23]
    rw [hbd, pdist_comm (0, 0) b] at h1
    linarith
  have htri2 : d12 ≤ rb + rd + d23 := by
    have h1 := gluedDist_triangle (L := L) (hL := hL) ⟨true, b, hb⟩ ⟨false, d, hd⟩ ⟨false, c, hc⟩
    simp [gluedDist] at h1
    dsimp [rb, rd, d12, d23]
    rw [hbd, pdist_comm d c, pdist_comm (0, 0) b] at h1
    linarith
  have htri3 : d23 ≤ rb + rd + d12 := by
    have h1 := gluedDist_triangle (L := L) (hL := hL) ⟨false, c, hc⟩ ⟨true, b, hb⟩ ⟨false, d, hd⟩
    simp [gluedDist] at h1
    dsimp [rb, rd, d12, d23]
    rw [hbd, pdist_comm (0, 0) b] at h1
    linarith
  let Q2 := triPoint (rb + rd) d12 d23 (-1)
  have hd12_nn : 0 ≤ d12 := by
    have h1 := gluedDist_nonneg (L := L) (hL := hL) ⟨false, c, hc⟩ ⟨true, b, hb⟩
    simpa [gluedDist] using h1
  have hQ2 := triPoint_dists (add_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _)) hd12_nn (pdist_nonneg _ _) (Or.inr rfl) htri1 htri2 htri3
  refine ⟨![(rb, 0), (0, 0), Q2, (rb + rd, 0)], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change pdist (rb, 0) (0, 0) ≤ pdist (0, 0) b
    simp [pdist, sqdist, rb]
  · change pdist (0, 0) Q2 ≤ crossDist L c b; exact le_of_eq hQ2.1
  · change pdist Q2 (rb + rd, 0) ≤ pdist c d; rw [pdist_comm]; exact le_of_eq hQ2.2
  · change pdist (rb + rd, 0) (rb, 0) ≤ crossDist L d (0, 0)
    rw [crossDist_zero_left hL hd]
    dsimp [pdist, sqdist, rb, rd]
    rw [show (Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) + Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) -
        Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 + (0 - 0) ^ 2 = (d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 by
      rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]; ring]
  · change crossDist L c (0, 0) ≤ pdist (rb, 0) Q2; rw [crossDist_zero_left hL hc]
    by_cases hbd0 : rb + rd = 0
    · have hrb0 : rb = 0 := by linarith [pdist_nonneg b (0, 0), pdist_nonneg d (0, 0)]
      have hb_eq : b = (0, 0) := pdist_zero_eq b hrb0
      rw [hrb0]
      have h1 : pdist (0, 0) Q2 = d12 := hQ2.1
      rw [h1]; dsimp [d12]; rw [hb_eq, crossDist_zero_left hL hc]
    · have hbd_pos : 0 < rb + rd := lt_of_le_of_ne (add_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _)) (Ne.symm hbd0)
      let t := rb / (rb + rd)
      have hmid : toE (rb, 0) = (1 - t) • toE (0, 0) + t • toE (rb + rd, 0) := by
        apply PiLp.ext; intro i; fin_cases i
        · change rb = (1 - t) * 0 + t * (rb + rd)
          dsimp [t]; field_simp [ne_of_gt hbd_pos]; ring
        · change (0 : ℝ) = (1 - t) * 0 + t * 0; ring
      have hvar := euclid_variance (toE Q2) (toE (0, 0)) (toE (rb + rd, 0)) t
      rw [← hmid, toE_dist, toE_dist, toE_dist, toE_dist] at hvar
      have h0L : pdist (0, 0) (rb + rd, 0) = rb + rd := by
        dsimp [pdist, sqdist]; rw [show (0 - (rb + rd)) ^ 2 + (0 - 0) ^ 2 = (rb + rd) ^ 2 by ring,
          Real.sqrt_sq (le_of_lt hbd_pos)]
      rw [pdist_comm Q2 (0, 0), pdist_comm Q2 (rb + rd, 0), hQ2.1, hQ2.2, h0L] at hvar
      -- (rb + rd) * pdist Q2 (rb, 0) ^ 2 = rd * d12 ^ 2 + rb * d23 ^ 2 - rb * rd * (rb + rd)
      have hsq_eq : (rb + rd) * pdist (rb, 0) Q2 ^ 2 = rd * d12 ^ 2 + rb * d23 ^ 2 - rb * rd * (rb + rd) := by
        rw [pdist_comm (rb, 0) Q2, hvar]; dsimp [t]; field_simp [ne_of_gt hbd_pos]; ring
      -- Need (rb + rd) * pdist c (0, 0) ^ 2 ≤ rd * d12 ^ 2 + rb * d23 ^ 2 - rb * rd * (rb + rd)
      -- i.e. 0 ≤ rd * (d12^2 - rb^2 - rc^2) + rb * (d23^2 - rd^2 - rc^2)
      let rc := pdist c (0, 0)
      have h_ineq : 0 ≤ rd * (d12 ^ 2 - rb ^ 2 - rc ^ 2) + rb * (d23 ^ 2 - rd ^ 2 - rc ^ 2) := by
        have hd23_id : d23 ^ 2 - rd ^ 2 - rc ^ 2 = -2 * (c.1 * d.1 + c.2 * d.2) := by
          dsimp [d23, rd, rc]; rw [sq_pdist, sq_pdist, sq_pdist]; dsimp [sqdist]; ring
        have hcs_cd : c.1 * d.1 + c.2 * d.2 ≤ rc * rd := by
          have hsq : (c.1 * d.1 + c.2 * d.2) ^ 2 ≤ (rc * rd) ^ 2 := by
            rw [mul_pow]; dsimp [rc, rd]; rw [sq_pdist, sq_pdist]; dsimp [sqdist]
            nlinarith [sq_nonneg (c.1 * d.2 - c.2 * d.1)]
          nlinarith [mul_nonneg (pdist_nonneg c (0, 0)) (pdist_nonneg d (0, 0))]
        by_cases hd12_eq : d12 = rb + rc
        · rw [hd12_eq, hd23_id]
          have h1 : (rb + rc) ^ 2 - rb ^ 2 - rc ^ 2 = 2 * rb * rc := by ring
          rw [h1]
          have hrb_nn : 0 ≤ rb := pdist_nonneg _ _
          have hcs' : 0 ≤ rc * rd - (c.1 * d.1 + c.2 * d.2) := by linarith
          have hmul : 0 ≤ 2 * rb * (rc * rd - (c.1 * d.1 + c.2 * d.2)) := mul_nonneg (by linarith) hcs'
          linarith
        · have hd12_lt : d12 < rb + rc := lt_of_le_of_ne (by
            have h1 := @crossDist_le_via L hL c b hc hb 0 le_rfl hL
            have h2 : pdist (0, 0) b = rb := pdist_comm (0, 0) b
            dsimp [d12, rc]; linarith) hd12_eq
          by_cases hb2_0 : b.2 = 0
          · -- If b.2 = 0 and d12 < rb + rc:
            -- Either c.2 = 0 (1D on x-axis) or crossDist L c b < rb + rc with 0 < -c.2 * b.1
            have hbc_ge : pdist b c ≤ d12 := by dsimp [d12]; rw [pdist_comm]; exact pdist_le_crossDist hL hc hb
            have hbc_sq : -2 * (b.1 * c.1 + b.2 * c.2) ≤ d12 ^ 2 - rb ^ 2 - rc ^ 2 := by
              have hsq : pdist b c ^ 2 ≤ d12 ^ 2 := sq_le_sq' (by linarith [pdist_nonneg b c, hd12_nn]) hbc_ge
              have hbc_id : pdist b c ^ 2 - rb ^ 2 - rc ^ 2 = -2 * (b.1 * c.1 + b.2 * c.2) := by
                dsimp [rb, rc]; rw [sq_pdist, sq_pdist, sq_pdist]; dsimp [sqdist]; ring
              linarith
            -- If b.2 = 0 and d12 < rb + rc:
            -- Since crossDist L c b < pdist c 0 + pdist 0 b, either b.1 > 0 or ...
            -- Wait: if d.2 = 0 and b.2 = 0 and b.1 > 0, then crossDist L d b = rd + rb forces d.1 ≤ 0!
            -- And if b.2 = 0, b.1 < 0, then crossDist L c b = min (rc + rb) (pdist c L + pdist L b) ≥ rc + rb (since L ≥ 0 and b.1 < 0), impossible!
            have hb1_gt : 0 < b.1 := by
              by_contra hb1; push_neg at hb1
              have h1 : pdist c (0, 0) + pdist (0, 0) b ≤ crossDist L c b := by
                dsimp [crossDist]
                split_ifs with hif
                · rcases hif with ⟨hpos, h0, _⟩ | ⟨hc0, hb0', hmax, _⟩
                  · have h00 : b.2 * c.1 - c.2 * b.1 = 0 := by rw [hb2_0, zero_mul, zero_sub] at h0 ⊢; nlinarith [mul_nonneg_of_nonpos_of_nonpos hc hb1]
                    have hw : (0, (0 : ℝ)) = ((1 - (-c.2 / (b.2 - c.2))) * c.1 + (-c.2 / (b.2 - c.2)) * b.1,
                        (1 - (-c.2 / (b.2 - c.2))) * c.2 + (-c.2 / (b.2 - c.2)) * b.2) := by
                      ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
                    exact le_of_eq (pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
                      ((div_le_one hpos).mpr (by linarith)) hw)
                  · exact le_of_eq (by
                      dsimp [pdist, sqdist]; rw [hc0, hb0']
                      simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
                        add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
                      have hc1 : 0 ≤ c.1 ∨ c.1 < 0 := le_or_gt 0 c.1
                      rcases hc1 with hc1 | hc1
                      · rw [abs_of_nonneg hc1, abs_of_nonpos hb1, abs_of_nonneg (by linarith : 0 ≤ c.1 - b.1)]; ring
                      · have hb0 : b.1 = 0 := by
                          rcases le_max_iff.mp hmax with h | h
                          · linarith
                          · exact le_antisymm hb1 h
                        rw [hb0, sub_zero, abs_of_neg hc1, abs_zero, add_zero])
                · refine le_min le_rfl (crossDist_eq_zero_of_neg hL hc hb (by rw [hb2_0, zero_mul, zero_sub]; have := mul_nonneg_of_nonpos_of_nonpos hc hb1; linarith) (fun hc0 hb0' => ⟨by
                    by_contra hc1; push_neg at hc1
                    exact absurd (Or.inr ⟨hc0, hb0', le_trans (le_of_lt hc1) (le_max_left _ _), by linarith [min_le_right c.1 b.1]⟩) hif, hb1⟩))
              have h2 : pdist (0, 0) b = rb := pdist_comm (0, 0) b
              dsimp [d12, rc] at hd12_lt; linarith
            -- Since b.2 = 0 and b.1 > 0, hbd : crossDist L d b = rd + rb forces d.2 ≤ 0 and d.1 ≤ 0!
            have hdot : pdist d (0, 0) * (b.1 * c.1 + b.2 * c.2) + pdist b (0, 0) * (c.1 * d.1 + c.2 * d.2) ≤ 0 := by
              rcases eq_or_lt_of_le hc with hc2_0 | hc2_neg
              · exact glued_zero_b2_eq0_c2_eq0 hL hb2_0 hb1_gt hc2_0 hd (by dsimp [d12, rc, rb] at hd12_lt; rw [pdist_comm (0, 0) b, add_comm]; exact hd12_lt) hbd
              · exact glued_zero_b2_eq0 hL hb2_0 hb1_gt hc2_neg hd (by dsimp [d12, rc, rb] at hd12_lt; rw [pdist_comm (0, 0) b, add_comm]; exact hd12_lt) hbd
            have hmul_bc := mul_le_mul_of_nonneg_left hbc_sq (pdist_nonneg d (0, 0))
            have hrb_id : rd * (-2 * (b.1 * c.1 + b.2 * c.2)) + rb * (-2 * (c.1 * d.1 + c.2 * d.2)) =
                -2 * (pdist d (0, 0) * (b.1 * c.1 + b.2 * c.2) + pdist b (0, 0) * (c.1 * d.1 + c.2 * d.2)) := by
              dsimp [rd, rb]; ring
            change rd * (-2 * (b.1 * c.1 + b.2 * c.2)) ≤ rd * (d12 ^ 2 - rb ^ 2 - rc ^ 2) at hmul_bc
            have hmul_cd : rb * (-2 * (c.1 * d.1 + c.2 * d.2)) = rb * (d23 ^ 2 - rd ^ 2 - rc ^ 2) := by rw [hd23_id]
            linarith
          · have hb2_pos : 0 < b.2 := lt_of_le_of_ne hb (Ne.symm hb2_0)
            have hbc_ge : pdist b c ≤ d12 := by dsimp [d12]; rw [pdist_comm]; exact pdist_le_crossDist hL hc hb
            have hbc_sq : -2 * (b.1 * c.1 + b.2 * c.2) ≤ d12 ^ 2 - rb ^ 2 - rc ^ 2 := by
              have hsq : pdist b c ^ 2 ≤ d12 ^ 2 := sq_le_sq' (by linarith [pdist_nonneg b c, hd12_nn]) hbc_ge
              have hbc_id : pdist b c ^ 2 - rb ^ 2 - rc ^ 2 = -2 * (b.1 * c.1 + b.2 * c.2) := by
                dsimp [rb, rc]; rw [sq_pdist, sq_pdist, sq_pdist]; dsimp [sqdist]; ring
              linarith
            have hdot := glued_zero_b2_pos hL hb2_pos hc hd (by dsimp [d12, rc, rb] at hd12_lt; rw [pdist_comm (0, 0) b]; linarith) hbd
            have hmul_bc := mul_le_mul_of_nonneg_left hbc_sq (pdist_nonneg d (0, 0))
            have hd23_id : d23 ^ 2 - rd ^ 2 - rc ^ 2 = -2 * (c.1 * d.1 + c.2 * d.2) := by
              dsimp [d23, rd, rc]; rw [sq_pdist, sq_pdist, sq_pdist]; dsimp [sqdist]; ring
            have hrb_id : rd * (-2 * (b.1 * c.1 + b.2 * c.2)) + rb * (-2 * (c.1 * d.1 + c.2 * d.2)) =
                -2 * (pdist d (0, 0) * (b.1 * c.1 + b.2 * c.2) + pdist b (0, 0) * (c.1 * d.1 + c.2 * d.2)) := by
              dsimp [rd, rb]; ring
            change rd * (-2 * (b.1 * c.1 + b.2 * c.2)) ≤ rd * (d12 ^ 2 - rb ^ 2 - rc ^ 2) at hmul_bc
            have hmul_cd : rb * (-2 * (c.1 * d.1 + c.2 * d.2)) = rb * (d23 ^ 2 - rd ^ 2 - rc ^ 2) := by rw [hd23_id]
            linarith
      have hsq_le : (rb + rd) * rc ^ 2 ≤ (rb + rd) * pdist (rb, 0) Q2 ^ 2 := by
        rw [hsq_eq]
        linarith [h_ineq, show (rd * d12 ^ 2 + rb * d23 ^ 2 - rb * rd * (rb + rd)) - (rb + rd) * rc ^ 2 =
            rd * (d12 ^ 2 - rb ^ 2 - rc ^ 2) + rb * (d23 ^ 2 - rd ^ 2 - rc ^ 2) by ring]
      have hrc_le : rc ^ 2 ≤ pdist (rb, 0) Q2 ^ 2 := le_of_mul_le_mul_left hsq_le hbd_pos
      nlinarith [pdist_nonneg c (0, 0), pdist_nonneg (rb, 0) Q2]
  · change crossDist L d b ≤ pdist (0, 0) (rb + rd, 0)
    rw [hbd]; dsimp [pdist, sqdist, rb, rd]
    rw [show (0 - (Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) + Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2))) ^ 2 +
      (0 - 0) ^ 2 = (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) + Real.sqrt ((0 - b.1) ^ 2 + (0 - b.2) ^ 2)) ^ 2 by
      rw [show (0 - b.1) ^ 2 + (0 - b.2) ^ 2 = (b.1 - 0) ^ 2 + (b.2 - 0) ^ 2 by ring]; ring,
      Real.sqrt_sq (by positivity)]

private lemma crossDist_reflect (L : ℝ) (u v : ℝ × ℝ) :
    crossDist L (v.1, -v.2) (u.1, -u.2) = crossDist L u v := by
  dsimp [crossDist, pdist, sqdist]
  have h1 : (-u.2 - -v.2) = v.2 - u.2 := by ring
  have h2 : (-u.2) * v.1 - (-v.2) * u.1 = v.2 * u.1 - u.2 * v.1 := by ring
  rw [h1, h2]
  have hiff : ((0 < v.2 - u.2 ∧ 0 ≤ v.2 * u.1 - u.2 * v.1 ∧ v.2 * u.1 - u.2 * v.1 ≤ L * (v.2 - u.2)) ∨
      (-v.2 = 0 ∧ -u.2 = 0 ∧ 0 ≤ max v.1 u.1 ∧ min v.1 u.1 ≤ L)) ↔
      ((0 < v.2 - u.2 ∧ 0 ≤ v.2 * u.1 - u.2 * v.1 ∧ v.2 * u.1 - u.2 * v.1 ≤ L * (v.2 - u.2)) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max u.1 v.1 ∧ min u.1 v.1 ≤ L)) := by
    constructor
    · rintro (h | ⟨h1', h2', h3', h4'⟩)
      · exact Or.inl h
      · refine Or.inr ⟨by linarith, by linarith, ?_, ?_⟩
        · rw [max_comm]; exact h3'
        · rw [min_comm]; exact h4'
    · rintro (h | ⟨h1', h2', h3', h4'⟩)
      · exact Or.inl h
      · refine Or.inr ⟨by linarith, by linarith, ?_, ?_⟩
        · rw [max_comm]; exact h3'
        · rw [min_comm]; exact h4'
  by_cases ha : ((0 < v.2 - u.2 ∧ 0 ≤ v.2 * u.1 - u.2 * v.1 ∧ v.2 * u.1 - u.2 * v.1 ≤ L * (v.2 - u.2)) ∨
      (-v.2 = 0 ∧ -u.2 = 0 ∧ 0 ≤ max v.1 u.1 ∧ min v.1 u.1 ≤ L))
  · rw [if_pos ha, if_pos (hiff.mp ha)]
    rw [show (v.1 - u.1) ^ 2 + (-v.2 - -u.2) ^ 2 = (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 by ring]
  · rw [if_neg ha, if_neg (mt hiff.mpr ha)]
    rw [show (v.1 - 0) ^ 2 + (-v.2 - 0) ^ 2 = (v.1 - 0) ^ 2 + (v.2 - 0) ^ 2 by ring,
      show (0 - u.1) ^ 2 + (0 - -u.2) ^ 2 = (u.1 - 0) ^ 2 + (u.2 - 0) ^ 2 by ring,
      show (u.1 - 0) ^ 2 + (u.2 - 0) ^ 2 = (0 - u.1) ^ 2 + (0 - u.2) ^ 2 by ring,
      show (0 - v.1) ^ 2 + (0 - v.2) ^ 2 = (v.1 - 0) ^ 2 + (v.2 - 0) ^ 2 by ring,
      show (v.1 - L) ^ 2 + (-v.2 - 0) ^ 2 = (v.1 - L) ^ 2 + (v.2 - 0) ^ 2 by ring,
      show (L - u.1) ^ 2 + (0 - -u.2) ^ 2 = (u.1 - L) ^ 2 + (u.2 - 0) ^ 2 by ring,
      show (u.1 - L) ^ 2 + (u.2 - 0) ^ 2 = (L - u.1) ^ 2 + (0 - u.2) ^ 2 by ring,
      show (L - v.1) ^ 2 + (0 - v.2) ^ 2 = (v.1 - L) ^ 2 + (v.2 - 0) ^ 2 by ring,
      add_comm (Real.sqrt ((v.1 - 0) ^ 2 + (v.2 - 0) ^ 2)),
      add_comm (Real.sqrt ((v.1 - L) ^ 2 + (v.2 - 0) ^ 2))]

private lemma crossDist_zero_L {c b : ℝ × ℝ} (hc : c.2 ≤ 0) (hb : 0 ≤ b.2) :
    crossDist 0 c b = pdist c (0, 0) + pdist (0, 0) b := by
  dsimp [crossDist]
  split_ifs with hif
  · rcases hif with ⟨hpos, h0, hL0⟩ | ⟨hc0, hb0, hmax, hmin⟩
    · rw [zero_mul] at hL0
      have h00 : b.2 * c.1 - c.2 * b.1 = 0 := le_antisymm hL0 h0
      have hw : (0, (0 : ℝ)) = ((1 - (-c.2 / (b.2 - c.2))) * c.1 + (-c.2 / (b.2 - c.2)) * b.1,
          (1 - (-c.2 / (b.2 - c.2))) * c.2 + (-c.2 / (b.2 - c.2)) * b.2) := by
        apply Prod.ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
      exact (pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
        ((div_le_one hpos).mpr (by linarith)) hw).symm
    · dsimp [pdist, sqdist]; rw [hc0, hb0]
      simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
      rcases le_or_gt 0 c.1 with hc1 | hc1
      · rcases min_le_iff.mp hmin with h | h
        · have hc0' : c.1 = 0 := le_antisymm h hc1
          rw [hc0', zero_sub, abs_zero, zero_add, abs_neg]
        · rw [abs_of_nonneg hc1, abs_of_nonpos h, abs_of_nonneg (by linarith : 0 ≤ c.1 - b.1)]; ring
      · have hb1 : 0 ≤ b.1 := by
          rcases le_max_iff.mp hmax with h | h
          · linarith
          · exact h
        rw [abs_of_neg hc1, abs_of_nonneg hb1, abs_of_nonpos (by linarith : c.1 - b.1 ≤ 0)]; ring
  · exact min_self _

private lemma opp_ray_eq_of_cross_zero {L : ℝ} (hL : 0 ≤ L) (hL_pos : 0 < L) {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0)
    (ha0 : 0 < pdist a (0, 0))
    (hac : crossDist L c a = pdist c (0, 0) + pdist (0, 0) a)
    (hcb : crossDist L c b < pdist c (0, 0) + pdist (0, 0) b)
    (hbc_pos_or : 0 < b.2 * c.1 - c.2 * b.1 ∨ (c.2 = 0 ∧ b.2 = 0 ∧ 0 < c.1 ∧ 0 < b.1))
    (hac0 : a.2 * c.1 - c.2 * a.1 = 0) :
    (-(pdist c (0, 0) / pdist a (0, 0)) * a.1, -(pdist c (0, 0) / pdist a (0, 0)) * a.2) = c := by
  let s := pdist c (0, 0) / pdist a (0, 0)
  have h00 : a.2 * c.1 = c.2 * a.1 := by linarith
  have ha_sq : pdist a (0, 0) ^ 2 = a.1 ^ 2 + a.2 ^ 2 := by rw [sq_pdist]; dsimp [sqdist]; ring
  have hc_sq : pdist c (0, 0) ^ 2 = c.1 ^ 2 + c.2 ^ 2 := by rw [sq_pdist]; dsimp [sqdist]; ring
  have hc2_eq : -s * a.2 = c.2 := by
    have hid : (c.1 ^ 2 + c.2 ^ 2) * a.2 ^ 2 - (-c.2) ^ 2 * (a.1 ^ 2 + a.2 ^ 2) =
        (a.2 * c.1 - c.2 * a.1) * (a.2 * c.1 + c.2 * a.1) := by ring
    rw [hac0, zero_mul] at hid
    have hsq : (pdist c (0, 0) * a.2) ^ 2 = (-c.2 * pdist a (0, 0)) ^ 2 := by
      rw [mul_pow, mul_pow, hc_sq, ha_sq]; linarith
    have h1 : pdist c (0, 0) * a.2 = -c.2 * pdist a (0, 0) := by
      nlinarith [mul_nonneg (pdist_nonneg c (0, 0)) ha, mul_nonneg (by linarith : 0 ≤ -c.2) (le_of_lt ha0)]
    dsimp [s]; have ha0' : pdist a (0, 0) ≠ 0 := ne_of_gt ha0; field_simp; linarith
  have ha1c1 : a.1 * c.1 ≤ 0 := by
    rcases eq_or_lt_of_le ha with ha2_0 | ha2_pos
    · rcases eq_or_lt_of_le hc with hc2_0 | hc2_neg
      · by_contra hpos; push_neg at hpos
        rcases lt_or_gt_of_ne (by intro h; rw [h, zero_mul] at hpos; linarith : a.1 ≠ 0) with ha1 | ha1
        · have hc1 : c.1 < 0 := by nlinarith
          rcases hbc_pos_or with h | ⟨_, _, hc1', _⟩
          · rw [hc2_0, zero_mul, sub_zero] at h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hc1)]
          · linarith
        · have hc1 : 0 < c.1 := by nlinarith
          have hlt_ca : pdist c a < pdist c (0, 0) + pdist (0, 0) a := by
            dsimp [pdist, sqdist]; rw [← ha2_0, hc2_0]
            simp only [sub_zero, zero_sub, sub_self, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
              add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hc1, abs_of_pos ha1]
            rcases le_total c.1 a.1 with h | h
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          have h1 : crossDist L c a < pdist c (0, 0) + pdist (0, 0) a := by
            dsimp [crossDist]
            split_ifs with hif
            · exact hlt_ca
            · have hmin_gt : L < min c.1 a.1 := by
                by_contra hle; push_neg at hle
                exact hif (Or.inr ⟨hc2_0, ha2_0.symm, le_trans (le_of_lt hc1) (le_max_left _ _), hle⟩)
              have hLc : L < c.1 := lt_of_lt_of_le hmin_gt (min_le_left _ _)
              have hLa : L < a.1 := lt_of_lt_of_le hmin_gt (min_le_right _ _)
              have h1' : pdist c (L, 0) = c.1 - L := by
                dsimp [pdist, sqdist]; rw [hc2_0]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact abs_of_pos (by linarith)
              have h2' : pdist (L, 0) a = a.1 - L := by
                dsimp [pdist, sqdist]; rw [← ha2_0]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact (abs_of_neg (by linarith)).trans (by ring)
              have h3' : pdist c (0, 0) = c.1 := by
                dsimp [pdist, sqdist]; rw [hc2_0]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact abs_of_pos hc1
              have h4' : pdist (0, 0) a = a.1 := by
                dsimp [pdist, sqdist]; rw [← ha2_0]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos ha1]
              have hle := crossDist_le_via hL hc ha (le_of_lt hL_pos) le_rfl
              linarith
          linarith
      · rw [← ha2_0, zero_mul] at h00
        have : a.1 = 0 := (mul_eq_zero.mp h00.symm).resolve_left (ne_of_lt hc2_neg)
        rw [this, zero_mul]
    · have h2 : a.2 * (a.1 * c.1) ≤ 0 := by
        rw [show a.2 * (a.1 * c.1) = (a.2 * c.1) * a.1 by ring, h00]
        nlinarith [sq_nonneg a.1, hc]
      exact nonpos_of_mul_nonpos_right h2 ha2_pos
  have hc1_eq : -s * a.1 = c.1 := by
    have hid : (c.1 ^ 2 + c.2 ^ 2) * a.1 ^ 2 - c.1 ^ 2 * (a.1 ^ 2 + a.2 ^ 2) =
        (c.2 * a.1 - a.2 * c.1) * (c.2 * a.1 + a.2 * c.1) := by ring
    rw [show c.2 * a.1 - a.2 * c.1 = 0 by linarith, zero_mul] at hid
    have hsq : (pdist c (0, 0) * a.1) ^ 2 = (c.1 * pdist a (0, 0)) ^ 2 := by
      rw [mul_pow, mul_pow, hc_sq, ha_sq]; nlinarith [hid]
    have h1 : pdist c (0, 0) * (-a.1) = c.1 * pdist a (0, 0) := by
      rcases le_or_gt 0 c.1 with hc1 | hc1
      · rcases eq_or_lt_of_le hc1 with hc10 | hc1_pos
        · rw [← hc10, zero_mul, zero_pow (by norm_num : 2 ≠ 0)] at hsq
          rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hsq) with h | h
          · rw [h, zero_mul, ← hc10, zero_mul]
          · rw [h, neg_zero, mul_zero, ← hc10, zero_mul]
        · have ha1 : 0 ≤ -a.1 := by
            have : a.1 ≤ 0 := by nlinarith [hc1_pos, ha1c1]
            linarith
          nlinarith [mul_nonneg (pdist_nonneg c (0, 0)) ha1, mul_nonneg hc1 (le_of_lt ha0)]
      · have ha1 : 0 ≤ a.1 := by nlinarith
        nlinarith [mul_nonneg (pdist_nonneg c (0, 0)) ha1, mul_nonneg (by linarith : 0 ≤ -c.1) (le_of_lt ha0)]
    dsimp [s]; have ha0' : pdist a (0, 0) ≠ 0 := ne_of_gt ha0; field_simp; linarith
  exact Prod.ext hc1_eq hc2_eq

private lemma pdist_opp_ray_le_crossDist {L : ℝ} (hL : 0 ≤ L) {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0)
    (ha0 : 0 < pdist a (0, 0))
    (hac : crossDist L c a = pdist c (0, 0) + pdist (0, 0) a) :
    let s := pdist c (0, 0) / pdist a (0, 0)
    pdist b (-s * a.1, -s * a.2) ≤ crossDist L c b := by
  intro s
  have hc'_norm : pdist (0, 0) (-s * a.1, -s * a.2) = pdist c (0, 0) := by
    dsimp [s, pdist, sqdist]
    rw [show (0 - - (Real.sqrt ((c.1 - 0) ^ 2 + (c.2 - 0) ^ 2) /
          Real.sqrt ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2)) * a.1) ^ 2 +
        (0 - - (Real.sqrt ((c.1 - 0) ^ 2 + (c.2 - 0) ^ 2) /
          Real.sqrt ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2)) * a.2) ^ 2 =
        (Real.sqrt ((c.1 - 0) ^ 2 + (c.2 - 0) ^ 2) /
          Real.sqrt ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2)) ^ 2 * ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have ha0' : Real.sqrt ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2) ≠ 0 := ne_of_gt ha0
    field_simp
  by_cases hcb : pdist c (0, 0) + pdist (0, 0) b ≤ crossDist L c b
  · exact le_trans (pdist_triangle b (0, 0) (-s * a.1, -s * a.2)) (by rw [hc'_norm, pdist_comm b (0, 0), add_comm]; exact hcb)
  · push_neg at hcb
    have hL_pos : 0 < L := by
      by_contra hL0; push_neg at hL0
      have hL_eq : L = 0 := le_antisymm hL0 hL
      rw [hL_eq, crossDist_zero_L hc hb] at hcb; linarith
    have hbc_pos_or : 0 < b.2 * c.1 - c.2 * b.1 ∨ (c.2 = 0 ∧ b.2 = 0 ∧ 0 < c.1 ∧ 0 < b.1) := by
      by_contra hnot; push_neg at hnot
      have h1 : pdist c (0, 0) + pdist (0, 0) b ≤ crossDist L c b := by
        dsimp [crossDist]
        split_ifs with hif
        · rcases hif with ⟨hpos, h0, _⟩ | ⟨hc0, hb0', hmax, hmin⟩
          · have h00 : b.2 * c.1 - c.2 * b.1 = 0 := le_antisymm (hnot.1) h0
            have hw : (0, (0 : ℝ)) = ((1 - (-c.2 / (b.2 - c.2))) * c.1 + (-c.2 / (b.2 - c.2)) * b.1,
                (1 - (-c.2 / (b.2 - c.2))) * c.2 + (-c.2 / (b.2 - c.2)) * b.2) := by
              apply Prod.ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
            exact le_of_eq (pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos))
              ((div_le_one hpos).mpr (by linarith)) hw)
          · have hc1_le : c.1 ≤ 0 ∨ b.1 ≤ 0 := by
              by_contra hpos2; push_neg at hpos2
              exact absurd hpos2.2 (not_lt.mpr (hnot.2 hc0 hb0' hpos2.1))
            dsimp [pdist, sqdist]; rw [hc0, hb0']
            simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
              add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
            rcases hc1_le with hc1 | hb1
            · rcases eq_or_lt_of_le hc1 with hc10 | hc1_neg
              · rw [hc10]; simp only [abs_zero, zero_add, zero_sub, abs_neg]; rfl
              · have hb1 : 0 ≤ b.1 := by
                  rcases le_max_iff.mp hmax with h | h
                  · linarith
                  · exact h
                rw [abs_of_neg hc1_neg, abs_of_nonneg hb1, abs_of_nonpos (by linarith : c.1 - b.1 ≤ 0)]; linarith
            · rcases eq_or_lt_of_le hb1 with hb10 | hb1_neg
              · rw [hb10]; simp only [abs_zero, add_zero, sub_zero]; rfl
              · have hc1 : 0 ≤ c.1 := by
                  rcases le_max_iff.mp hmax with h | h
                  · exact h
                  · linarith
                rw [abs_of_nonneg hc1, abs_of_neg hb1_neg, abs_of_nonneg (by linarith : 0 ≤ c.1 - b.1)]; linarith
        · exact le_min le_rfl (crossDist_eq_zero_of_neg hL hc hb hnot.1 (fun hc0 hb0' => by
            by_contra hnot2; push_neg at hnot2
            by_cases hc1_pos : 0 < c.1
            · have hb1_pos : 0 < b.1 := by
                by_contra hb1; push_neg at hb1
                exact absurd (Or.inr ⟨hc0, hb0', le_trans (le_of_lt hc1_pos) (le_max_left _ _),
                  le_trans (min_le_right _ _) (le_trans hb1 hL)⟩) hif
              exact absurd hb1_pos (not_lt.mpr (hnot.2 hc0 hb0' hc1_pos))
            · push_neg at hc1_pos
              have hb1_pos : 0 < b.1 := hnot2 hc1_pos
              exact absurd (Or.inr ⟨hc0, hb0', le_trans (le_of_lt hb1_pos) (le_max_right _ _),
                le_trans (min_le_left _ _) (le_trans hc1_pos hL)⟩) hif))
      linarith
    have hac_le : a.2 * c.1 - c.2 * a.1 ≤ 0 := by
      by_contra hgt; push_neg at hgt
      have hpos : 0 < a.2 - c.2 := by
        by_contra hle; push_neg at hle
        have ha0' : a.2 = 0 := le_antisymm (by linarith) ha
        have hc0' : c.2 = 0 := le_antisymm hc (by linarith)
        rw [ha0', hc0'] at hgt; linarith
      have hlt_p : pdist c a < pdist c (0, 0) + pdist (0, 0) a := pdist_lt_sum_of_cross_ne (ne_of_gt hgt)
      by_cases hL' : a.2 * c.1 - c.2 * a.1 ≤ L * (a.2 - c.2)
      · have h1 : crossDist L c a = pdist c a := by dsimp [crossDist]; rw [if_pos (Or.inl ⟨hpos, le_of_lt hgt, hL'⟩)]
        linarith
      · push_neg at hL'
        rcases eq_or_lt_of_le ha with ha2_0 | ha2_pos
        · rw [← ha2_0, zero_mul, zero_sub, zero_sub] at hL'
          have hc0_neg : c.2 < 0 := by linarith
          have hLa : L < a.1 := by nlinarith
          have ha1_pos : 0 < a.1 := lt_trans hL_pos hLa
          have hpaL : pdist (L, 0) a = pdist (0, 0) a - L := by
            dsimp [pdist, sqdist]; rw [← ha2_0]
            simp only [zero_sub, neg_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos ha1_pos]
            exact (abs_of_neg (by linarith : L - a.1 < 0)).trans (by ring)
          have hpcL : pdist c (L, 0) < pdist c (0, 0) + L := by
            have hsq : pdist c (L, 0) ^ 2 < (pdist c (0, 0) + L) ^ 2 := by
              rw [add_sq, sq_pdist, sq_pdist]; dsimp [sqdist]
              have hlt_L : -L * c.1 < L * pdist c (0, 0) := by
                have h1 : |c.1| < pdist c (0, 0) := by
                  rw [← Real.sqrt_sq_eq_abs]; dsimp [pdist, sqdist]; apply Real.sqrt_lt_sqrt (sq_nonneg _)
                  have : 0 < (c.2 - 0) ^ 2 := sq_pos_of_ne_zero (by linarith : c.2 - 0 ≠ 0)
                  linarith [show (c.1 - 0) ^ 2 = c.1 ^ 2 by ring]
                nlinarith [neg_le_abs c.1]
              nlinarith
            nlinarith [pdist_nonneg c (L, 0), pdist_nonneg c (0, 0)]
          have hle := crossDist_le_via hL hc ha (le_of_lt hL_pos) le_rfl
          linarith
        · have h1 := crossDist_lt_sum_of_pos_cross hL_pos hc ha2_pos hL' hlt_p
          linarith
    rcases eq_or_lt_of_le hac_le with hac0 | hac_neg
    · have hceq := opp_ray_eq_of_cross_zero hL hL_pos ha hb hc ha0 hac hcb hbc_pos_or hac0
      rw [hceq, pdist_comm]; exact pdist_le_crossDist hL hc hb
    · have hbc_pos : 0 < b.2 * c.1 - c.2 * b.1 := by
        rcases hbc_pos_or with h | ⟨hc0, _, hc1, _⟩
        · exact h
        · exfalso; rw [hc0, zero_mul, sub_zero] at hac_neg
          have : 0 ≤ a.2 * c.1 := mul_nonneg ha (le_of_lt hc1); linarith
      exact le_trans (rot_opposite_ray_le hb ha hc ha0 hac_neg hbc_pos) (by rw [pdist_comm]; exact pdist_le_crossDist hL hc hb)

private lemma pdist_reflect_zero (x : ℝ × ℝ) : pdist (x.1, -x.2) (0, 0) = pdist x (0, 0) := by
  dsimp [pdist, sqdist]; rw [show (-x.2 - 0) ^ 2 = (x.2 - 0) ^ 2 by ring]

private lemma pdist_opp_ray_self (a c : ℝ × ℝ) (ha : 0 < pdist a (0, 0)) :
    let s := pdist c (0, 0) / pdist a (0, 0)
    pdist a (-s * a.1, -s * a.2) = pdist c (0, 0) + pdist (0, 0) a := by
  intro s
  have ha_sq : (a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 = pdist a (0, 0) ^ 2 := by rw [sq_pdist]; rfl
  have hs_nn : 0 ≤ 1 + s := add_nonneg zero_le_one (div_nonneg (pdist_nonneg _ _) (le_of_lt ha))
  dsimp [pdist, sqdist]
  have h1 : (a.1 - -s * a.1) ^ 2 + (a.2 - -s * a.2) ^ 2 = (1 + s) ^ 2 * ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs_nn]
  have ha' : Real.sqrt ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2) ≠ 0 := ne_of_gt ha
  dsimp [s, pdist, sqdist]
  rw [show (0 - a.1) ^ 2 + (0 - a.2) ^ 2 = (a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 by ring]
  field_simp; ring

private lemma glued_zero_nondeg {L : ℝ} (hL : 0 ≤ L) {a b c d : ℝ × ℝ}
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0)
    (ha_pos : 0 < pdist a (0, 0)) (hb_pos : 0 < pdist b (0, 0))
    (hac : crossDist L c a = pdist c (0, 0) + pdist (0, 0) a)
    (hbd : crossDist L d b = pdist d (0, 0) + pdist (0, 0) b)
    (hcos : (c.1 * d.1 + c.2 * d.2) * (pdist a (0, 0) * pdist b (0, 0)) ≤
      (a.1 * b.1 + a.2 * b.2) * (pdist c (0, 0) * pdist d (0, 0))) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist a b ∧ pdist (P 1) (P 2) ≤ crossDist L c b ∧
      pdist (P 2) (P 3) ≤ pdist c d ∧ pdist (P 3) (P 0) ≤ crossDist L d a ∧
      crossDist L c a ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  let ra := pdist a (0, 0); let rb := pdist b (0, 0)
  let rc := pdist c (0, 0); let rd := pdist d (0, 0)
  let s := rc / ra; let t := rd / rb
  let c' : ℝ × ℝ := (-s * a.1, -s * a.2)
  let d' : ℝ × ℝ := (-t * b.1, -t * b.2)
  refine ⟨![a, b, c', d'], le_rfl, pdist_opp_ray_le_crossDist hL ha hb hc ha_pos hac, ?_, ?_, ?_, ?_⟩
  · have hsq : pdist c' d' ^ 2 ≤ pdist c d ^ 2 := by
      rw [sq_pdist, sq_pdist]
      have ha_sq : ra ^ 2 = a.1 ^ 2 + a.2 ^ 2 := by dsimp [ra]; rw [sq_pdist]; dsimp [sqdist]; ring
      have hb_sq : rb ^ 2 = b.1 ^ 2 + b.2 ^ 2 := by dsimp [rb]; rw [sq_pdist]; dsimp [sqdist]; ring
      have hc_sq : rc ^ 2 = c.1 ^ 2 + c.2 ^ 2 := by dsimp [rc]; rw [sq_pdist]; dsimp [sqdist]; ring
      have hd_sq : rd ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by dsimp [rd]; rw [sq_pdist]; dsimp [sqdist]; ring
      have ha' : ra ≠ 0 := ne_of_gt ha_pos
      have hb' : rb ≠ 0 := ne_of_gt hb_pos
      have h_ring : (- (rc / ra) * a.1 - - (rd / rb) * b.1) ^ 2 + (- (rc / ra) * a.2 - - (rd / rb) * b.2) ^ 2 =
          (rc / ra) ^ 2 * (a.1 ^ 2 + a.2 ^ 2) + (rd / rb) ^ 2 * (b.1 ^ 2 + b.2 ^ 2) - 2 * (rc * rd / (ra * rb)) * (a.1 * b.1 + a.2 * b.2) := by ring
      have h1 : sqdist c' d' = rc ^ 2 + rd ^ 2 - 2 * ((rc * rd / (ra * rb)) * (a.1 * b.1 + a.2 * b.2)) := by
        dsimp [sqdist, c', d', s, t]
        rw [h_ring, ← ha_sq, ← hb_sq]; field_simp
      have h2 : sqdist c d = rc ^ 2 + rd ^ 2 - 2 * (c.1 * d.1 + c.2 * d.2) := by
        dsimp [sqdist]; nlinarith [hc_sq, hd_sq]
      have h_div : c.1 * d.1 + c.2 * d.2 ≤ (rc * rd / (ra * rb)) * (a.1 * b.1 + a.2 * b.2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ha_pos hb_pos)]
        nlinarith [hcos]
      rw [h1, h2]; exact sub_le_sub_left (mul_le_mul_of_nonneg_left h_div (by norm_num)) _
    dsimp
    rw [← Real.sqrt_sq (pdist_nonneg c' d'), ← Real.sqrt_sq (pdist_nonneg c d)]
    exact Real.sqrt_le_sqrt hsq
  · rw [pdist_comm]; exact pdist_opp_ray_le_crossDist hL hb ha hd hb_pos hbd
  · rw [hac]; exact le_of_eq (pdist_opp_ray_self a c ha_pos).symm
  · rw [hbd]; exact le_of_eq (pdist_opp_ray_self b d hb_pos).symm

private lemma glued_case_2_2_same_zero {L : ℝ} (hL : 0 ≤ L) (a b c d : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0)
    (hac : crossDist L c a = pdist c (0, 0) + pdist (0, 0) a)
    (hbd : crossDist L d b = pdist d (0, 0) + pdist (0, 0) b) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist a b ∧ pdist (P 1) (P 2) ≤ crossDist L c b ∧
      pdist (P 2) (P 3) ≤ pdist c d ∧ pdist (P 3) (P 0) ≤ crossDist L d a ∧
      crossDist L c a ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  have pdist_zero_eq : ∀ x : ℝ × ℝ, pdist x (0, 0) = 0 → x = (0, 0) := fun x hx => by
    have hsq : sqdist x (0, 0) = 0 := by rw [← sq_pdist, hx, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    exact Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
  by_cases ha0 : pdist a (0, 0) = 0
  · obtain rfl := pdist_zero_eq a ha0
    exact glued_zero_at_0 hL b c d hb hc hd hbd
  by_cases hb0 : pdist b (0, 0) = 0
  · obtain rfl := pdist_zero_eq b hb0
    obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ := glued_zero_at_0 hL a d c ha hd hc hac
    exact ⟨![P 1, P 0, P 3, P 2],
      by dsimp; rw [pdist_comm (P 1) (P 0), pdist_comm a (0, 0)]; exact h01,
      by dsimp; rw [pdist_comm]; exact h30,
      by dsimp; rw [pdist_comm (P 3) (P 2), pdist_comm c d]; exact h23,
      by dsimp; rw [pdist_comm]; exact h12,
      h13, h02⟩
  by_cases hc0 : pdist c (0, 0) = 0
  · obtain rfl := pdist_zero_eq c hc0
    obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
      glued_zero_at_0 hL (d.1, -d.2) (a.1, -a.2) (b.1, -b.2) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
        (by rw [crossDist_reflect, pdist_reflect_zero, pdist_comm (0, 0) (d.1, -d.2), pdist_reflect_zero, pdist_comm b (0, 0), add_comm]; exact hbd)
    refine ⟨![P 2, P 3, P 0, P 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change pdist (P 2) (P 3) ≤ pdist a b
      have h' : pdist (a.1, -a.2) (b.1, -b.2) = pdist a b := by
        dsimp [pdist, sqdist]; rw [show (-a.2 - -b.2) ^ 2 = (a.2 - b.2) ^ 2 by ring]
      linarith
    · change pdist (P 3) (P 0) ≤ crossDist L (0, 0) b
      rw [crossDist_zero_right hL hb]
      have h30' : pdist (P 3) (P 0) ≤ pdist (b.1, -b.2) (0, 0) := by
        rw [@crossDist_zero_left L hL (b.1, -b.2) (by dsimp; linarith)] at h30; exact h30
      rw [pdist_reflect_zero, pdist_comm b (0, 0)] at h30'; exact h30'
    · change pdist (P 0) (P 1) ≤ pdist (0, 0) d
      rw [pdist_comm (0, 0) (d.1, -d.2), pdist_reflect_zero, pdist_comm d (0, 0)] at h01; exact h01
    · change pdist (P 1) (P 2) ≤ crossDist L d a
      rw [← crossDist_reflect L d a]; exact h12
    · change crossDist L (0, 0) a ≤ pdist (P 2) (P 0)
      rw [crossDist_zero_right hL ha]
      have h02' : pdist (a.1, -a.2) (0, 0) ≤ pdist (P 0) (P 2) := by
        rw [@crossDist_zero_left L hL (a.1, -a.2) (by dsimp; linarith)] at h02; exact h02
      rw [pdist_reflect_zero, pdist_comm a (0, 0)] at h02'; rw [pdist_comm (P 2) (P 0)]; exact h02'
    · change crossDist L d b ≤ pdist (P 3) (P 1)
      rw [← crossDist_reflect L d b, pdist_comm (P 3) (P 1)]; exact h13
  by_cases hd0 : pdist d (0, 0) = 0
  · obtain rfl := pdist_zero_eq d hd0
    obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
      glued_zero_at_0 hL (c.1, -c.2) (b.1, -b.2) (a.1, -a.2) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
        (by rw [crossDist_reflect, pdist_reflect_zero, pdist_comm (0, 0) (c.1, -c.2), pdist_reflect_zero, pdist_comm a (0, 0), add_comm]; exact hac)
    refine ⟨![P 3, P 2, P 1, P 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change pdist (P 3) (P 2) ≤ pdist a b
      have h' : pdist (b.1, -b.2) (a.1, -a.2) = pdist a b := by
        dsimp [pdist, sqdist]; rw [show (b.1 - a.1) ^ 2 + (-b.2 - -a.2) ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 by ring]
      rw [pdist_comm]; linarith
    · change pdist (P 2) (P 1) ≤ crossDist L c b
      rw [← crossDist_reflect L c b, pdist_comm]; exact h12
    · change pdist (P 1) (P 0) ≤ pdist c (0, 0)
      rw [pdist_comm (0, 0) (c.1, -c.2), pdist_reflect_zero] at h01
      rw [pdist_comm (P 1) (P 0)]; exact h01
    · change pdist (P 0) (P 3) ≤ crossDist L (0, 0) a
      rw [crossDist_zero_right hL ha]
      have h30' : pdist (P 3) (P 0) ≤ pdist (a.1, -a.2) (0, 0) := by
        rw [@crossDist_zero_left L hL (a.1, -a.2) (by dsimp; linarith)] at h30; exact h30
      rw [pdist_reflect_zero, pdist_comm a (0, 0)] at h30'; rw [pdist_comm (P 0) (P 3)]; exact h30'
    · change crossDist L c a ≤ pdist (P 3) (P 1)
      rw [← crossDist_reflect L c a, pdist_comm (P 3) (P 1)]; exact h13
    · change crossDist L (0, 0) b ≤ pdist (P 2) (P 0)
      rw [crossDist_zero_right hL hb]
      have h02' : pdist (b.1, -b.2) (0, 0) ≤ pdist (P 0) (P 2) := by
        rw [@crossDist_zero_left L hL (b.1, -b.2) (by dsimp; linarith)] at h02; exact h02
      rw [pdist_reflect_zero, pdist_comm b (0, 0)] at h02'; rw [pdist_comm (P 2) (P 0)]; exact h02'
  have ha_pos : 0 < pdist a (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm ha0)
  have hb_pos : 0 < pdist b (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hb0)
  have hc_pos : 0 < pdist c (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hc0)
  have hd_pos : 0 < pdist d (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hd0)
  by_cases hcos : (c.1 * d.1 + c.2 * d.2) * (pdist a (0, 0) * pdist b (0, 0)) ≤
      (a.1 * b.1 + a.2 * b.2) * (pdist c (0, 0) * pdist d (0, 0))
  · exact glued_zero_nondeg hL ha hb hc hd ha_pos hb_pos hac hbd hcos
  · push_neg at hcos
    have hac' : crossDist L (a.1, -a.2) (c.1, -c.2) = pdist (a.1, -a.2) (0, 0) + pdist (0, 0) (c.1, -c.2) := by
      rw [crossDist_reflect, pdist_reflect_zero, pdist_comm (0, 0) (c.1, -c.2), pdist_reflect_zero, pdist_comm a (0, 0), add_comm]; exact hac
    have hbd' : crossDist L (b.1, -b.2) (d.1, -d.2) = pdist (b.1, -b.2) (0, 0) + pdist (0, 0) (d.1, -d.2) := by
      rw [crossDist_reflect, pdist_reflect_zero, pdist_comm (0, 0) (d.1, -d.2), pdist_reflect_zero, pdist_comm b (0, 0), add_comm]; exact hbd
    have hcos' : ((a.1 * b.1 + (-a.2) * (-b.2)) * (pdist (c.1, -c.2) (0, 0) * pdist (d.1, -d.2) (0, 0))) ≤
        ((c.1 * d.1 + (-c.2) * (-d.2)) * (pdist (a.1, -a.2) (0, 0) * pdist (b.1, -b.2) (0, 0))) := by
      rw [pdist_reflect_zero, pdist_reflect_zero, pdist_reflect_zero, pdist_reflect_zero]
      linarith [show (-a.2) * (-b.2) = a.2 * b.2 by ring, show (-c.2) * (-d.2) = c.2 * d.2 by ring]
    obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
      glued_zero_nondeg hL (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
        (by rw [pdist_reflect_zero]; exact hc_pos) (by rw [pdist_reflect_zero]; exact hd_pos) hac' hbd' hcos'
    refine ⟨![P 2, P 3, P 0, P 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change pdist (P 2) (P 3) ≤ pdist a b
      have h' : pdist (a.1, -a.2) (b.1, -b.2) = pdist a b := by
        dsimp [pdist, sqdist]; rw [show (-a.2 - -b.2) ^ 2 = (a.2 - b.2) ^ 2 by ring]
      linarith
    · change pdist (P 3) (P 0) ≤ crossDist L c b
      rw [← crossDist_reflect L c b]; exact h30
    · change pdist (P 0) (P 1) ≤ pdist c d
      have h' : pdist (c.1, -c.2) (d.1, -d.2) = pdist c d := by
        dsimp [pdist, sqdist]; rw [show (-c.2 - -d.2) ^ 2 = (c.2 - d.2) ^ 2 by ring]
      linarith
    · change pdist (P 1) (P 2) ≤ crossDist L d a
      rw [← crossDist_reflect L d a]; exact h12
    · change crossDist L c a ≤ pdist (P 2) (P 0)
      rw [← crossDist_reflect L c a, pdist_comm (P 2) (P 0)]; exact h02
    · change crossDist L d b ≤ pdist (P 3) (P 1)
      rw [← crossDist_reflect L d b, pdist_comm (P 3) (P 1)]; exact h13

private lemma x_sum_le_zero_of_cross_le {a c : ℝ × ℝ} (ha : 0 ≤ a.2) (hc : c.2 ≤ 0)
    (hac : a.2 * c.1 - c.2 * a.1 ≤ 0) (hne : 0 < a.2 ∨ c.2 < 0 ∨ a.1 ≤ 0 ∨ c.1 ≤ 0) :
    a.1 * pdist c (0, 0) + c.1 * pdist a (0, 0) ≤ 0 := by
  let u : ℝ × ℝ := (-c.1, -c.2)
  have hu2 : 0 ≤ u.2 := by dsimp [u]; linarith
  have hcross : u.2 * a.1 ≤ a.2 * u.1 := by dsimp [u]; linarith
  have hcu : pdist c (0, 0) = pdist u (0, 0) := by
    dsimp [pdist, sqdist, u]; rw [show (-c.1 - 0) ^ 2 + (-c.2 - 0) ^ 2 = (c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 by ring]
  rw [hcu]; have h_c1 : c.1 = -u.1 := by dsimp [u]; ring
  rw [h_c1]
  have hgoal : a.1 * pdist u (0, 0) ≤ u.1 * pdist a (0, 0) := by
    by_cases hu0 : u.1 = 0 ∧ u.2 = 0
    · have hu_p : pdist u (0, 0) = 0 := by
        dsimp [pdist, sqdist]; rw [hu0.1, hu0.2]; simp
      rw [hu_p, hu0.1, mul_zero, zero_mul]
    rcases le_or_gt a.1 0 with ha1 | ha1 <;> rcases le_or_gt u.1 0 with hu1 | hu1
    · have hsq : (u.1 * pdist a (0, 0)) ^ 2 ≤ (a.1 * pdist u (0, 0)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_pdist, sq_pdist]; dsimp [sqdist]
        have hid : (a.1 ^ 2 * ((u.1 - 0) ^ 2 + (u.2 - 0) ^ 2)) - (u.1 ^ 2 * ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2)) =
            (a.1 * u.2 - a.2 * u.1) * (a.1 * u.2 + a.2 * u.1) := by ring
        have h1 : a.1 * u.2 - a.2 * u.1 ≤ 0 := by linarith
        have h2 : a.1 * u.2 + a.2 * u.1 ≤ 0 := add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha1 hu2) (mul_nonpos_of_nonneg_of_nonpos ha hu1)
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
      have h1 : 0 ≤ -a.1 * pdist u (0, 0) := mul_nonneg (by linarith) (pdist_nonneg _ _)
      have h2 : 0 ≤ -u.1 * pdist a (0, 0) := mul_nonneg (by linarith) (pdist_nonneg _ _)
      nlinarith
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha1 (pdist_nonneg _ _))
        (mul_nonneg (le_of_lt hu1) (pdist_nonneg _ _))
    · exfalso
      rcases eq_or_lt_of_le ha with ha2 | ha2
      · rcases eq_or_lt_of_le hu2 with hu20 | hu2_pos
        · rcases hne with h | h | h | h
          · linarith
          · dsimp [u] at hu20; linarith
          · linarith
          · dsimp [u] at hu1 hu20; have : u.1 = 0 := by linarith
            exact absurd ⟨this, hu20.symm⟩ hu0
        · dsimp [u] at hcross; rw [← ha2, zero_mul] at hcross
          have : 0 < u.2 * a.1 := mul_pos hu2_pos ha1
          dsimp [u] at this; nlinarith
      · have : 0 < u.2 * a.1 := by
          rcases eq_or_lt_of_le hu2 with hu20 | hu2_pos
          · rw [← hu20, zero_mul] at hcross; nlinarith [mul_neg_of_pos_of_neg ha2 (lt_of_le_of_ne hu1 (fun h => hu0 ⟨h, hu20.symm⟩))]
          · exact mul_pos hu2_pos ha1
        have : a.2 * u.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hu1
        dsimp [u] at *; nlinarith
    · have hsq : (a.1 * pdist u (0, 0)) ^ 2 ≤ (u.1 * pdist a (0, 0)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_pdist, sq_pdist]; dsimp [sqdist]
        have hid : (u.1 ^ 2 * ((a.1 - 0) ^ 2 + (a.2 - 0) ^ 2)) - (a.1 ^ 2 * ((u.1 - 0) ^ 2 + (u.2 - 0) ^ 2)) =
            (a.2 * u.1 - a.1 * u.2) * (a.2 * u.1 + a.1 * u.2) := by ring
        have h1 : 0 ≤ a.2 * u.1 - a.1 * u.2 := by linarith
        have h2 : 0 ≤ a.2 * u.1 + a.1 * u.2 := by nlinarith
        nlinarith [mul_nonneg h1 h2]
      nlinarith [mul_nonneg (le_of_lt ha1) (pdist_nonneg u (0, 0)), mul_nonneg (le_of_lt hu1) (pdist_nonneg a (0, 0))]
  linarith

private lemma crossDist_translate_x (L : ℝ) (u v : ℝ × ℝ) :
    crossDist L (L - u.1, u.2) (L - v.1, v.2) = crossDist L u v := by
  dsimp [crossDist, pdist, sqdist]
  have h2 : v.2 * (L - u.1) - u.2 * (L - v.1) = L * (v.2 - u.2) - (v.2 * u.1 - u.2 * v.1) := by ring
  rw [h2]
  have hiff : ((0 < v.2 - u.2 ∧ 0 ≤ L * (v.2 - u.2) - (v.2 * u.1 - u.2 * v.1) ∧
      L * (v.2 - u.2) - (v.2 * u.1 - u.2 * v.1) ≤ L * (v.2 - u.2)) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max (L - u.1) (L - v.1) ∧ min (L - u.1) (L - v.1) ≤ L)) ↔
      ((0 < v.2 - u.2 ∧ 0 ≤ v.2 * u.1 - u.2 * v.1 ∧ v.2 * u.1 - u.2 * v.1 ≤ L * (v.2 - u.2)) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max u.1 v.1 ∧ min u.1 v.1 ≤ L)) := by
    have hmax : max (L - u.1) (L - v.1) = L - min u.1 v.1 := by
      rcases le_total u.1 v.1 with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]
      · rw [max_eq_right (by linarith), min_eq_right h]
    have hmin : min (L - u.1) (L - v.1) = L - max u.1 v.1 := by
      rcases le_total u.1 v.1 with h | h
      · rw [min_eq_right (by linarith), max_eq_right h]
      · rw [min_eq_left (by linarith), max_eq_left h]
    rw [hmax, hmin]
    constructor <;> rintro (⟨h1', h2', h3'⟩ | ⟨h1', h2', h3', h4'⟩)
    · exact Or.inl ⟨h1', by linarith, by linarith⟩
    · exact Or.inr ⟨h1', h2', by linarith, by linarith⟩
    · exact Or.inl ⟨h1', by linarith, by linarith⟩
    · exact Or.inr ⟨h1', h2', by linarith, by linarith⟩
  by_cases ha : ((0 < v.2 - u.2 ∧ 0 ≤ L * (v.2 - u.2) - (v.2 * u.1 - u.2 * v.1) ∧
      L * (v.2 - u.2) - (v.2 * u.1 - u.2 * v.1) ≤ L * (v.2 - u.2)) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ 0 ≤ max (L - u.1) (L - v.1) ∧ min (L - u.1) (L - v.1) ≤ L))
  · rw [if_pos ha, if_pos (hiff.mp ha)]
    rw [show (L - u.1 - (L - v.1)) ^ 2 + (u.2 - v.2) ^ 2 = (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 by ring]
  · rw [if_neg ha, if_neg (mt hiff.mpr ha)]
    rw [show (L - u.1 - 0) ^ 2 + (u.2 - 0) ^ 2 = (u.1 - L) ^ 2 + (u.2 - 0) ^ 2 by ring,
      show (0 - (L - v.1)) ^ 2 + (0 - v.2) ^ 2 = (L - v.1) ^ 2 + (0 - v.2) ^ 2 by ring,
      show (L - u.1 - L) ^ 2 + (u.2 - 0) ^ 2 = (u.1 - 0) ^ 2 + (u.2 - 0) ^ 2 by ring,
      show (L - (L - v.1)) ^ 2 + (0 - v.2) ^ 2 = (0 - v.1) ^ 2 + (0 - v.2) ^ 2 by ring,
      min_comm]

private lemma pdist_opp_ray_le_crossDist_L {L : ℝ} (hL : 0 ≤ L) {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0)
    (haL : 0 < pdist a (L, 0))
    (hac : crossDist L c a = pdist c (L, 0) + pdist (L, 0) a) :
    let s := pdist c (L, 0) / pdist a (L, 0)
    pdist b (L - s * (a.1 - L), -s * a.2) ≤ crossDist L c b := by
  intro s
  have h1 := pdist_opp_ray_le_crossDist hL (a := (L - a.1, a.2)) (b := (L - b.1, b.2)) (c := (L - c.1, c.2))
    ha hb hc (by dsimp [pdist, sqdist] at haL ⊢; rw [show (L - a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 = (a.1 - L) ^ 2 + (a.2 - 0) ^ 2 by ring]; exact haL)
    (by rw [crossDist_translate_x]; dsimp [pdist, sqdist] at hac ⊢; rw [show (L - c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 = (c.1 - L) ^ 2 + (c.2 - 0) ^ 2 by ring, show (0 - (L - a.1)) ^ 2 + (0 - a.2) ^ 2 = (L - a.1) ^ 2 + (0 - a.2) ^ 2 by ring]; exact hac)
  rw [crossDist_translate_x] at h1
  have hp1 : pdist (L - c.1, c.2) (0, 0) = pdist c (L, 0) := by
    dsimp [pdist, sqdist]; rw [show (L - c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 = (c.1 - L) ^ 2 + (c.2 - 0) ^ 2 by ring]
  have hp2 : pdist (L - a.1, a.2) (0, 0) = pdist a (L, 0) := by
    dsimp [pdist, sqdist]; rw [show (L - a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 = (a.1 - L) ^ 2 + (a.2 - 0) ^ 2 by ring]
  have hp3 : pdist (L - b.1, b.2) (-(pdist (L - c.1, c.2) (0, 0) / pdist (L - a.1, a.2) (0, 0)) * (L - a.1),
      -(pdist (L - c.1, c.2) (0, 0) / pdist (L - a.1, a.2) (0, 0)) * a.2) =
      pdist b (L - s * (a.1 - L), -s * a.2) := by
    rw [hp1, hp2]; dsimp [s, pdist, sqdist]
    rw [show (L - b.1 - -(Real.sqrt ((c.1 - L) ^ 2 + (c.2 - 0) ^ 2) / Real.sqrt ((a.1 - L) ^ 2 + (a.2 - 0) ^ 2)) * (L - a.1)) ^ 2 +
        (b.2 - -(Real.sqrt ((c.1 - L) ^ 2 + (c.2 - 0) ^ 2) / Real.sqrt ((a.1 - L) ^ 2 + (a.2 - 0) ^ 2)) * a.2) ^ 2 =
        (b.1 - (L - Real.sqrt ((c.1 - L) ^ 2 + (c.2 - 0) ^ 2) / Real.sqrt ((a.1 - L) ^ 2 + (a.2 - 0) ^ 2) * (a.1 - L))) ^ 2 +
        (b.2 - -(Real.sqrt ((c.1 - L) ^ 2 + (c.2 - 0) ^ 2) / Real.sqrt ((a.1 - L) ^ 2 + (a.2 - 0) ^ 2)) * a.2) ^ 2 by ring]
  exact le_trans (le_of_eq hp3.symm) h1

set_option maxHeartbeats 400000 in
private lemma glued_zero_L_case_a0 {L : ℝ} (hL : 0 ≤ L) (b' c' d' : ℝ × ℝ)
    (hb' : 0 ≤ b'.2) (hc' : c'.2 ≤ 0) (hd' : d'.2 ≤ 0)
    (hbd' : crossDist L d' b' = pdist d' (L, 0) + pdist (L, 0) b')
    (hx_bd' : 0 ≤ (b'.1 - L) * pdist d' (L, 0) + (d'.1 - L) * pdist b' (L, 0)) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist (0, 0) b' ∧ pdist (P 1) (P 2) ≤ crossDist L c' b' ∧
      pdist (P 2) (P 3) ≤ pdist c' d' ∧ pdist (P 3) (P 0) ≤ crossDist L d' (0, 0) ∧
      crossDist L c' (0, 0) ≤ pdist (P 0) (P 2) ∧ crossDist L d' b' ≤ pdist (P 1) (P 3) := by
  have pdist_L_eq : ∀ x : ℝ × ℝ, pdist x (L, 0) = 0 → x = (L, 0) := fun x hx => by
    have hsq : sqdist x (L, 0) = 0 := by rw [← sq_pdist, hx, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    exact Prod.ext (by nlinarith [sq_nonneg (x.1 - L), sq_nonneg x.2]) (by nlinarith [sq_nonneg (x.1 - L), sq_nonneg x.2])
  by_cases hdL : pdist d' (L, 0) = 0
  · obtain rfl := pdist_L_eq d' hdL
    refine ⟨![(0, 0), b', c', (L, 0)], le_rfl, by rw [pdist_comm]; exact pdist_le_crossDist hL hc' hb', le_rfl,
      by dsimp; exact pdist_le_crossDist hL le_rfl le_rfl, ?_, ?_⟩
    · dsimp; rw [crossDist_zero_left hL hc', pdist_comm]
    · dsimp; rw [hbd', pdist_self, zero_add, pdist_comm]
  · have hdL_pos : 0 < pdist d' (L, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hdL)
    let t := pdist b' (L, 0) / pdist d' (L, 0)
    let b1 : ℝ × ℝ := (L - t * (d'.1 - L), -t * d'.2)
    have hb1_0 : pdist (0, 0) b1 ≤ pdist (0, 0) b' := by
      have hsq : pdist (0, 0) b1 ^ 2 ≤ pdist (0, 0) b' ^ 2 := by
        rw [sq_pdist, sq_pdist]
        have hdL_sq : pdist d' (L, 0) ^ 2 = (d'.1 - L) ^ 2 + d'.2 ^ 2 := by rw [sq_pdist]; dsimp [sqdist]; ring
        have hbL_sq : pdist b' (L, 0) ^ 2 = (b'.1 - L) ^ 2 + b'.2 ^ 2 := by rw [sq_pdist]; dsimp [sqdist]; ring
        have hd' : pdist d' (L, 0) ≠ 0 := ne_of_gt hdL_pos
        have ht_sq : t ^ 2 * ((d'.1 - L) ^ 2 + d'.2 ^ 2) = pdist b' (L, 0) ^ 2 := by
          rw [← hdL_sq]; dsimp [t]; field_simp
        have h1 : sqdist (0, 0) b1 = L ^ 2 + pdist b' (L, 0) ^ 2 - 2 * L * (t * (d'.1 - L)) := by
          dsimp [sqdist, b1]
          have hring : (0 - (L - t * (d'.1 - L))) ^ 2 + (0 - -t * d'.2) ^ 2 =
              L ^ 2 + t ^ 2 * ((d'.1 - L) ^ 2 + d'.2 ^ 2) - 2 * L * (t * (d'.1 - L)) := by ring
          rw [hring, ht_sq]
        have h2 : sqdist (0, 0) b' = L ^ 2 + pdist b' (L, 0) ^ 2 + 2 * L * (b'.1 - L) := by
          dsimp [sqdist]; nlinarith [hbL_sq]
        have h3 : -(t * (d'.1 - L)) ≤ b'.1 - L := by
          dsimp [t]; rw [← mul_neg, div_mul_eq_mul_div, div_le_iff₀ hdL_pos]; linarith
        rw [h1, h2]
        nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * L)]
      rw [← Real.sqrt_sq (pdist_nonneg (0, 0) b1), ← Real.sqrt_sq (pdist_nonneg (0, 0) b')]
      exact Real.sqrt_le_sqrt hsq
    have hb1_c : pdist b1 c' ≤ crossDist L c' b' := by
      have hbd'' : crossDist L (b'.1, -b'.2) (d'.1, -d'.2) = pdist (b'.1, -b'.2) (L, 0) + pdist (L, 0) (d'.1, -d'.2) := by
        rw [crossDist_reflect]; dsimp [pdist, sqdist] at hbd' ⊢
        rw [show (b'.1 - L) ^ 2 + (-b'.2 - 0) ^ 2 = (L - b'.1) ^ 2 + (0 - b'.2) ^ 2 by ring,
          show (L - d'.1) ^ 2 + (0 - -d'.2) ^ 2 = (d'.1 - L) ^ 2 + (d'.2 - 0) ^ 2 by ring, add_comm]; exact hbd'
      have h' := pdist_opp_ray_le_crossDist_L hL (a := (d'.1, -d'.2)) (b := (c'.1, -c'.2)) (c := (b'.1, -b'.2))
        (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
        (by dsimp [pdist, sqdist] at hdL_pos ⊢; rw [show (d'.1 - L) ^ 2 + (-d'.2 - 0) ^ 2 = (d'.1 - L) ^ 2 + (d'.2 - 0) ^ 2 by ring]; exact hdL_pos) hbd''
      rw [crossDist_reflect] at h'
      have h_eq : pdist b1 c' = pdist (c'.1, -c'.2) (L - pdist (b'.1, -b'.2) (L, 0) / pdist (d'.1, -d'.2) (L, 0) * ((d'.1, -d'.2).1 - L),
          -(pdist (b'.1, -b'.2) (L, 0) / pdist (d'.1, -d'.2) (L, 0)) * (d'.1, -d'.2).2) := by
        dsimp [b1, t, pdist, sqdist]
        rw [show (b'.1 - L) ^ 2 + (b'.2 - 0) ^ 2 = (b'.1 - L) ^ 2 + (-b'.2 - 0) ^ 2 by ring,
          show (d'.1 - L) ^ 2 + (d'.2 - 0) ^ 2 = (d'.1 - L) ^ 2 + (-d'.2 - 0) ^ 2 by ring]
        congr 1; ring
      exact le_trans (le_of_eq h_eq) h'
    have hb1_d : crossDist L d' b' ≤ pdist b1 d' := by
      rw [hbd', pdist_comm b1 d']
      have hdL_sq : (d'.1 - L) ^ 2 + d'.2 ^ 2 = pdist d' (L, 0) ^ 2 := by rw [sq_pdist]; dsimp [sqdist]; ring
      have h1 : pdist d' b1 = pdist d' (L, 0) + pdist (L, 0) b' := by
        have h_ring : (d'.1 - (L - t * (d'.1 - L))) ^ 2 + (d'.2 - -t * d'.2) ^ 2 =
            (1 + t) ^ 2 * ((d'.1 - L) ^ 2 + d'.2 ^ 2) := by ring
        have hd' : Real.sqrt ((d'.1 - L) ^ 2 + d'.2 ^ 2) ≠ 0 := by
          dsimp [pdist, sqdist] at hdL_pos; simp only [sub_zero] at hdL_pos; exact ne_of_gt hdL_pos
        rw [pdist_comm (L, 0) b']
        dsimp [pdist, sqdist, b1]
        rw [h_ring, hdL_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (add_nonneg zero_le_one (div_nonneg (pdist_nonneg _ _) (le_of_lt hdL_pos))),
          Real.sqrt_sq (le_of_lt hdL_pos)]
        dsimp [t, pdist, sqdist]; simp only [sub_zero]; field_simp
      exact le_of_eq h1.symm
    exact ⟨![(0, 0), b1, c', d'], hb1_0, hb1_c, le_rfl, pdist_le_crossDist hL hd' le_rfl,
      by rw [crossDist_zero_left hL hc', pdist_comm]; exact le_rfl, hb1_d⟩

set_option maxHeartbeats 400000 in
private lemma glued_zero_L_nondeg {L : ℝ} (hL : 0 ≤ L) (a b c d : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0)
    (ha_pos : 0 < pdist a (0, 0)) (hc_pos : 0 < pdist c (0, 0))
    (hb_pos : 0 < pdist b (L, 0)) (hd_pos : 0 < pdist d (L, 0))
    (hac : crossDist L c a = pdist c (0, 0) + pdist (0, 0) a)
    (hbd : crossDist L d b = pdist d (L, 0) + pdist (L, 0) b)
    (hx_ac : a.1 * pdist c (0, 0) + c.1 * pdist a (0, 0) ≤ 0)
    (hx_bd : 0 ≤ (b.1 - L) * pdist d (L, 0) + (d.1 - L) * pdist b (L, 0)) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist a b ∧ pdist (P 1) (P 2) ≤ crossDist L c b ∧
      pdist (P 2) (P 3) ≤ pdist c d ∧ pdist (P 3) (P 0) ≤ crossDist L d a ∧
      crossDist L c a ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  let ra := pdist a (0, 0); let rc := pdist c (0, 0)
  let rb := pdist b (L, 0); let rd := pdist d (L, 0)
  let c1 : ℝ × ℝ := (-(rc / ra) * a.1, -(rc / ra) * a.2)
  let d1 : ℝ × ℝ := (L - (rd / rb) * (b.1 - L), -(rd / rb) * b.2)
  let a1 : ℝ × ℝ := (-(ra / rc) * c.1, -(ra / rc) * c.2)
  let b1 : ℝ × ℝ := (L - (rb / rd) * (d.1 - L), -(rb / rd) * d.2)
  have ha_sq : ra ^ 2 = a.1 ^ 2 + a.2 ^ 2 := by dsimp [ra]; rw [sq_pdist]; dsimp [sqdist]; ring
  have hc_sq : rc ^ 2 = c.1 ^ 2 + c.2 ^ 2 := by dsimp [rc]; rw [sq_pdist]; dsimp [sqdist]; ring
  have hb_sq : rb ^ 2 = (b.1 - L) ^ 2 + b.2 ^ 2 := by dsimp [rb]; rw [sq_pdist]; dsimp [sqdist]; ring
  have hd_sq : rd ^ 2 = (d.1 - L) ^ 2 + d.2 ^ 2 := by dsimp [rd]; rw [sq_pdist]; dsimp [sqdist]; ring
  have h_sum_le : rc * rd * (sqdist a1 b1 - sqdist a b) + ra * rb * (sqdist c1 d1 - sqdist c d) ≤ 0 := by
    have ha' : ra ≠ 0 := ne_of_gt ha_pos
    have hb' : rb ≠ 0 := ne_of_gt hb_pos
    have hc' : rc ≠ 0 := ne_of_gt hc_pos
    have hd' : rd ≠ 0 := ne_of_gt hd_pos
    have h_id : rc * rd * (sqdist a1 b1 - sqdist a b) + ra * rb * (sqdist c1 d1 - sqdist c d) =
        2 * L * ((a.1 * rc + c.1 * ra) * (rb + rd) - ((b.1 - L) * rd + (d.1 - L) * rb) * (ra + rc)) := by
      dsimp [sqdist, a1, b1, c1, d1]
      field_simp; ring_nf
      rw [show a.2 ^ 2 = ra ^ 2 - a.1 ^ 2 by linarith [ha_sq],
        show b.2 ^ 2 = rb ^ 2 - (b.1 - L) ^ 2 by linarith [hb_sq],
        show c.2 ^ 2 = rc ^ 2 - c.1 ^ 2 by linarith [hc_sq],
        show d.2 ^ 2 = rd ^ 2 - (d.1 - L) ^ 2 by linarith [hd_sq]]
      ring
    rw [h_id]
    have h1 : a.1 * rc + c.1 * ra ≤ 0 := hx_ac
    have h2 : 0 ≤ (b.1 - L) * rd + (d.1 - L) * rb := hx_bd
    have h3 : 0 ≤ rb + rd := add_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _)
    have h4 : 0 ≤ ra + rc := add_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h3, mul_nonneg h2 h4]
  by_cases hcd_ok : sqdist c1 d1 ≤ sqdist c d
  · have h_cd : pdist c1 d1 ≤ pdist c d := by
      rw [← Real.sqrt_sq (pdist_nonneg c1 d1), ← Real.sqrt_sq (pdist_nonneg c d), sq_pdist, sq_pdist]
      exact Real.sqrt_le_sqrt hcd_ok
    have h_ad1 : pdist a d1 ≤ crossDist L d a :=
      pdist_opp_ray_le_crossDist_L hL (a := b) (b := a) (c := d) hb ha hd hb_pos hbd
    have h_bd1 : crossDist L d b ≤ pdist b d1 := by
      rw [hbd]; dsimp [d1]
      have h_sq : sqdist b d1 = (1 + rd / rb) ^ 2 * ((b.1 - L) ^ 2 + b.2 ^ 2) := by
        dsimp [sqdist]; ring
      dsimp [pdist]
      rw [h_sq, ← hb_sq, Real.sqrt_mul (sq_nonneg (1 + rd / rb)),
        Real.sqrt_sq (add_nonneg zero_le_one (div_nonneg (pdist_nonneg d (L, 0)) (le_of_lt hb_pos)) : 0 ≤ 1 + rd / rb),
        Real.sqrt_sq (le_of_lt hb_pos : 0 ≤ rb)]
      have hb' : rb ≠ 0 := ne_of_gt hb_pos
      have : (1 + rd / rb) * rb = rd + rb := by field_simp; ring
      rw [this]; dsimp [rd, rb]; rw [pdist_comm b (L, 0)]; exact le_rfl
    exact ⟨![a, b, c1, d1], le_rfl, by simpa [c1, rc, ra, neg_mul] using pdist_opp_ray_le_crossDist hL ha hb hc ha_pos hac, h_cd, by rw [pdist_comm]; exact h_ad1,
      by rw [hac]; exact le_of_eq (pdist_opp_ray_self a c ha_pos).symm, h_bd1⟩
  · push_neg at hcd_ok
    have hab_ok : sqdist a1 b1 ≤ sqdist a b := by
      have h1 : 0 < ra * rb * (sqdist c1 d1 - sqdist c d) := mul_pos (mul_pos ha_pos hb_pos) (by linarith)
      have h2 : rc * rd * (sqdist a1 b1 - sqdist a b) < 0 := by linarith
      nlinarith [mul_pos hc_pos hd_pos]
    have h_ab : pdist a1 b1 ≤ pdist a b := by
      rw [← Real.sqrt_sq (pdist_nonneg a1 b1), ← Real.sqrt_sq (pdist_nonneg a b), sq_pdist, sq_pdist]
      exact Real.sqrt_le_sqrt hab_ok
    have h_cb1 : pdist b1 c ≤ crossDist L c b := by
      have hbd_r : crossDist L (b.1, -b.2) (d.1, -d.2) = pdist (b.1, -b.2) (L, 0) + pdist (L, 0) (d.1, -d.2) := by
        rw [crossDist_reflect]; dsimp [pdist, sqdist] at hbd ⊢
        rw [show (b.1 - L) ^ 2 + (-b.2 - 0) ^ 2 = (L - b.1) ^ 2 + (0 - b.2) ^ 2 by ring,
          show (L - d.1) ^ 2 + (0 - -d.2) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring, add_comm]; exact hbd
      have h' := pdist_opp_ray_le_crossDist_L hL (a := (d.1, -d.2)) (b := (c.1, -c.2)) (c := (b.1, -b.2))
        (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
        (by dsimp [pdist, sqdist] at hd_pos ⊢; rw [show (d.1 - L) ^ 2 + (-d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring]; exact hd_pos) hbd_r
      rw [crossDist_reflect] at h'
      have h_eq : pdist b1 c = pdist (c.1, -c.2) (L - pdist (b.1, -b.2) (L, 0) / pdist (d.1, -d.2) (L, 0) * ((d.1, -d.2).1 - L),
          -(pdist (b.1, -b.2) (L, 0) / pdist (d.1, -d.2) (L, 0)) * (d.1, -d.2).2) := by
        dsimp [b1, rb, rd, pdist, sqdist]
        rw [show (b.1 - L) ^ 2 + (b.2 - 0) ^ 2 = (b.1 - L) ^ 2 + (-b.2 - 0) ^ 2 by ring,
          show (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (-d.2 - 0) ^ 2 by ring]
        congr 1; ring
      exact le_trans (le_of_eq h_eq) h'
    have h_da1 : pdist d a1 ≤ crossDist L d a := by
      have hac_r : crossDist L (a.1, -a.2) (c.1, -c.2) = pdist (a.1, -a.2) (0, 0) + pdist (0, 0) (c.1, -c.2) := by
        rw [crossDist_reflect, pdist_reflect_zero, pdist_comm (0, 0) (c.1, -c.2), pdist_reflect_zero, pdist_comm a (0, 0), add_comm]; exact hac
      have h' := pdist_opp_ray_le_crossDist hL (a := (c.1, -c.2)) (b := (d.1, -d.2)) (c := (a.1, -a.2))
        (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) (by rw [pdist_reflect_zero]; exact hc_pos) hac_r
      rw [crossDist_reflect, pdist_reflect_zero, pdist_reflect_zero] at h'
      have h_eq : pdist d a1 = pdist (d.1, -d.2) (-(pdist a (0, 0) / pdist c (0, 0)) * c.1,
          -(pdist a (0, 0) / pdist c (0, 0)) * (-c.2)) := by
        dsimp [a1, ra, rc, pdist, sqdist]
        congr 1; ring
      exact le_trans (le_of_eq h_eq) h'
    have h_ca1 : crossDist L c a ≤ pdist a1 c := by
      rw [hac, pdist_comm a1 c]; exact le_of_eq (by rw [pdist_opp_ray_self c a hc_pos, pdist_comm (0, 0) a, pdist_comm (0, 0) c, add_comm])
    have h_db1 : crossDist L d b ≤ pdist b1 d := by
      rw [hbd, pdist_comm b1 d]; dsimp [b1]
      have h_sq : sqdist d b1 = (1 + rb / rd) ^ 2 * ((d.1 - L) ^ 2 + d.2 ^ 2) := by
        dsimp [sqdist]; ring
      dsimp [pdist]
      rw [h_sq, ← hd_sq, Real.sqrt_mul (sq_nonneg (1 + rb / rd)),
        Real.sqrt_sq (add_nonneg zero_le_one (div_nonneg (pdist_nonneg b (L, 0)) (le_of_lt hd_pos)) : 0 ≤ 1 + rb / rd),
        Real.sqrt_sq (le_of_lt hd_pos : 0 ≤ rd)]
      have hd' : rd ≠ 0 := ne_of_gt hd_pos
      have : (1 + rb / rd) * rd = rb + rd := by field_simp; ring
      rw [this]; dsimp [rb, rd, pdist, sqdist]
      rw [show (L - b.1) ^ 2 + (0 - b.2) ^ 2 = (b.1 - L) ^ 2 + (b.2 - 0) ^ 2 by ring, add_comm]
    exact ⟨![a1, b1, c, d], h_ab, h_cb1, le_rfl, h_da1, h_ca1, h_db1⟩

private lemma glued_case_2_2_zero_L {L : ℝ} (hL : 0 ≤ L) (a b c d : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0)
    (hac : crossDist L c a = pdist c (0, 0) + pdist (0, 0) a)
    (hbd : crossDist L d b = pdist d (L, 0) + pdist (L, 0) b) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist a b ∧ pdist (P 1) (P 2) ≤ crossDist L c b ∧
      pdist (P 2) (P 3) ≤ pdist c d ∧ pdist (P 3) (P 0) ≤ crossDist L d a ∧
      crossDist L c a ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  rcases eq_or_lt_of_le hL with hL0 | hL_pos
  · rw [← hL0] at hbd ⊢
    exact glued_case_2_2_same_zero le_rfl a b c d ha hb hc hd (by rw [← hL0] at hac; exact hac) hbd
  have pdist_zero_eq : ∀ x : ℝ × ℝ, pdist x (0, 0) = 0 → x = (0, 0) := fun x hx => by
    have hsq : sqdist x (0, 0) = 0 := by rw [← sq_pdist, hx, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    exact Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
  have pdist_L_eq : ∀ x : ℝ × ℝ, pdist x (L, 0) = 0 → x = (L, 0) := fun x hx => by
    have hsq : sqdist x (L, 0) = 0 := by rw [← sq_pdist, hx, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    exact Prod.ext (by nlinarith [sq_nonneg (x.1 - L), sq_nonneg x.2]) (by nlinarith [sq_nonneg (x.1 - L), sq_nonneg x.2])
  have h_ac_cross : a.2 * c.1 - c.2 * a.1 ≤ 0 := by
    by_contra hgt; push_neg at hgt
    have hpos : 0 < a.2 - c.2 := by
      by_contra hle; push_neg at hle
      have : a.2 = 0 := le_antisymm (by linarith) ha
      have : c.2 = 0 := le_antisymm hc (by linarith)
      rw [‹a.2 = 0›, ‹c.2 = 0›] at hgt; linarith
    have hlt_p : pdist c a < pdist c (0, 0) + pdist (0, 0) a := pdist_lt_sum_of_cross_ne (ne_of_gt hgt)
    by_cases hL' : a.2 * c.1 - c.2 * a.1 ≤ L * (a.2 - c.2)
    · have h1 : crossDist L c a = pdist c a := by dsimp [crossDist]; rw [if_pos (Or.inl ⟨hpos, le_of_lt hgt, hL'⟩)]
      linarith
    · push_neg at hL'
      rcases eq_or_lt_of_le ha with ha2_0 | ha2_pos
      · rw [← ha2_0, zero_mul, zero_sub, zero_sub] at hL'
        have hc0_neg : c.2 < 0 := by linarith
        have hLa : L < a.1 := by nlinarith
        have ha1_pos : 0 < a.1 := lt_trans hL_pos hLa
        have hpaL : pdist (L, 0) a = pdist (0, 0) a - L := by
          dsimp [pdist, sqdist]; rw [← ha2_0]
          simp only [zero_sub, neg_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos ha1_pos]
          exact (abs_of_neg (by linarith : L - a.1 < 0)).trans (by ring)
        have hpcL : pdist c (L, 0) < pdist c (0, 0) + L := by
          have hsq : pdist c (L, 0) ^ 2 < (pdist c (0, 0) + L) ^ 2 := by
            rw [add_sq, sq_pdist, sq_pdist]; dsimp [sqdist]
            have hlt_L : -L * c.1 < L * pdist c (0, 0) := by
              have h1 : |c.1| < pdist c (0, 0) := by
                rw [← Real.sqrt_sq_eq_abs]; dsimp [pdist, sqdist]; apply Real.sqrt_lt_sqrt (sq_nonneg _)
                have : 0 < (c.2 - 0) ^ 2 := sq_pos_of_ne_zero (by linarith : c.2 - 0 ≠ 0)
                linarith [show (c.1 - 0) ^ 2 = c.1 ^ 2 by ring]
              nlinarith [neg_le_abs c.1]
            nlinarith
          nlinarith [pdist_nonneg c (L, 0), pdist_nonneg c (0, 0)]
        have hle := crossDist_le_via hL hc ha (le_of_lt hL_pos) le_rfl
        linarith
      · have h1 := crossDist_lt_sum_of_pos_cross hL_pos hc ha2_pos hL' hlt_p
        linarith
  have h_bd_cross : (b.1 - L) * d.2 - (d.1 - L) * b.2 ≤ 0 := by
    have hbd' : crossDist L (L - d.1, d.2) (L - b.1, b.2) = pdist (L - d.1, d.2) (0, 0) + pdist (0, 0) (L - b.1, b.2) := by
      rw [crossDist_translate_x]; dsimp [pdist, sqdist] at hbd ⊢
      rw [show (L - d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring,
        show (0 - (L - b.1)) ^ 2 + (0 - b.2) ^ 2 = (L - b.1) ^ 2 + (0 - b.2) ^ 2 by ring]
      exact hbd
    have hcross' : (L - b.1, b.2).2 * (L - d.1, d.2).1 - (L - d.1, d.2).2 * (L - b.1, b.2).1 ≤ 0 := by
      by_contra hgt; push_neg at hgt
      have hpos : 0 < b.2 - d.2 := by
        by_contra hle; push_neg at hle
        have : b.2 = 0 := le_antisymm (by linarith) hb
        have : d.2 = 0 := le_antisymm hd (by linarith)
        dsimp at hgt; rw [‹b.2 = 0›, ‹d.2 = 0›] at hgt; linarith
      have hlt_p : pdist (L - d.1, d.2) (L - b.1, b.2) < pdist (L - d.1, d.2) (0, 0) + pdist (0, 0) (L - b.1, b.2) :=
        pdist_lt_sum_of_cross_ne (ne_of_gt hgt)
      by_cases hL' : (L - b.1, b.2).2 * (L - d.1, d.2).1 - (L - d.1, d.2).2 * (L - b.1, b.2).1 ≤ L * ((L - b.1, b.2).2 - (L - d.1, d.2).2)
      · have h1 : crossDist L (L - d.1, d.2) (L - b.1, b.2) = pdist (L - d.1, d.2) (L - b.1, b.2) := by
          dsimp [crossDist]; rw [if_pos (Or.inl ⟨hpos, le_of_lt hgt, hL'⟩)]
        linarith
      · push_neg at hL'
        rcases eq_or_lt_of_le hb with hb2_0 | hb2_pos
        · dsimp at hL'; rw [← hb2_0, zero_mul, zero_sub, zero_sub] at hL'
          have hd0_neg : d.2 < 0 := by linarith
          have hLb : L < L - b.1 := by nlinarith
          have hb1_pos : 0 < L - b.1 := lt_trans hL_pos hLb
          have hpbL : pdist (L, 0) (L - b.1, b.2) = pdist (0, 0) (L - b.1, b.2) - L := by
            dsimp [pdist, sqdist]; rw [← hb2_0]
            simp only [zero_sub, neg_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hb1_pos]
            exact (abs_of_neg (by linarith : L - (L - b.1) < 0)).trans (by ring)
          have hpdL : pdist (L - d.1, d.2) (L, 0) < pdist (L - d.1, d.2) (0, 0) + L := by
            have hsq : pdist (L - d.1, d.2) (L, 0) ^ 2 < (pdist (L - d.1, d.2) (0, 0) + L) ^ 2 := by
              rw [add_sq, sq_pdist, sq_pdist]; dsimp [sqdist]
              have hlt_L : -L * (L - d.1) < L * pdist (L - d.1, d.2) (0, 0) := by
                have h1 : |L - d.1| < pdist (L - d.1, d.2) (0, 0) := by
                  rw [← Real.sqrt_sq_eq_abs]; dsimp [pdist, sqdist]; apply Real.sqrt_lt_sqrt (sq_nonneg _)
                  have : 0 < (d.2 - 0) ^ 2 := sq_pos_of_ne_zero (by linarith : d.2 - 0 ≠ 0)
                  linarith [show (L - d.1 - 0) ^ 2 = (L - d.1) ^ 2 by ring]
                nlinarith [neg_le_abs (L - d.1)]
              nlinarith
            nlinarith [pdist_nonneg (L - d.1, d.2) (L, 0), pdist_nonneg (L - d.1, d.2) (0, 0)]
          have hle := @crossDist_le_via L hL (L - d.1, d.2) (L - b.1, b.2) hd hb L (le_of_lt hL_pos) le_rfl
          linarith [hle, hpbL, hpdL, hbd']
        · have h1 := crossDist_lt_sum_of_pos_cross (d := (L - d.1, d.2)) (b := (L - b.1, b.2))
            hL_pos (show (L - d.1, d.2).2 ≤ 0 by exact hd) hb2_pos hL' hlt_p
          linarith [h1, hbd']
    dsimp at hcross'; linarith
  have hx_ac : a.1 * pdist c (0, 0) + c.1 * pdist a (0, 0) ≤ 0 := by
    have hne : 0 < a.2 ∨ c.2 < 0 ∨ a.1 ≤ 0 ∨ c.1 ≤ 0 := by
      by_contra hnot; push_neg at hnot
      have ha2 : a.2 = 0 := le_antisymm hnot.1 ha
      have hc2 : c.2 = 0 := le_antisymm hc hnot.2.1
      have hlt_ca : pdist c a < pdist c (0, 0) + pdist (0, 0) a := by
        dsimp [pdist, sqdist]; rw [ha2, hc2]
        simp only [sub_zero, zero_sub, sub_self, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
          add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hnot.2.2.2, abs_of_pos hnot.2.2.1]
        rcases le_total c.1 a.1 with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have h1 : crossDist L c a < pdist c (0, 0) + pdist (0, 0) a := by
        dsimp [crossDist]
        split_ifs with hif
        · exact hlt_ca
        · have hmin_gt : L < min c.1 a.1 := by
            by_contra hle; push_neg at hle
            exact hif (Or.inr ⟨hc2, ha2, le_trans (le_of_lt hnot.2.2.2) (le_max_left _ _), hle⟩)
          have hLc : L < c.1 := lt_of_lt_of_le hmin_gt (min_le_left _ _)
          have hLa : L < a.1 := lt_of_lt_of_le hmin_gt (min_le_right _ _)
          have h1' : pdist c (L, 0) = c.1 - L := by
            dsimp [pdist, sqdist]; rw [hc2]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact abs_of_pos (by linarith)
          have h2' : pdist (L, 0) a = a.1 - L := by
            dsimp [pdist, sqdist]; rw [ha2]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact (abs_of_neg (by linarith)).trans (by ring)
          have h3' : pdist c (0, 0) = c.1 := by
            dsimp [pdist, sqdist]; rw [hc2]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact abs_of_pos hnot.2.2.2
          have h4' : pdist (0, 0) a = a.1 := by
            dsimp [pdist, sqdist]; rw [ha2]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hnot.2.2.1]
          have hle := crossDist_le_via hL hc ha (le_of_lt hL_pos) le_rfl
          linarith
      linarith
    exact x_sum_le_zero_of_cross_le ha hc h_ac_cross hne
  have hx_bd : 0 ≤ (b.1 - L) * pdist d (L, 0) + (d.1 - L) * pdist b (L, 0) := by
    have hne : 0 < b.2 ∨ d.2 < 0 ∨ L - b.1 ≤ 0 ∨ L - d.1 ≤ 0 := by
      by_contra hnot; push_neg at hnot
      have hb2 : b.2 = 0 := le_antisymm hnot.1 hb
      have hd2 : d.2 = 0 := le_antisymm hd hnot.2.1
      have h1 : crossDist L (L - d.1, d.2) (L - b.1, b.2) < pdist (L - d.1, d.2) (0, 0) + pdist (0, 0) (L - b.1, b.2) := by
        dsimp [crossDist]
        split_ifs with hif
        · dsimp [pdist, sqdist]; rw [hb2, hd2]
          simp only [sub_zero, zero_sub, sub_self, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
            add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hnot.2.2.1, abs_of_pos hnot.2.2.2]
          rcases le_total (L - d.1) (L - b.1) with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        · have hmin_gt : L < min (L - d.1) (L - b.1) := by
            by_contra hle; push_neg at hle
            exact hif (Or.inr ⟨hd2, hb2, le_trans (le_of_lt hnot.2.2.2) (le_max_left _ _), hle⟩)
          have hLd : L < L - d.1 := lt_of_lt_of_le hmin_gt (min_le_left _ _)
          have hLb : L < L - b.1 := lt_of_lt_of_le hmin_gt (min_le_right _ _)
          have h1' : pdist (L - d.1, d.2) (L, 0) = -d.1 := by
            dsimp [pdist, sqdist]; rw [hd2]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
            rw [show (L - d.1) - L = -d.1 by ring]; exact abs_of_pos (by linarith [hLd])
          have h2' : pdist (L, 0) (L - b.1, b.2) = -b.1 := by
            dsimp [pdist, sqdist]; rw [hb2]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
            exact (abs_of_neg (by linarith [hLb] : L - (L - b.1) < 0)).trans (by ring)
          have h3' : pdist (L - d.1, d.2) (0, 0) = L - d.1 := by
            dsimp [pdist, sqdist]; rw [hd2]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact abs_of_pos hnot.2.2.2
          have h4' : pdist (0, 0) (L - b.1, b.2) = L - b.1 := by
            dsimp [pdist, sqdist]; rw [hb2]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hnot.2.2.1]
          have hle := @crossDist_le_via L hL (L - d.1, d.2) (L - b.1, b.2) hd hb L (le_of_lt hL_pos) le_rfl
          calc min (pdist (L - d.1, d.2) (0, 0) + pdist (0, 0) (L - b.1, b.2))
                (pdist (L - d.1, d.2) (L, 0) + pdist (L, 0) (L - b.1, b.2))
              ≤ pdist (L - d.1, d.2) (L, 0) + pdist (L, 0) (L - b.1, b.2) := min_le_right _ _
            _ = -d.1 + -b.1 := by rw [h1', h2']
            _ < (L - d.1) + (L - b.1) := by linarith [hL_pos]
            _ = pdist (L - d.1, d.2) (0, 0) + pdist (0, 0) (L - b.1, b.2) := by rw [h3', h4']
      rw [crossDist_translate_x] at h1
      have hp1 : pdist (L - d.1, d.2) (0, 0) = pdist d (L, 0) := by
        dsimp [pdist, sqdist]; rw [show (L - d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring]
      have hp2 : pdist (0, 0) (L - b.1, b.2) = pdist (L, 0) b := by
        dsimp [pdist, sqdist]; rw [show (0 - (L - b.1)) ^ 2 + (0 - b.2) ^ 2 = (L - b.1) ^ 2 + (0 - b.2) ^ 2 by ring]
      rw [hp1, hp2] at h1; linarith [h1, hbd]
    have h1 := x_sum_le_zero_of_cross_le (a := (L - b.1, b.2)) (c := (L - d.1, d.2)) hb hd (by dsimp; linarith [show b.2 * (L - d.1) - d.2 * (L - b.1) = (b.1 - L) * d.2 - (d.1 - L) * b.2 by ring]) hne
    have hp1 : pdist (L - d.1, d.2) (0, 0) = pdist d (L, 0) := by
      dsimp [pdist, sqdist]; rw [show (L - d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring]
    have hp2 : pdist (L - b.1, b.2) (0, 0) = pdist b (L, 0) := by
      dsimp [pdist, sqdist]; rw [show (L - b.1 - 0) ^ 2 + (b.2 - 0) ^ 2 = (b.1 - L) ^ 2 + (b.2 - 0) ^ 2 by ring]
    dsimp at h1; rw [hp1, hp2] at h1; linarith
  by_cases ha0 : pdist a (0, 0) = 0
  · obtain rfl := pdist_zero_eq a ha0
    exact glued_zero_L_case_a0 hL b c d hb hc hd hbd hx_bd
  by_cases hc0 : pdist c (0, 0) = 0
  · obtain rfl := pdist_zero_eq c hc0
    have hbd_r : crossDist L (b.1, -b.2) (d.1, -d.2) = pdist (b.1, -b.2) (L, 0) + pdist (L, 0) (d.1, -d.2) := by
      rw [crossDist_reflect]; dsimp [pdist, sqdist] at hbd ⊢
      rw [show (b.1 - L) ^ 2 + (-b.2 - 0) ^ 2 = (L - b.1) ^ 2 + (0 - b.2) ^ 2 by ring,
        show (L - d.1) ^ 2 + (0 - -d.2) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring, add_comm]; exact hbd
    have hx_bd_r : 0 ≤ (d.1 - L) * pdist (b.1, -b.2) (L, 0) + (b.1 - L) * pdist (d.1, -d.2) (L, 0) := by
      dsimp [pdist, sqdist] at hx_bd ⊢
      rw [show (b.1 - L) ^ 2 + (-b.2 - 0) ^ 2 = (b.1 - L) ^ 2 + (b.2 - 0) ^ 2 by ring,
        show (d.1 - L) ^ 2 + (-d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring]; linarith
    obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
      glued_zero_L_case_a0 hL (d.1, -d.2) (a.1, -a.2) (b.1, -b.2) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) hbd_r hx_bd_r
    refine ⟨![P 2, P 3, P 0, P 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change pdist (P 2) (P 3) ≤ pdist a b
      have h' : pdist (a.1, -a.2) (b.1, -b.2) = pdist a b := by dsimp [pdist, sqdist]; rw [show (-a.2 - -b.2) ^ 2 = (a.2 - b.2) ^ 2 by ring]
      linarith
    · change pdist (P 3) (P 0) ≤ crossDist L (0, 0) b
      rw [crossDist_zero_right hL hb]
      have h30' : pdist (P 3) (P 0) ≤ pdist (b.1, -b.2) (0, 0) := by
        rw [@crossDist_zero_left L hL (b.1, -b.2) (by dsimp; linarith)] at h30; exact h30
      rw [pdist_reflect_zero, pdist_comm b (0, 0)] at h30'; exact h30'
    · change pdist (P 0) (P 1) ≤ pdist (0, 0) d
      rw [pdist_comm (0, 0) (d.1, -d.2), pdist_reflect_zero, pdist_comm d (0, 0)] at h01; exact h01
    · change pdist (P 1) (P 2) ≤ crossDist L d a
      rw [← crossDist_reflect L d a]; exact h12
    · change crossDist L (0, 0) a ≤ pdist (P 2) (P 0)
      rw [crossDist_zero_right hL ha]
      have h02' : pdist (a.1, -a.2) (0, 0) ≤ pdist (P 0) (P 2) := by
        rw [@crossDist_zero_left L hL (a.1, -a.2) (by dsimp; linarith)] at h02; exact h02
      rw [pdist_reflect_zero, pdist_comm a (0, 0)] at h02'; rw [pdist_comm (P 2) (P 0)]; exact h02'
    · change crossDist L d b ≤ pdist (P 3) (P 1)
      rw [← crossDist_reflect L d b, pdist_comm (P 3) (P 1)]; exact h13
  by_cases hbL : pdist b (L, 0) = 0
  · obtain rfl := pdist_L_eq b hbL
    have hac_t : crossDist L (L - c.1, c.2) (L - a.1, a.2) = pdist (L - c.1, c.2) (L, 0) + pdist (L, 0) (L - a.1, a.2) := by
      rw [crossDist_translate_x]; dsimp [pdist, sqdist] at hac ⊢
      rw [show (L - c.1 - L) ^ 2 + (c.2 - 0) ^ 2 = (c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 by ring,
        show (L - (L - a.1)) ^ 2 + (0 - a.2) ^ 2 = (0 - a.1) ^ 2 + (0 - a.2) ^ 2 by ring]; exact hac
    have hx_ac_t : 0 ≤ ((L - a.1) - L) * pdist (L - c.1, c.2) (L, 0) + ((L - c.1) - L) * pdist (L - a.1, a.2) (L, 0) := by
      dsimp [pdist, sqdist] at hx_ac ⊢
      rw [show (L - c.1 - L) ^ 2 + (c.2 - 0) ^ 2 = (c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 by ring,
        show (L - a.1 - L) ^ 2 + (a.2 - 0) ^ 2 = (a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 by ring]; linarith
    obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
      glued_zero_L_case_a0 hL (L - a.1, a.2) (L - d.1, d.2) (L - c.1, c.2) ha hd hc hac_t hx_ac_t
    refine ⟨![P 1, P 0, P 3, P 2], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change pdist (P 1) (P 0) ≤ pdist a (L, 0)
      have h' : pdist (0, 0) (L - a.1, a.2) = pdist a (L, 0) := by
        dsimp [pdist, sqdist]; rw [show (0 - (L - a.1)) ^ 2 + (0 - a.2) ^ 2 = (a.1 - L) ^ 2 + (a.2 - 0) ^ 2 by ring]
      rw [pdist_comm (P 1) (P 0)]; linarith
    · change pdist (P 0) (P 3) ≤ crossDist L c (L, 0)
      rw [pdist_comm (P 0) (P 3), ← crossDist_translate_x L c (L, 0)]; dsimp
      rw [sub_self]; exact h30
    · change pdist (P 3) (P 2) ≤ pdist c d
      have h' : pdist (L - d.1, d.2) (L - c.1, c.2) = pdist c d := by
        dsimp [pdist, sqdist]; rw [show (L - d.1 - (L - c.1)) ^ 2 + (d.2 - c.2) ^ 2 = (c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2 by ring]
      rw [pdist_comm (P 3) (P 2)]; linarith
    · change pdist (P 2) (P 1) ≤ crossDist L d a
      rw [pdist_comm (P 2) (P 1), ← crossDist_translate_x L d a]; exact h12
    · change crossDist L c a ≤ pdist (P 1) (P 3)
      rw [← crossDist_translate_x L c a]; exact h13
    · change crossDist L d (L, 0) ≤ pdist (P 0) (P 2)
      rw [← crossDist_translate_x L d (L, 0)]; dsimp
      rw [sub_self]; exact h02
  by_cases hdL : pdist d (L, 0) = 0
  · obtain rfl := pdist_L_eq d hdL
    have hac_tr : crossDist L (L - a.1, -a.2) (L - c.1, -c.2) = pdist (L - a.1, -a.2) (L, 0) + pdist (L, 0) (L - c.1, -c.2) := by
      rw [crossDist_translate_x L (a.1, -a.2) (c.1, -c.2), crossDist_reflect]; rw [pdist_comm (0, 0) a] at hac
      dsimp [pdist, sqdist] at hac ⊢
      rw [show (L - a.1 - L) ^ 2 + (-a.2 - 0) ^ 2 = (a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 by ring,
        show (L - (L - c.1)) ^ 2 + (0 - -c.2) ^ 2 = (c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 by ring, add_comm]; exact hac
    have hx_ac_tr : 0 ≤ ((L - c.1) - L) * pdist (L - a.1, -a.2) (L, 0) + ((L - a.1) - L) * pdist (L - c.1, -c.2) (L, 0) := by
      dsimp [pdist, sqdist] at hx_ac ⊢
      rw [show (L - a.1 - L) ^ 2 + (-a.2 - 0) ^ 2 = (a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 by ring,
        show (L - c.1 - L) ^ 2 + (-c.2 - 0) ^ 2 = (c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 by ring]; linarith
    obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
      glued_zero_L_case_a0 hL (L - c.1, -c.2) (L - b.1, -b.2) (L - a.1, -a.2) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) hac_tr hx_ac_tr
    refine ⟨![P 3, P 2, P 1, P 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change pdist (P 3) (P 2) ≤ pdist a b
      have h' : pdist (L - b.1, -b.2) (L - a.1, -a.2) = pdist a b := by
        dsimp [pdist, sqdist]; rw [show (L - b.1 - (L - a.1)) ^ 2 + (-b.2 - -a.2) ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 by ring]
      rw [pdist_comm (P 3) (P 2)]; linarith
    · change pdist (P 2) (P 1) ≤ crossDist L c b
      rw [pdist_comm (P 2) (P 1), ← crossDist_reflect L c b, ← crossDist_translate_x L (b.1, -b.2) (c.1, -c.2)]; exact h12
    · change pdist (P 1) (P 0) ≤ pdist c (L, 0)
      have h' : pdist (0, 0) (L - c.1, -c.2) = pdist c (L, 0) := by
        dsimp [pdist, sqdist]; rw [show (0 - (L - c.1)) ^ 2 + (0 - -c.2) ^ 2 = (c.1 - L) ^ 2 + (c.2 - 0) ^ 2 by ring]
      rw [pdist_comm (P 1) (P 0)]; linarith
    · change pdist (P 0) (P 3) ≤ crossDist L (L, 0) a
      rw [pdist_comm (P 0) (P 3), ← crossDist_reflect L (L, 0) a]
      dsimp; rw [neg_zero, ← crossDist_translate_x L (a.1, -a.2) (L, 0)]; dsimp; rw [sub_self]; exact h30
    · change crossDist L c a ≤ pdist (P 3) (P 1)
      rw [← crossDist_reflect L c a, ← crossDist_translate_x L (a.1, -a.2) (c.1, -c.2), pdist_comm (P 3) (P 1)]; exact h13
    · change crossDist L (L, 0) b ≤ pdist (P 2) (P 0)
      rw [← crossDist_reflect L (L, 0) b]
      dsimp; rw [neg_zero, ← crossDist_translate_x L (b.1, -b.2) (L, 0), pdist_comm (P 2) (P 0)]; dsimp; rw [sub_self]; exact h02
  have ha_pos : 0 < pdist a (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm ha0)
  have hc_pos : 0 < pdist c (0, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hc0)
  have hb_pos : 0 < pdist b (L, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hbL)
  have hd_pos : 0 < pdist d (L, 0) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hdL)
  exact glued_zero_L_nondeg hL a b c d ha hb hc hd ha_pos hc_pos hb_pos hd_pos hac hbd hx_ac hx_bd

set_option maxHeartbeats 400000 in
private lemma glued_case_2_2_mixed {L : ℝ} (hL : 0 ≤ L) (a b c d : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0)
    (hca : crossDist L c a = pdist c a)
    (hbd : crossDist L d b = pdist d (0, 0) + pdist (0, 0) b) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist a b ∧ pdist (P 1) (P 2) ≤ crossDist L c b ∧
      pdist (P 2) (P 3) ≤ pdist c d ∧ pdist (P 3) (P 0) ≤ crossDist L d a ∧
      crossDist L c a ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  by_cases hpd : pdist d b = crossDist L d b
  · exact ⟨![a, b, c, d], le_rfl, by rw [pdist_comm]; exact pdist_le_crossDist hL hc hb, le_rfl,
      pdist_le_crossDist hL hd ha,
      by rw [hca, pdist_comm]; exact le_rfl, by change crossDist L d b ≤ pdist b d; rw [← hpd, pdist_comm]⟩
  have hlt_bd : pdist d b < pdist d (0, 0) + pdist (0, 0) b := by
    rw [← hbd]; exact lt_of_le_of_ne (pdist_le_crossDist hL hd hb) hpd
  let rb := pdist b (0, 0); let rd := pdist d (0, 0)
  have hb_pos : 0 < rb := by
    by_contra h0; have hb0 : rb = 0 := le_antisymm (not_lt.mp h0) (pdist_nonneg _ _)
    have hsq : sqdist b (0, 0) = 0 := by dsimp [rb] at hb0; rw [← sq_pdist, hb0, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    have hbeq : b = (0, 0) := Prod.ext (by nlinarith [sq_nonneg b.1, sq_nonneg b.2]) (by nlinarith [sq_nonneg b.1, sq_nonneg b.2])
    rw [hbeq] at hlt_bd; simp [pdist_self] at hlt_bd
  have hd_pos : 0 < rd := by
    by_contra h0; have hd0 : rd = 0 := le_antisymm (not_lt.mp h0) (pdist_nonneg _ _)
    have hsq : sqdist d (0, 0) = 0 := by dsimp [rd] at hd0; rw [← sq_pdist, hd0, zero_pow (by norm_num)]
    dsimp [sqdist] at hsq
    have hdeq : d = (0, 0) := Prod.ext (by nlinarith [sq_nonneg d.1, sq_nonneg d.2]) (by nlinarith [sq_nonneg d.1, sq_nonneg d.2])
    rw [hdeq, pdist_self, zero_add, pdist_comm] at hlt_bd; exact lt_irrefl _ hlt_bd
  -- Handle L = 0 directly via glued_case_2_2_same_zero (since crossDist 0 c a = pdist c a implies via (0,0))
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hca0 : crossDist 0 c a = pdist c (0, 0) + pdist (0, 0) a := by
      rw [hca]; dsimp [crossDist] at hca
      split_ifs at hca with hif0
      · rcases hif0 with ⟨hpos, h0, hle0⟩ | ⟨hc2, ha2, hmax, hmin⟩
        · have h00 : a.2 * c.1 - c.2 * a.1 = 0 := le_antisymm (by linarith) h0
          have hw : (0, (0 : ℝ)) = ((1 - (-c.2 / (a.2 - c.2))) * c.1 + (-c.2 / (a.2 - c.2)) * a.1,
              (1 - (-c.2 / (a.2 - c.2))) * c.2 + (-c.2 / (a.2 - c.2)) * a.2) := by
            ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
          exact (pdist_collinear_add (div_nonneg (by linarith) (le_of_lt hpos)) ((div_le_one hpos).mpr (by linarith)) hw).symm
        · dsimp [pdist, sqdist]; rw [hc2, ha2]
          simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg]
          rcases le_total c.1 a.1 with hca1 | hca1
          · rw [min_eq_left hca1] at hmin; rw [max_eq_right hca1] at hmax
            rw [abs_of_nonpos hmin, abs_of_nonneg hmax, abs_of_nonpos (by linarith : c.1 - a.1 ≤ 0)]; ring
          · rw [min_eq_right hca1] at hmin; rw [max_eq_left hca1] at hmax
            rw [abs_of_nonneg hmax, abs_of_nonpos hmin, abs_of_nonneg (by linarith : 0 ≤ c.1 - a.1)]; ring
      · rw [min_self] at hca; exact hca.symm
    exact glued_case_2_2_same_zero le_rfl a b c d ha hb hc hd hca0 hbd
  -- Now L > 0: check if crossDist L c a falls into the direct-segment branch or the via-0/via-L branch
  by_cases hif : (0 < a.2 - c.2 ∧ 0 ≤ a.2 * c.1 - c.2 * a.1 ∧ a.2 * c.1 - c.2 * a.1 ≤ L * (a.2 - c.2)) ∨
      (c.2 = 0 ∧ a.2 = 0 ∧ 0 ≤ max c.1 a.1 ∧ min c.1 a.1 ≤ L)
  · have h_bd_cross : b.2 * d.1 - d.2 * b.1 ≤ 0 := by
      by_contra hgt; push_neg at hgt
      have hpos : 0 < b.2 - d.2 := by
        by_contra hle; push_neg at hle
        have : b.2 = 0 := le_antisymm (by linarith) hb
        have : d.2 = 0 := le_antisymm hd (by linarith)
        rw [‹b.2 = 0›, ‹d.2 = 0›] at hgt; linarith
      by_cases hL' : b.2 * d.1 - d.2 * b.1 ≤ L * (b.2 - d.2)
      · have h1 : crossDist L d b = pdist d b := by dsimp [crossDist]; rw [if_pos (Or.inl ⟨hpos, le_of_lt hgt, hL'⟩)]
        exact hpd h1.symm
      · push_neg at hL'
        rcases eq_or_lt_of_le hb with hb2_0 | hb2_pos
        · rw [← hb2_0, zero_mul, zero_sub, zero_sub] at hL'
          have hd0_neg : d.2 < 0 := by
            by_contra hd0; have hdeq : d.2 = 0 := le_antisymm hd (not_lt.mp hd0)
            rw [hdeq] at hL'; norm_num at hL'
          have hLb : L < b.1 := by
            by_contra hle; push_neg at hle
            have : 0 ≤ (L - b.1) * (-d.2) := mul_nonneg (by linarith) (neg_nonneg.mpr hd)
            linarith [show (L - b.1) * (-d.2) = L * (0 - d.2) - (0 - d.2 * b.1) by ring]
          have hb1_pos : 0 < b.1 := lt_trans hL_pos hLb
          have hpbL : pdist (L, 0) b = pdist (0, 0) b - L := by
            dsimp [pdist, sqdist]; rw [← hb2_0]
            simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hb1_pos]
            exact (abs_of_neg (by linarith : L - b.1 < 0)).trans (by ring)
          have hpdL : pdist d (L, 0) < pdist d (0, 0) + L := by
            have hsq : pdist d (L, 0) ^ 2 < (pdist d (0, 0) + L) ^ 2 := by
              rw [add_sq, sq_pdist, sq_pdist]; dsimp [sqdist]
              have hlt_L : -L * d.1 < L * pdist d (0, 0) := by
                have h1 : |d.1| < pdist d (0, 0) := by
                  rw [← Real.sqrt_sq_eq_abs]; dsimp [pdist, sqdist]; apply Real.sqrt_lt_sqrt (sq_nonneg _)
                  have : 0 < (d.2 - 0) ^ 2 := sq_pos_of_ne_zero (ne_of_lt (by linarith : d.2 - 0 < 0))
                  linarith [show (d.1 - 0) ^ 2 = d.1 ^ 2 by ring]
                nlinarith [neg_le_abs d.1]
              nlinarith
            nlinarith [pdist_nonneg d (L, 0), pdist_nonneg d (0, 0)]
          have hle := crossDist_le_via hL hd hb (le_of_lt hL_pos) le_rfl
          linarith
        · have h1 := crossDist_lt_sum_of_pos_cross hL_pos hd hb2_pos hL' hlt_bd
          linarith
    have hne_bd : 0 < b.2 ∨ d.2 < 0 ∨ b.1 ≤ 0 ∨ d.1 ≤ 0 := by
      by_contra hnot; push_neg at hnot
      have hb2 : b.2 = 0 := le_antisymm hnot.1 hb
      have hd2 : d.2 = 0 := le_antisymm hd hnot.2.1
      dsimp [pdist, sqdist] at hlt_bd; rw [hb2, hd2] at hlt_bd
      simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hnot.2.2.1, abs_of_pos hnot.2.2.2] at hlt_bd
      have h1 : crossDist L d b < d.1 + b.1 := by
        dsimp [crossDist]; split_ifs with hif2
        · dsimp [pdist, sqdist]; rw [hb2, hd2]
          simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hnot.2.2.1, abs_of_pos hnot.2.2.2]
          rcases le_total d.1 b.1 with h | h <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> linarith
        · have hmin_gt : L < min d.1 b.1 := by
            by_contra hle; push_neg at hle
            exact hif2 (Or.inr ⟨hd2, hb2, le_trans (le_of_lt hnot.2.2.2) (le_max_left _ _), hle⟩)
          have hL_pos : 0 < L := by
            by_contra hL0; push_neg at hL0
            have hL_eq : L = 0 := le_antisymm hL0 hL
            rw [hL_eq] at hmin_gt; linarith [lt_min hnot.2.2.2 hnot.2.2.1]
          have h1' : pdist d (L, 0) = d.1 - L := by
            dsimp [pdist, sqdist]; rw [hd2]; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact abs_of_pos (by linarith [lt_of_lt_of_le hmin_gt (min_le_left _ _)])
          have h2' : pdist (L, 0) b = b.1 - L := by
            dsimp [pdist, sqdist]; rw [hb2]; simp only [zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]; exact (abs_of_neg (by linarith [lt_of_lt_of_le hmin_gt (min_le_right _ _)] : L - b.1 < 0)).trans (by ring)
          have hle := crossDist_le_via hL hd hb (le_of_lt hL_pos) le_rfl
          calc min (pdist d (0, 0) + pdist (0, 0) b) (pdist d (L, 0) + pdist (L, 0) b)
              ≤ pdist d (L, 0) + pdist (L, 0) b := min_le_right _ _
            _ = (d.1 - L) + (b.1 - L) := by rw [h1', h2']
            _ < d.1 + b.1 := by linarith [hL_pos]
      rw [hbd] at h1; dsimp [pdist, sqdist] at h1; rw [hb2, hd2] at h1
      simp only [sub_zero, zero_sub, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hnot.2.2.1, abs_of_pos hnot.2.2.2] at h1
      linarith
    have hx_bd : b.1 * rd + d.1 * rb ≤ 0 := x_sum_le_zero_of_cross_le hb hd h_bd_cross hne_bd
    have h_seg : ∃ t x0 : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ x0 ∧
        (1 - t) * c.1 + t * a.1 = x0 ∧ (1 - t) * c.2 + t * a.2 = 0 := by
      rcases hif with ⟨hpos, h0, _⟩ | ⟨hc2, ha2, hmax, _⟩
      · refine ⟨-c.2 / (a.2 - c.2), (a.2 * c.1 - c.2 * a.1) / (a.2 - c.2),
          div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith),
          div_nonneg h0 (le_of_lt hpos), ?_, ?_⟩
        · field_simp [ne_of_gt hpos]; ring
        · field_simp [ne_of_gt hpos]; ring
      · rcases le_total c.1 a.1 with hca1 | hca1
        · exact ⟨1, a.1, zero_le_one, le_rfl, by rw [max_eq_right hca1] at hmax; exact hmax, by ring, by rw [ha2]; ring⟩
        · exact ⟨0, c.1, le_rfl, zero_le_one, by rw [max_eq_left hca1] at hmax; exact hmax, by ring, by rw [hc2]; ring⟩
    obtain ⟨t, x0, ht0, ht1, hx0, hx_eq, hy_eq⟩ := h_seg
    have h_comb : (1 - t) * (rd * (c.1 * b.1 + c.2 * b.2) + rb * (c.1 * d.1 + c.2 * d.2)) +
        t * (rd * (a.1 * b.1 + a.2 * b.2) + rb * (a.1 * d.1 + a.2 * d.2)) ≤ 0 := by
      have hid : (1 - t) * (rd * (c.1 * b.1 + c.2 * b.2) + rb * (c.1 * d.1 + c.2 * d.2)) +
          t * (rd * (a.1 * b.1 + a.2 * b.2) + rb * (a.1 * d.1 + a.2 * d.2)) =
          ((1 - t) * c.1 + t * a.1) * (b.1 * rd + d.1 * rb) +
          ((1 - t) * c.2 + t * a.2) * (b.2 * rd + d.2 * rb) := by ring
      rw [hid, hx_eq, hy_eq, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hx0 hx_bd
    have h_either : rd * (c.1 * b.1 + c.2 * b.2) + rb * (c.1 * d.1 + c.2 * d.2) ≤ 0 ∨
        rd * (a.1 * b.1 + a.2 * b.2) + rb * (a.1 * d.1 + a.2 * d.2) ≤ 0 := by
      by_contra hnot; push_neg at hnot
      have h1 : 0 ≤ (1 - t) * (rd * (c.1 * b.1 + c.2 * b.2) + rb * (c.1 * d.1 + c.2 * d.2)) :=
        mul_nonneg (by linarith) (le_of_lt hnot.1)
      have h2 : 0 ≤ t * (rd * (a.1 * b.1 + a.2 * b.2) + rb * (a.1 * d.1 + a.2 * d.2)) :=
        mul_nonneg ht0 (le_of_lt hnot.2)
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · have : 0 < t * (rd * (a.1 * b.1 + a.2 * b.2) + rb * (a.1 * d.1 + a.2 * d.2)) := mul_pos ht_pos hnot.2
        linarith
    rcases h_either with hc_le | ha_le
    · let d' : ℝ × ℝ := (-(rd / rb) * b.1, -(rd / rb) * b.2)
      have hd'_norm : sqdist d' (0, 0) = rd ^ 2 := by
        dsimp [d', sqdist]
        have hb_sq : rb ^ 2 = b.1 ^ 2 + b.2 ^ 2 := by dsimp [rb]; rw [sq_pdist]; dsimp [sqdist]; ring
        have hb' : rb ≠ 0 := ne_of_gt hb_pos
        rw [show (-(rd / rb) * b.1 - 0) ^ 2 + (-(rd / rb) * b.2 - 0) ^ 2 = (rd / rb) ^ 2 * (b.1 ^ 2 + b.2 ^ 2) by ring, ← hb_sq]
        field_simp
      have hd_sq : sqdist d (0, 0) = rd ^ 2 := by dsimp [rd]; rw [sq_pdist]
      have hcd' : pdist c d' ≤ pdist c d := by
        rw [← Real.sqrt_sq (pdist_nonneg c d'), ← Real.sqrt_sq (pdist_nonneg c d), sq_pdist, sq_pdist]
        apply Real.sqrt_le_sqrt
        have h1 : sqdist c d' = sqdist c (0, 0) + rd ^ 2 + 2 * (rd / rb) * (c.1 * b.1 + c.2 * b.2) := by
          dsimp [d', sqdist]; rw [show (c.1 - -(rd / rb) * b.1) ^ 2 + (c.2 - -(rd / rb) * b.2) ^ 2 =
            (c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 + (rd / rb) ^ 2 * (b.1 ^ 2 + b.2 ^ 2) + 2 * (rd / rb) * (c.1 * b.1 + c.2 * b.2) by ring]
          have hb_sq : rb ^ 2 = b.1 ^ 2 + b.2 ^ 2 := by dsimp [rb]; rw [sq_pdist]; dsimp [sqdist]; ring
          have hb' : rb ≠ 0 := ne_of_gt hb_pos
          rw [← hb_sq]; field_simp
        have h2 : sqdist c d = sqdist c (0, 0) + rd ^ 2 - 2 * (c.1 * d.1 + c.2 * d.2) := by
          dsimp [sqdist]; rw [← hd_sq]; dsimp [sqdist]; ring
        rw [h1, h2]
        have hb' : rb ≠ 0 := ne_of_gt hb_pos
        have h3 : rb * (2 * (rd / rb) * (c.1 * b.1 + c.2 * b.2)) ≤ rb * (-2 * (c.1 * d.1 + c.2 * d.2)) := by
          have : rb * (2 * (rd / rb) * (c.1 * b.1 + c.2 * b.2)) = 2 * (rd * (c.1 * b.1 + c.2 * b.2)) := by field_simp
          rw [this]; linarith [hc_le, show -2 * (rb * (c.1 * d.1 + c.2 * d.2)) = rb * (-2 * (c.1 * d.1 + c.2 * d.2)) by ring]
        have h4 := le_of_mul_le_mul_left h3 hb_pos
        linarith [h4, show 2 * (rd / rb) * (c.1 * b.1 + c.2 * b.2) = 2 * ((rd / rb) * (c.1 * b.1 + c.2 * b.2)) by ring]
      have hbd' : crossDist L d b ≤ pdist b d' := by
        rw [hbd]; apply le_of_eq
        dsimp [d', pdist, sqdist]
        have hb_sq : rb ^ 2 = b.1 ^ 2 + b.2 ^ 2 := by dsimp [rb]; rw [sq_pdist]; dsimp [sqdist]; ring
        rw [show (b.1 - -(rd / rb) * b.1) ^ 2 + (b.2 - -(rd / rb) * b.2) ^ 2 = (1 + rd / rb) ^ 2 * (b.1 ^ 2 + b.2 ^ 2) by ring,
          ← hb_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (add_nonneg zero_le_one (div_nonneg (pdist_nonneg _ _) (le_of_lt hb_pos))),
          Real.sqrt_sq (le_of_lt hb_pos)]
        have hb' : rb ≠ 0 := ne_of_gt hb_pos
        have : (1 + rd / rb) * rb = rd + rb := by field_simp; ring
        rw [this]; dsimp [rd, rb]; rw [pdist_comm b (0, 0)]; rfl
      have had' : pdist d' a ≤ crossDist L d a := by
        rw [pdist_comm d' a]
        simpa [d', rd, rb, neg_mul] using pdist_opp_ray_le_crossDist hL hb ha hd hb_pos hbd
      exact ⟨![a, b, c, d'], le_rfl, by rw [pdist_comm]; exact pdist_le_crossDist hL hc hb, hcd', had', by rw [hca, pdist_comm]; exact le_rfl, hbd'⟩
    · let b' : ℝ × ℝ := (-(rb / rd) * d.1, -(rb / rd) * d.2)
      have hb_sq : sqdist b (0, 0) = rb ^ 2 := by dsimp [rb]; rw [sq_pdist]
      have hab' : pdist a b' ≤ pdist a b := by
        rw [← Real.sqrt_sq (pdist_nonneg a b'), ← Real.sqrt_sq (pdist_nonneg a b), sq_pdist, sq_pdist]
        apply Real.sqrt_le_sqrt
        have h1 : sqdist a b' = sqdist a (0, 0) + rb ^ 2 + 2 * (rb / rd) * (a.1 * d.1 + a.2 * d.2) := by
          dsimp [b', sqdist]; rw [show (a.1 - -(rb / rd) * d.1) ^ 2 + (a.2 - -(rb / rd) * d.2) ^ 2 =
            (a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 + (rb / rd) ^ 2 * (d.1 ^ 2 + d.2 ^ 2) + 2 * (rb / rd) * (a.1 * d.1 + a.2 * d.2) by ring]
          have hd_sq : rd ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by dsimp [rd]; rw [sq_pdist]; dsimp [sqdist]; ring
          have hd' : rd ≠ 0 := ne_of_gt hd_pos
          rw [← hd_sq]; field_simp
        have h2 : sqdist a b = sqdist a (0, 0) + rb ^ 2 - 2 * (a.1 * b.1 + a.2 * b.2) := by
          dsimp [sqdist]; rw [← hb_sq]; dsimp [sqdist]; ring
        rw [h1, h2]
        have hd' : rd ≠ 0 := ne_of_gt hd_pos
        have h3 : rd * (2 * (rb / rd) * (a.1 * d.1 + a.2 * d.2)) ≤ rd * (-2 * (a.1 * b.1 + a.2 * b.2)) := by
          have : rd * (2 * (rb / rd) * (a.1 * d.1 + a.2 * d.2)) = 2 * (rb * (a.1 * d.1 + a.2 * d.2)) := by field_simp
          rw [this]; linarith
        linarith [le_of_mul_le_mul_left h3 hd_pos]
      have hdb' : crossDist L d b ≤ pdist b' d := by
        rw [hbd, pdist_comm b' d]; apply le_of_eq
        dsimp [b', pdist, sqdist]
        have hd_sq : rd ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by dsimp [rd]; rw [sq_pdist]; dsimp [sqdist]; ring
        rw [show (d.1 - -(rb / rd) * d.1) ^ 2 + (d.2 - -(rb / rd) * d.2) ^ 2 = (1 + rb / rd) ^ 2 * (d.1 ^ 2 + d.2 ^ 2) by ring,
          ← hd_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (add_nonneg zero_le_one (div_nonneg (pdist_nonneg _ _) (le_of_lt hd_pos))),
          Real.sqrt_sq (le_of_lt hd_pos)]
        have hd' : rd ≠ 0 := ne_of_gt hd_pos
        have : (1 + rb / rd) * rd = rd + rb := by field_simp
        rw [this]; dsimp [rd, rb, pdist, sqdist]
        rw [show (0 - b.1) ^ 2 + (0 - b.2) ^ 2 = (b.1 - 0) ^ 2 + (b.2 - 0) ^ 2 by ring, add_comm]
      have hcb' : pdist b' c ≤ crossDist L c b := by
        have hbd_r : crossDist L (b.1, -b.2) (d.1, -d.2) = pdist (b.1, -b.2) (0, 0) + pdist (0, 0) (d.1, -d.2) := by
          rw [crossDist_reflect, pdist_reflect_zero, pdist_comm (0, 0) (d.1, -d.2), pdist_reflect_zero, pdist_comm b (0, 0), add_comm]; exact hbd
        have h' := pdist_opp_ray_le_crossDist hL (a := (d.1, -d.2)) (b := (c.1, -c.2)) (c := (b.1, -b.2))
          (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) (by rw [pdist_reflect_zero]; exact hd_pos) hbd_r
        rw [crossDist_reflect, pdist_reflect_zero, pdist_reflect_zero] at h'
        have h_eq : pdist b' c = pdist (c.1, -c.2) (-(pdist b (0, 0) / pdist d (0, 0)) * d.1,
            -(pdist b (0, 0) / pdist d (0, 0)) * (-d.2)) := by
          dsimp [b', rb, rd, pdist, sqdist]; congr 1; ring
        exact le_trans (le_of_eq h_eq) h'
      exact ⟨![a, b', c, d], hab', hcb', le_rfl, pdist_le_crossDist hL hd ha, by rw [hca, pdist_comm]; exact le_rfl, hdb'⟩
  · have hca' : crossDist L c a = min (pdist c (0, 0) + pdist (0, 0) a) (pdist c (L, 0) + pdist (L, 0) a) := by
      dsimp [crossDist]; rw [if_neg hif]
    rcases min_cases (pdist c (0, 0) + pdist (0, 0) a) (pdist c (L, 0) + pdist (L, 0) a) with ⟨h0, _⟩ | ⟨hL', _⟩
    · exact glued_case_2_2_same_zero hL a b c d ha hb hc hd (hca'.trans h0) hbd
    · obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
        glued_case_2_2_zero_L hL (L - a.1, a.2) (L - b.1, b.2) (L - c.1, c.2) (L - d.1, d.2) ha hb hc hd
          (by rw [crossDist_translate_x, hca'.trans hL']; dsimp [pdist, sqdist]
              rw [show (L - c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 = (c.1 - L) ^ 2 + (c.2 - 0) ^ 2 by ring,
                show (0 - (L - a.1)) ^ 2 + (0 - a.2) ^ 2 = (L - a.1) ^ 2 + (0 - a.2) ^ 2 by ring])
          (by rw [crossDist_translate_x, hbd]; dsimp [pdist, sqdist]
              rw [show (L - d.1 - L) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 by ring,
                show (L - (L - b.1)) ^ 2 + (0 - b.2) ^ 2 = (0 - b.1) ^ 2 + (0 - b.2) ^ 2 by ring])
      refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h' : pdist (L - a.1, a.2) (L - b.1, b.2) = pdist a b := by
          dsimp [pdist, sqdist]; rw [show (L - a.1 - (L - b.1)) ^ 2 + (a.2 - b.2) ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 by ring]
        linarith
      · rwa [crossDist_translate_x] at h12
      · have h' : pdist (L - c.1, c.2) (L - d.1, d.2) = pdist c d := by
          dsimp [pdist, sqdist]; rw [show (L - c.1 - (L - d.1)) ^ 2 + (c.2 - d.2) ^ 2 = (c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2 by ring]
        linarith
      · rwa [crossDist_translate_x] at h30
      · rwa [crossDist_translate_x] at h02
      · rwa [crossDist_translate_x] at h13

set_option maxHeartbeats 400000 in
private lemma glued_case_2_2 {L : ℝ} (hL : 0 ≤ L) (a b c d : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : c.2 ≤ 0) (hd : d.2 ≤ 0) :
    ∃ P : Fin 4 → ℝ × ℝ,
      pdist (P 0) (P 1) ≤ pdist a b ∧ pdist (P 1) (P 2) ≤ crossDist L c b ∧
      pdist (P 2) (P 3) ≤ pdist c d ∧ pdist (P 3) (P 0) ≤ crossDist L d a ∧
      crossDist L c a ≤ pdist (P 0) (P 2) ∧ crossDist L d b ≤ pdist (P 1) (P 3) := by
  by_cases h1 : crossDist L c a = pdist c a
  · by_cases h2 : crossDist L d b = pdist d b
    · exact ⟨![a, b, c, d], le_rfl, by rw [pdist_comm]; exact pdist_le_crossDist hL hc hb, le_rfl,
        pdist_le_crossDist hL hd ha,
        by rw [h1, pdist_comm]; exact le_rfl, by rw [h2, pdist_comm]; exact le_rfl⟩
    · have h2' : crossDist L d b = min (pdist d (0, 0) + pdist (0, 0) b) (pdist d (L, 0) + pdist (L, 0) b) := by
        dsimp [crossDist] at h2 ⊢; split_ifs at h2 ⊢; exact absurd rfl h2; rfl
      rcases min_cases (pdist d (0, 0) + pdist (0, 0) b) (pdist d (L, 0) + pdist (L, 0) b) with ⟨h0, _⟩ | ⟨hL', _⟩
      · exact glued_case_2_2_mixed hL a b c d ha hb hc hd h1 (h2'.trans h0)
      · obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
          glued_case_2_2_mixed hL (L - a.1, a.2) (L - b.1, b.2) (L - c.1, c.2) (L - d.1, d.2) ha hb hc hd
            (by rw [crossDist_translate_x]; dsimp [pdist, sqdist] at h1 ⊢
                rw [show (L - c.1 - (L - a.1)) ^ 2 + (c.2 - a.2) ^ 2 = (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 by ring]; exact h1)
            (by rw [crossDist_translate_x]; dsimp [pdist, sqdist] at h2' hL' ⊢
                rw [show (L - d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring,
                  show (0 - (L - b.1)) ^ 2 + (0 - b.2) ^ 2 = (L - b.1) ^ 2 + (0 - b.2) ^ 2 by ring]
                exact h2'.trans hL')
        refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h' : pdist (L - a.1, a.2) (L - b.1, b.2) = pdist a b := by
            dsimp [pdist, sqdist]; rw [show (L - a.1 - (L - b.1)) ^ 2 + (a.2 - b.2) ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 by ring]
          linarith
        · rwa [crossDist_translate_x] at h12
        · have h' : pdist (L - c.1, c.2) (L - d.1, d.2) = pdist c d := by
            dsimp [pdist, sqdist]; rw [show (L - c.1 - (L - d.1)) ^ 2 + (c.2 - d.2) ^ 2 = (c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2 by ring]
          linarith
        · rwa [crossDist_translate_x] at h30
        · rwa [crossDist_translate_x] at h02
        · rwa [crossDist_translate_x] at h13
  · by_cases h2 : crossDist L d b = pdist d b
    · have h_swap : ∃ P : Fin 4 → ℝ × ℝ,
          pdist (P 0) (P 1) ≤ pdist (d.1, -d.2) (c.1, -c.2) ∧
          pdist (P 1) (P 2) ≤ crossDist L (b.1, -b.2) (c.1, -c.2) ∧
          pdist (P 2) (P 3) ≤ pdist (b.1, -b.2) (a.1, -a.2) ∧
          pdist (P 3) (P 0) ≤ crossDist L (a.1, -a.2) (d.1, -d.2) ∧
          crossDist L (b.1, -b.2) (d.1, -d.2) ≤ pdist (P 0) (P 2) ∧
          crossDist L (a.1, -a.2) (c.1, -c.2) ≤ pdist (P 1) (P 3) := by
          have h2r : crossDist L (b.1, -b.2) (d.1, -d.2) = pdist (b.1, -b.2) (d.1, -d.2) := by
            rw [crossDist_reflect]; dsimp [pdist, sqdist] at h2 ⊢
            rw [show (b.1 - d.1) ^ 2 + (-b.2 - -d.2) ^ 2 = (d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2 by ring]; exact h2
          have h1r : crossDist L (a.1, -a.2) (c.1, -c.2) = min (pdist (a.1, -a.2) (0, 0) + pdist (0, 0) (c.1, -c.2))
              (pdist (a.1, -a.2) (L, 0) + pdist (L, 0) (c.1, -c.2)) := by
            rw [crossDist_reflect]; dsimp [crossDist] at h1 ⊢; split_ifs at h1 ⊢
            · exact absurd rfl h1
            · rw [pdist_reflect_zero, pdist_comm (0, 0) (c.1, -c.2), pdist_reflect_zero]
              dsimp [pdist, sqdist]
              rw [show (a.1 - L) ^ 2 + (-a.2 - 0) ^ 2 = (L - a.1) ^ 2 + (0 - a.2) ^ 2 by ring,
                show (L - c.1) ^ 2 + (0 - -c.2) ^ 2 = (c.1 - L) ^ 2 + (c.2 - 0) ^ 2 by ring,
                show (a.1 - 0) ^ 2 + (a.2 - 0) ^ 2 = (0 - a.1) ^ 2 + (0 - a.2) ^ 2 by ring,
                add_comm (Real.sqrt ((0 - a.1) ^ 2 + (0 - a.2) ^ 2)),
                add_comm (Real.sqrt ((L - a.1) ^ 2 + (0 - a.2) ^ 2))]
          rcases min_cases (pdist (a.1, -a.2) (0, 0) + pdist (0, 0) (c.1, -c.2))
              (pdist (a.1, -a.2) (L, 0) + pdist (L, 0) (c.1, -c.2)) with ⟨h0, _⟩ | ⟨hL', _⟩
          · exact glued_case_2_2_mixed hL (d.1, -d.2) (c.1, -c.2) (b.1, -b.2) (a.1, -a.2)
              (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) h2r (h1r.trans h0)
          · obtain ⟨Q, q01, q12, q23, q30, q02, q13⟩ :=
              glued_case_2_2_mixed hL (L - d.1, -d.2) (L - c.1, -c.2) (L - b.1, -b.2) (L - a.1, -a.2)
                (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
                (by rw [crossDist_translate_x L (b.1, -b.2) (d.1, -d.2)]; dsimp [pdist, sqdist] at h2r ⊢
                    rw [show (L - b.1 - (L - d.1)) ^ 2 + (-b.2 - -d.2) ^ 2 = (b.1 - d.1) ^ 2 + (-b.2 - -d.2) ^ 2 by ring]; exact h2r)
                (by rw [crossDist_translate_x L (a.1, -a.2) (c.1, -c.2)]; dsimp [pdist, sqdist] at h1r hL' ⊢
                    rw [show (L - a.1 - 0) ^ 2 + (-a.2 - 0) ^ 2 = (a.1 - L) ^ 2 + (-a.2 - 0) ^ 2 by ring,
                      show (0 - (L - c.1)) ^ 2 + (0 - -c.2) ^ 2 = (L - c.1) ^ 2 + (0 - -c.2) ^ 2 by ring]
                    exact h1r.trans hL')
            refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have h' : pdist (L - d.1, -d.2) (L - c.1, -c.2) = pdist (d.1, -d.2) (c.1, -c.2) := by
                dsimp [pdist, sqdist]; rw [show (L - d.1 - (L - c.1)) ^ 2 + (-d.2 - -c.2) ^ 2 = (d.1 - c.1) ^ 2 + (-d.2 - -c.2) ^ 2 by ring]
              linarith
            · rwa [crossDist_translate_x L (b.1, -b.2) (c.1, -c.2)] at q12
            · have h' : pdist (L - b.1, -b.2) (L - a.1, -a.2) = pdist (b.1, -b.2) (a.1, -a.2) := by
                dsimp [pdist, sqdist]; rw [show (L - b.1 - (L - a.1)) ^ 2 + (-b.2 - -a.2) ^ 2 = (b.1 - a.1) ^ 2 + (-b.2 - -a.2) ^ 2 by ring]
              linarith
            · rwa [crossDist_translate_x L (a.1, -a.2) (d.1, -d.2)] at q30
            · rwa [crossDist_translate_x L (b.1, -b.2) (d.1, -d.2)] at q02
            · rwa [crossDist_translate_x L (a.1, -a.2) (c.1, -c.2)] at q13
      obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ := h_swap
      refine ⟨![P 3, P 2, P 1, P 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h' : pdist (b.1, -b.2) (a.1, -a.2) = pdist a b := by
          dsimp [pdist, sqdist]; rw [show (b.1 - a.1) ^ 2 + (-b.2 - -a.2) ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 by ring]
        dsimp; rw [pdist_comm (P 3) (P 2)]; linarith
      · dsimp; rw [pdist_comm (P 2) (P 1), ← crossDist_reflect L c b]; exact h12
      · have h' : pdist (d.1, -d.2) (c.1, -c.2) = pdist c d := by
          dsimp [pdist, sqdist]; rw [show (d.1 - c.1) ^ 2 + (-d.2 - -c.2) ^ 2 = (c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2 by ring]
        dsimp; rw [pdist_comm (P 1) (P 0)]; linarith
      · dsimp; rw [pdist_comm (P 0) (P 3), ← crossDist_reflect L d a]; exact h30
      · dsimp; rw [← crossDist_reflect L c a, pdist_comm (P 3) (P 1)]; exact h13
      · dsimp; rw [← crossDist_reflect L d b, pdist_comm (P 2) (P 0)]; exact h02
    · have h1' : crossDist L c a = min (pdist c (0, 0) + pdist (0, 0) a) (pdist c (L, 0) + pdist (L, 0) a) := by
        dsimp [crossDist] at h1 ⊢; split_ifs at h1 ⊢; exact absurd rfl h1; rfl
      have h2' : crossDist L d b = min (pdist d (0, 0) + pdist (0, 0) b) (pdist d (L, 0) + pdist (L, 0) b) := by
        dsimp [crossDist] at h2 ⊢; split_ifs at h2 ⊢; exact absurd rfl h2; rfl
      rcases min_cases (pdist c (0, 0) + pdist (0, 0) a) (pdist c (L, 0) + pdist (L, 0) a) with ⟨hca0, _⟩ | ⟨hcaL, _⟩ <;>
      rcases min_cases (pdist d (0, 0) + pdist (0, 0) b) (pdist d (L, 0) + pdist (L, 0) b) with ⟨hdb0, _⟩ | ⟨hdbL, _⟩
      · exact glued_case_2_2_same_zero hL a b c d ha hb hc hd (h1'.trans hca0) (h2'.trans hdb0)
      · exact glued_case_2_2_zero_L hL a b c d ha hb hc hd (h1'.trans hca0) (h2'.trans hdbL)
      · obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
          glued_case_2_2_zero_L hL (L - a.1, a.2) (L - b.1, b.2) (L - c.1, c.2) (L - d.1, d.2) ha hb hc hd
            (by rw [crossDist_translate_x, h1'.trans hcaL]; dsimp [pdist, sqdist]
                rw [show (L - c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 = (c.1 - L) ^ 2 + (c.2 - 0) ^ 2 by ring,
                  show (0 - (L - a.1)) ^ 2 + (0 - a.2) ^ 2 = (L - a.1) ^ 2 + (0 - a.2) ^ 2 by ring])
            (by rw [crossDist_translate_x, h2'.trans hdb0]; dsimp [pdist, sqdist]
                rw [show (L - d.1 - L) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 by ring,
                  show (L - (L - b.1)) ^ 2 + (0 - b.2) ^ 2 = (0 - b.1) ^ 2 + (0 - b.2) ^ 2 by ring])
        refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h' : pdist (L - a.1, a.2) (L - b.1, b.2) = pdist a b := by
            dsimp [pdist, sqdist]; rw [show (L - a.1 - (L - b.1)) ^ 2 + (a.2 - b.2) ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 by ring]
          linarith
        · rwa [crossDist_translate_x] at h12
        · have h' : pdist (L - c.1, c.2) (L - d.1, d.2) = pdist c d := by
            dsimp [pdist, sqdist]; rw [show (L - c.1 - (L - d.1)) ^ 2 + (c.2 - d.2) ^ 2 = (c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2 by ring]
          linarith
        · rwa [crossDist_translate_x] at h30
        · rwa [crossDist_translate_x] at h02
        · rwa [crossDist_translate_x] at h13
      · obtain ⟨P, h01, h12, h23, h30, h02, h13⟩ :=
          glued_case_2_2_same_zero hL (L - a.1, a.2) (L - b.1, b.2) (L - c.1, c.2) (L - d.1, d.2) ha hb hc hd
            (by rw [crossDist_translate_x]; dsimp [pdist, sqdist] at h1' hcaL ⊢
                rw [show (L - c.1 - 0) ^ 2 + (c.2 - 0) ^ 2 = (c.1 - L) ^ 2 + (c.2 - 0) ^ 2 by ring,
                  show (0 - (L - a.1)) ^ 2 + (0 - a.2) ^ 2 = (L - a.1) ^ 2 + (0 - a.2) ^ 2 by ring]
                exact h1'.trans hcaL)
            (by rw [crossDist_translate_x]; dsimp [pdist, sqdist] at h2' hdbL ⊢
                rw [show (L - d.1 - 0) ^ 2 + (d.2 - 0) ^ 2 = (d.1 - L) ^ 2 + (d.2 - 0) ^ 2 by ring,
                  show (0 - (L - b.1)) ^ 2 + (0 - b.2) ^ 2 = (L - b.1) ^ 2 + (0 - b.2) ^ 2 by ring]
                exact h2'.trans hdbL)
        refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h' : pdist (L - a.1, a.2) (L - b.1, b.2) = pdist a b := by
            dsimp [pdist, sqdist]; rw [show (L - a.1 - (L - b.1)) ^ 2 + (a.2 - b.2) ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 by ring]
          linarith
        · rwa [crossDist_translate_x] at h12
        · have h' : pdist (L - c.1, c.2) (L - d.1, d.2) = pdist c d := by
            dsimp [pdist, sqdist]; rw [show (L - c.1 - (L - d.1)) ^ 2 + (c.2 - d.2) ^ 2 = (c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2 by ring]
          linarith
        · rwa [crossDist_translate_x] at h30
        · rwa [crossDist_translate_x] at h02
        · rwa [crossDist_translate_x] at h13

private lemma pdist_reflect (u v : ℝ × ℝ) : pdist (u.1, -u.2) (v.1, -v.2) = pdist u v := by
  dsimp [pdist, sqdist]; rw [show (-u.2 - -v.2) ^ 2 = (u.2 - v.2) ^ 2 by ring]

lemma gluedPlane_cycl4 {L : ℝ} (hL : 0 ≤ L) :
    MeetsComparison (cycleGraph 4) (GluedPlane L hL) := by
  intro f
  have hy_false : ∀ x : GluedPlane L hL, x.side = false → x.pt.2 ≤ 0 := fun x hx => by
    rcases x with ⟨pt, side, h⟩; dsimp at hx; subst hx; exact h
  have hy_true : ∀ x : GluedPlane L hL, x.side = true → 0 ≤ x.pt.2 := fun x hx => by
    rcases x with ⟨pt, side, h⟩; dsimp at hx; subst hx; exact h
  have hdist_tt : ∀ x y : GluedPlane L hL, x.side = true → y.side = true →
      dist x y = pdist x.pt y.pt := fun x y hx hy => by
    change gluedDist x y = pdist x.pt y.pt
    simp [gluedDist, hx, hy]
  have hdist_ff : ∀ x y : GluedPlane L hL, x.side = false → y.side = false →
      dist x y = pdist x.pt y.pt := fun x y hx hy => by
    change gluedDist x y = pdist x.pt y.pt
    simp [gluedDist, hx, hy]
  have hdist_tf : ∀ x y : GluedPlane L hL, x.side = true → y.side = false →
      dist x y = crossDist L y.pt x.pt := fun x y hx hy => by
    change gluedDist x y = crossDist L y.pt x.pt
    simp [gluedDist, hx, hy]
  have hdist_ft : ∀ x y : GluedPlane L hL, x.side = false → y.side = true →
      dist x y = crossDist L x.pt y.pt := fun x y hx hy => by
    change gluedDist x y = crossDist L x.pt y.pt
    simp [gluedDist, hx, hy]
  let x0 := f 0; let x1 := f 1; let x2 := f 2; let x3 := f 3
  rcases Bool.dichotomy x0.side with h0 | h0 <;>
  rcases Bool.dichotomy x1.side with h1 | h1 <;>
  rcases Bool.dichotomy x2.side with h2 | h2 <;>
  rcases Bool.dichotomy x3.side with h3 | h3
  · -- F, F, F, F
    exact meetsComparison_of_prod2_fin4 ![x0.pt, x1.pt, x2.pt, x3.pt]
      (by rw [hdist_ff x0 x1 h0 h1]; exact le_rfl) (by rw [hdist_ff x1 x2 h1 h2]; exact le_rfl)
      (by rw [hdist_ff x2 x3 h2 h3]; exact le_rfl) (by rw [hdist_ff x3 x0 h3 h0]; exact le_rfl)
      (by rw [hdist_ff x0 x2 h0 h2]; exact le_rfl) (by rw [hdist_ff x1 x3 h1 h3]; exact le_rfl)
  · -- F, F, F, T -> flip side to T, T, T, F (glued_case_3_1 on reflected y)
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_3_1 hL (x0.pt.1, -x0.pt.2) (x1.pt.1, -x1.pt.2) (x2.pt.1, -x2.pt.2) (x3.pt.1, -x3.pt.2)
        (by linarith [hy_false x0 h0]) (by linarith [hy_false x1 h1]) (by linarith [hy_false x2 h2]) (by linarith [hy_true x3 h3])
    exact meetsComparison_of_prod2_fin4 P
      (by rw [hdist_ff x0 x1 h0 h1]; rwa [pdist_reflect] at p01)
      (by rw [hdist_ff x1 x2 h1 h2]; rwa [pdist_reflect] at p12)
      (by rw [dist_comm x2 x3, hdist_tf x3 x2 h3 h2, ← crossDist_reflect]; exact p23)
      (by rw [hdist_tf x3 x0 h3 h0, ← crossDist_reflect]; exact p30)
      (by rw [hdist_ff x0 x2 h0 h2]; rwa [pdist_reflect] at p02)
      (by rw [dist_comm x1 x3, hdist_tf x3 x1 h3 h1, ← crossDist_reflect]; exact p13)
  · -- F, F, T, F -> shift by 1: (x3, x0, x1, x2) has F, F, F, T
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_3_1 hL (x3.pt.1, -x3.pt.2) (x0.pt.1, -x0.pt.2) (x1.pt.1, -x1.pt.2) (x2.pt.1, -x2.pt.2)
        (by linarith [hy_false x3 h3]) (by linarith [hy_false x0 h0]) (by linarith [hy_false x1 h1]) (by linarith [hy_true x2 h2])
    exact meetsComparison_of_prod2_fin4 ![P 1, P 2, P 3, P 0]
      (by rw [hdist_ff x0 x1 h0 h1]; rwa [pdist_reflect] at p12)
      (by rw [dist_comm x1 x2, hdist_tf x2 x1 h2 h1, ← crossDist_reflect]; exact p23)
      (by rw [hdist_tf x2 x3 h2 h3, ← crossDist_reflect]; exact p30)
      (by rw [hdist_ff x3 x0 h3 h0]; rwa [pdist_reflect] at p01)
      (by rw [dist_comm x0 x2, hdist_tf x2 x0 h2 h0, ← crossDist_reflect]; exact p13)
      (by rw [hdist_ff x1 x3 h1 h3]; rw [pdist_reflect] at p02; dsimp; rw [pdist_comm (P 2) (P 0), pdist_comm x1.pt x3.pt]; exact p02)
  · -- F, F, T, T -> shift by 2: (x2, x3, x0, x1) has T, T, F, F (glued_case_2_2)
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_2_2 hL x2.pt x3.pt x0.pt x1.pt (hy_true x2 h2) (hy_true x3 h3) (hy_false x0 h0) (hy_false x1 h1)
    exact meetsComparison_of_prod2_fin4 ![P 2, P 3, P 0, P 1]
      (by rw [hdist_ff x0 x1 h0 h1]; exact p23)
      (by rw [hdist_ft x1 x2 h1 h2]; exact p30)
      (by rw [hdist_tt x2 x3 h2 h3]; exact p01)
      (by rw [hdist_tf x3 x0 h3 h0]; exact p12)
      (by rw [hdist_ft x0 x2 h0 h2]; dsimp; rw [pdist_comm (P 2) (P 0)]; exact p02)
      (by rw [hdist_ft x1 x3 h1 h3]; dsimp; rw [pdist_comm (P 3) (P 1)]; exact p13)
  · -- F, T, F, F -> shift by 2: (x2, x3, x0, x1) has F, F, F, T
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_3_1 hL (x2.pt.1, -x2.pt.2) (x3.pt.1, -x3.pt.2) (x0.pt.1, -x0.pt.2) (x1.pt.1, -x1.pt.2)
        (by linarith [hy_false x2 h2]) (by linarith [hy_false x3 h3]) (by linarith [hy_false x0 h0]) (by linarith [hy_true x1 h1])
    exact meetsComparison_of_prod2_fin4 ![P 2, P 3, P 0, P 1]
      (by rw [dist_comm x0 x1, hdist_tf x1 x0 h1 h0, ← crossDist_reflect]; exact p23)
      (by rw [hdist_tf x1 x2 h1 h2, ← crossDist_reflect]; exact p30)
      (by rw [hdist_ff x2 x3 h2 h3]; rwa [pdist_reflect] at p01)
      (by rw [hdist_ff x3 x0 h3 h0]; rwa [pdist_reflect] at p12)
      (by rw [hdist_ff x0 x2 h0 h2]; rw [pdist_reflect, pdist_comm x2.pt x0.pt] at p02; dsimp; rw [pdist_comm (P 2) (P 0)]; exact p02)
      (by rw [hdist_tf x1 x3 h1 h3, ← crossDist_reflect]; dsimp; rw [pdist_comm (P 3) (P 1)]; exact p13)
  · -- F, T, F, T -> opposite sides! ![x0.pt, x1.pt, x2.pt, x3.pt] works directly
    exact meetsComparison_of_prod2_fin4 ![x0.pt, x1.pt, x2.pt, x3.pt]
      (by rw [hdist_ft x0 x1 h0 h1]; exact pdist_le_crossDist hL (hy_false x0 h0) (hy_true x1 h1))
      (by rw [hdist_tf x1 x2 h1 h2]; dsimp; rw [pdist_comm]; exact pdist_le_crossDist hL (hy_false x2 h2) (hy_true x1 h1))
      (by rw [hdist_ft x2 x3 h2 h3]; exact pdist_le_crossDist hL (hy_false x2 h2) (hy_true x3 h3))
      (by rw [hdist_tf x3 x0 h3 h0]; dsimp; rw [pdist_comm]; exact pdist_le_crossDist hL (hy_false x0 h0) (hy_true x3 h3))
      (by rw [hdist_ff x0 x2 h0 h2]; exact le_rfl)
      (by rw [hdist_tt x1 x3 h1 h3]; exact le_rfl)
  · -- F, T, T, F -> shift by 1: (x1, x2, x3, x0) has T, T, F, F
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_2_2 hL x1.pt x2.pt x3.pt x0.pt (hy_true x1 h1) (hy_true x2 h2) (hy_false x3 h3) (hy_false x0 h0)
    exact meetsComparison_of_prod2_fin4 ![P 3, P 0, P 1, P 2]
      (by rw [hdist_ft x0 x1 h0 h1]; exact p30)
      (by rw [hdist_tt x1 x2 h1 h2]; exact p01)
      (by rw [hdist_tf x2 x3 h2 h3]; exact p12)
      (by rw [hdist_ff x3 x0 h3 h0]; exact p23)
      (by rw [hdist_ft x0 x2 h0 h2]; dsimp; rw [pdist_comm (P 3) (P 1)]; exact p13)
      (by rw [hdist_tf x1 x3 h1 h3]; exact p02)
  · -- F, T, T, T -> shift by 1: (x1, x2, x3, x0) has T, T, T, F
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_3_1 hL x1.pt x2.pt x3.pt x0.pt (hy_true x1 h1) (hy_true x2 h2) (hy_true x3 h3) (hy_false x0 h0)
    exact meetsComparison_of_prod2_fin4 ![P 3, P 0, P 1, P 2]
      (by rw [hdist_ft x0 x1 h0 h1]; exact p30)
      (by rw [hdist_tt x1 x2 h1 h2]; exact p01)
      (by rw [hdist_tt x2 x3 h2 h3]; exact p12)
      (by rw [hdist_tf x3 x0 h3 h0]; exact p23)
      (by rw [hdist_ft x0 x2 h0 h2]; dsimp; rw [pdist_comm (P 3) (P 1)]; exact p13)
      (by rw [hdist_tt x1 x3 h1 h3]; exact p02)
  · -- T, F, F, F -> shift by 3: (x1, x2, x3, x0) has F, F, F, T
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_3_1 hL (x1.pt.1, -x1.pt.2) (x2.pt.1, -x2.pt.2) (x3.pt.1, -x3.pt.2) (x0.pt.1, -x0.pt.2)
        (by linarith [hy_false x1 h1]) (by linarith [hy_false x2 h2]) (by linarith [hy_false x3 h3]) (by linarith [hy_true x0 h0])
    exact meetsComparison_of_prod2_fin4 ![P 3, P 0, P 1, P 2]
      (by rw [hdist_tf x0 x1 h0 h1, ← crossDist_reflect]; exact p30)
      (by rw [hdist_ff x1 x2 h1 h2]; rwa [pdist_reflect] at p01)
      (by rw [hdist_ff x2 x3 h2 h3]; rwa [pdist_reflect] at p12)
      (by rw [dist_comm x3 x0, hdist_tf x0 x3 h0 h3, ← crossDist_reflect]; exact p23)
      (by rw [hdist_tf x0 x2 h0 h2, ← crossDist_reflect]; dsimp; rw [pdist_comm (P 3) (P 1)]; exact p13)
      (by rw [hdist_ff x1 x3 h1 h3]; rwa [pdist_reflect] at p02)
  · -- T, F, F, T -> shift by 3: (x3, x0, x1, x2) has T, T, F, F
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_2_2 hL x3.pt x0.pt x1.pt x2.pt (hy_true x3 h3) (hy_true x0 h0) (hy_false x1 h1) (hy_false x2 h2)
    exact meetsComparison_of_prod2_fin4 ![P 1, P 2, P 3, P 0]
      (by rw [hdist_tf x0 x1 h0 h1]; exact p12)
      (by rw [hdist_ff x1 x2 h1 h2]; exact p23)
      (by rw [hdist_ft x2 x3 h2 h3]; exact p30)
      (by rw [hdist_tt x3 x0 h3 h0]; exact p01)
      (by rw [hdist_tf x0 x2 h0 h2]; exact p13)
      (by rw [hdist_ft x1 x3 h1 h3]; dsimp; rw [pdist_comm (P 2) (P 0)]; exact p02)
  · -- T, F, T, F -> opposite sides!
    exact meetsComparison_of_prod2_fin4 ![x0.pt, x1.pt, x2.pt, x3.pt]
      (by rw [hdist_tf x0 x1 h0 h1]; dsimp; rw [pdist_comm]; exact pdist_le_crossDist hL (hy_false x1 h1) (hy_true x0 h0))
      (by rw [hdist_ft x1 x2 h1 h2]; exact pdist_le_crossDist hL (hy_false x1 h1) (hy_true x2 h2))
      (by rw [hdist_tf x2 x3 h2 h3]; dsimp; rw [pdist_comm]; exact pdist_le_crossDist hL (hy_false x3 h3) (hy_true x2 h2))
      (by rw [hdist_ft x3 x0 h3 h0]; exact pdist_le_crossDist hL (hy_false x3 h3) (hy_true x0 h0))
      (by rw [hdist_tt x0 x2 h0 h2]; exact le_rfl)
      (by rw [hdist_ff x1 x3 h1 h3]; exact le_rfl)
  · -- T, F, T, T -> shift by 2: (x2, x3, x0, x1) has T, T, T, F
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_3_1 hL x2.pt x3.pt x0.pt x1.pt (hy_true x2 h2) (hy_true x3 h3) (hy_true x0 h0) (hy_false x1 h1)
    exact meetsComparison_of_prod2_fin4 ![P 2, P 3, P 0, P 1]
      (by rw [hdist_tf x0 x1 h0 h1]; exact p23)
      (by rw [hdist_ft x1 x2 h1 h2]; exact p30)
      (by rw [hdist_tt x2 x3 h2 h3]; exact p01)
      (by rw [hdist_tt x3 x0 h3 h0]; exact p12)
      (by change dist x0 x2 ≤ pdist (P 2) (P 0); rw [hdist_tt x0 x2 h0 h2, pdist_comm (P 2) (P 0), pdist_comm x0.pt x2.pt]; exact p02)
      (by rw [hdist_ft x1 x3 h1 h3]; dsimp; rw [pdist_comm (P 3) (P 1)]; exact p13)
  · -- T, T, F, F -> glued_case_2_2 directly
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_2_2 hL x0.pt x1.pt x2.pt x3.pt (hy_true x0 h0) (hy_true x1 h1) (hy_false x2 h2) (hy_false x3 h3)
    exact meetsComparison_of_prod2_fin4 P
      (by rw [hdist_tt x0 x1 h0 h1]; exact p01)
      (by rw [hdist_tf x1 x2 h1 h2]; exact p12)
      (by rw [hdist_ff x2 x3 h2 h3]; exact p23)
      (by rw [hdist_ft x3 x0 h3 h0]; exact p30)
      (by rw [hdist_tf x0 x2 h0 h2]; exact p02)
      (by rw [hdist_tf x1 x3 h1 h3]; exact p13)
  · -- T, T, F, T -> shift by 3: (x3, x0, x1, x2) has T, T, T, F
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_3_1 hL x3.pt x0.pt x1.pt x2.pt (hy_true x3 h3) (hy_true x0 h0) (hy_true x1 h1) (hy_false x2 h2)
    exact meetsComparison_of_prod2_fin4 ![P 1, P 2, P 3, P 0]
      (by rw [hdist_tt x0 x1 h0 h1]; exact p12)
      (by rw [hdist_tf x1 x2 h1 h2]; exact p23)
      (by rw [hdist_ft x2 x3 h2 h3]; exact p30)
      (by rw [hdist_tt x3 x0 h3 h0]; exact p01)
      (by rw [hdist_tf x0 x2 h0 h2]; exact p13)
      (by change dist x1 x3 ≤ pdist (P 2) (P 0); rw [hdist_tt x1 x3 h1 h3, pdist_comm (P 2) (P 0), pdist_comm x1.pt x3.pt]; exact p02)
  · -- T, T, T, F -> glued_case_3_1 directly
    obtain ⟨P, p01, p12, p23, p30, p02, p13⟩ :=
      glued_case_3_1 hL x0.pt x1.pt x2.pt x3.pt (hy_true x0 h0) (hy_true x1 h1) (hy_true x2 h2) (hy_false x3 h3)
    exact meetsComparison_of_prod2_fin4 P
      (by rw [hdist_tt x0 x1 h0 h1]; exact p01)
      (by rw [hdist_tt x1 x2 h1 h2]; exact p12)
      (by rw [hdist_tf x2 x3 h2 h3]; exact p23)
      (by rw [hdist_ft x3 x0 h3 h0]; exact p30)
      (by rw [hdist_tt x0 x2 h0 h2]; exact p02)
      (by rw [hdist_tf x1 x3 h1 h3]; exact p13)
  · -- T, T, T, T
    exact meetsComparison_of_prod2_fin4 ![x0.pt, x1.pt, x2.pt, x3.pt]
      (by rw [hdist_tt x0 x1 h0 h1]; exact le_rfl) (by rw [hdist_tt x1 x2 h1 h2]; exact le_rfl)
      (by rw [hdist_tt x2 x3 h2 h3]; exact le_rfl) (by rw [hdist_tt x3 x0 h3 h0]; exact le_rfl)
      (by rw [hdist_tt x0 x2 h0 h2]; exact le_rfl) (by rw [hdist_tt x1 x3 h1 h3]; exact le_rfl)

private def IsGoodConvexNGon {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  IsConvexNGon P ∧
  ∀ i j k : Fin n, i < j → j < k →
    ((P j - P i).1 * (P k - P j).1 + (P j - P i).2 * (P k - P j).2 =
      -(pdist (P i) (P j) * pdist (P j) (P k))) →
    P j = P i ∨ P k = P j

private lemma isConvexNGon_rigid {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : IsConvexNGon P)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (t : ℝ × ℝ) :
    IsConvexNGon (fun i => (c * (P i).1 - s * (P i).2 + t.1, s * (P i).1 + c * (P i).2 + t.2)) := by
  intro i j k hij hjk
  have h := hP i j k hij hjk
  dsimp [cross] at h ⊢
  have hid : (c * (P j).1 - s * (P j).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) *
      (s * (P k).1 + c * (P k).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) -
      (s * (P j).1 + c * (P j).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) *
      (c * (P k).1 - s * (P k).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) =
      (c ^ 2 + s ^ 2) * (((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P i).1)) := by ring
  rw [hid, hcs, one_mul]; exact h

private lemma pdist_rigid {a b : ℝ × ℝ} (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (t : ℝ × ℝ) :
    pdist (c * a.1 - s * a.2 + t.1, s * a.1 + c * a.2 + t.2)
      (c * b.1 - s * b.2 + t.1, s * b.1 + c * b.2 + t.2) = pdist a b := by
  dsimp [pdist, sqdist]
  have hid : (c * a.1 - s * a.2 + t.1 - (c * b.1 - s * b.2 + t.1)) ^ 2 +
      (s * a.1 + c * a.2 + t.2 - (s * b.1 + c * b.2 + t.2)) ^ 2 =
      (c ^ 2 + s ^ 2) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by ring
  rw [hid, hcs, one_mul]

private lemma isConvexNGon_collinear_x {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x) :
    IsConvexNGon (fun i => (x i, 0)) := by
  intro i j k _ _
  dsimp [cross]; ring_nf; exact le_rfl

private lemma fin_sub_lt_of_lt {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < (j - i).val ∧ (j - i).val < (k - i).val := by
  rw [Fin.coe_sub_iff_le.mpr (le_of_lt hij), Fin.coe_sub_iff_le.mpr (le_of_lt (lt_trans hij hjk))]
  have h1 : i.val < j.val := hij
  have h2 : j.val < k.val := hjk
  omega

set_option maxHeartbeats 1200000 in
private lemma straighten_one_step {n : ℕ} (hn : 3 ≤ n) (P : Fin n → ℝ × ℝ) (hP : IsGoodConvexNGon P)
    (h_chain : ∀ i j m l : Fin n, i < j → j ≤ m → m < l → 0 ≤ cross (P j - P i) (P l - P m))
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
    ∃ P' : Fin n → ℝ × ℝ,
      IsGoodConvexNGon P' ∧
      (∀ i j m l : Fin n, i < j → j ≤ m → m < l → 0 ≤ cross (P' j - P' i) (P' l - P' m)) ∧
      (∀ i : Fin n, i.val ≤ k → P' i = P i) ∧
      (∀ i j : Fin n, pdist (P' i) (P' j) ≥ pdist (P i) (P j)) ∧
      (∀ i j : Fin n, i.val ≤ k → j.val ≤ k → pdist (P' i) (P' j) = pdist (P i) (P j)) ∧
      (∀ i j : Fin n, k ≤ i.val → k ≤ j.val → pdist (P' i) (P' j) = pdist (P i) (P j)) ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n),
        pdist (P' i) (P' ⟨i.val + 1, hi⟩) = pdist (P i) (P ⟨i.val + 1, hi⟩)) ∧
      (0 ≤ (P' ⟨k - 1, by omega⟩ - P' ⟨k, by omega⟩).1 * (P' ⟨k, by omega⟩ - P' ⟨k + 1, by omega⟩).1 +
           (P' ⟨k - 1, by omega⟩ - P' ⟨k, by omega⟩).2 * (P' ⟨k, by omega⟩ - P' ⟨k + 1, by omega⟩).2 ∧
       cross (P' ⟨k, by omega⟩ - P' ⟨k - 1, by omega⟩) (P' ⟨k + 1, by omega⟩ - P' ⟨k, by omega⟩) = 0) := by
  let fk : Fin n := ⟨k, by omega⟩
  let fkm1 : Fin n := ⟨k - 1, by omega⟩
  let fkp1 : Fin n := ⟨k + 1, by omega⟩
  have h_lt1 : fkm1 < fk := Nat.sub_lt hk1 zero_lt_one
  have h_lt2 : fk < fkp1 := Nat.lt_succ_self k
  let u : ℝ × ℝ := P fk - P fkm1
  let v : ℝ × ℝ := P fkp1 - P fk
  let nu : ℝ := pdist (P fkm1) (P fk)
  let nv : ℝ := pdist (P fk) (P fkp1)
  by_cases hzero : nu = 0 ∨ nv = 0
  · refine ⟨P, hP, h_chain, fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ => rfl, ?_⟩
    rcases hzero with hu0 | hv0
    · have hsq : sqdist (P fkm1) (P fk) = 0 := by dsimp [nu] at hu0; rw [← sq_pdist, hu0, zero_pow (by norm_num)]
      dsimp [sqdist] at hsq
      have heq1 : (P fkm1).1 = (P fk).1 := by nlinarith [sq_nonneg ((P fkm1).1 - (P fk).1), sq_nonneg ((P fkm1).2 - (P fk).2)]
      have heq2 : (P fkm1).2 = (P fk).2 := by nlinarith [sq_nonneg ((P fkm1).1 - (P fk).1), sq_nonneg ((P fkm1).2 - (P fk).2)]
      constructor
      · change 0 ≤ ((P fkm1 - P fk).1 * (P fk - P fkp1).1 + (P fkm1 - P fk).2 * (P fk - P fkp1).2)
        dsimp; rw [heq1, heq2]; simp
      · change cross (P fk - P fkm1) (P fkp1 - P fk) = 0
        dsimp [cross]; rw [heq1, heq2]; ring
    · have hsq : sqdist (P fk) (P fkp1) = 0 := by dsimp [nv] at hv0; rw [← sq_pdist, hv0, zero_pow (by norm_num)]
      dsimp [sqdist] at hsq
      have heq1 : (P fk).1 = (P fkp1).1 := by nlinarith [sq_nonneg ((P fk).1 - (P fkp1).1), sq_nonneg ((P fk).2 - (P fkp1).2)]
      have heq2 : (P fk).2 = (P fkp1).2 := by nlinarith [sq_nonneg ((P fk).1 - (P fkp1).1), sq_nonneg ((P fk).2 - (P fkp1).2)]
      constructor
      · change 0 ≤ ((P fkm1 - P fk).1 * (P fk - P fkp1).1 + (P fkm1 - P fk).2 * (P fk - P fkp1).2)
        dsimp; rw [heq1, heq2]; simp
      · change cross (P fk - P fkm1) (P fkp1 - P fk) = 0
        dsimp [cross]; rw [heq1, heq2]; ring
  · push_neg at hzero
    have hnu_pos : 0 < nu := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hzero.1)
    have hnv_pos : 0 < nv := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hzero.2)
    -- Rotate P j (j > k) around P fk so that v' = (nv / nu) * u!
    -- Specifically, c = (u.1 * v.1 + u.2 * v.2) / (nu * nv), s = (u.1 * v.2 - u.2 * v.1) / (nu * nv)
    -- Then CW rotation by (c, s) sends v to (c * v.1 + s * v.2, -s * v.1 + c * v.2) = (nv / nu) * u!
    let c : ℝ := (u.1 * v.1 + u.2 * v.2) / (nu * nv)
    let s : ℝ := (v.1 * u.2 - v.2 * u.1) / (nu * nv)
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by
        dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
      have hv_sq : v.1 ^ 2 + v.2 ^ 2 = nv ^ 2 := by
        dsimp [nv, v]; rw [sq_pdist]; dsimp [sqdist]; ring
      have hden : nu * nv ≠ 0 := ne_of_gt (mul_pos hnu_pos hnv_pos)
      field_simp
      rw [show (u.1 * v.1 + u.2 * v.2) ^ 2 + (v.1 * u.2 - u.1 * v.2) ^ 2 =
        (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) by ring, hu_sq, hv_sq]
    let rot : ℝ × ℝ → ℝ × ℝ := fun w => (c * w.1 - s * w.2, s * w.1 + c * w.2)
    have hrot_v : rot v = ((nv / nu) * u.1, (nv / nu) * u.2) := by
      dsimp [rot, c, s]
      have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by
        dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
      have hv_sq : v.1 ^ 2 + v.2 ^ 2 = nv ^ 2 := by
        dsimp [nv, v]; rw [sq_pdist]; dsimp [sqdist]; ring
      have hnu' : nu ≠ 0 := ne_of_gt hnu_pos
      have hnv' : nv ≠ 0 := ne_of_gt hnv_pos
      ext <;> dsimp
      · field_simp; rw [← hv_sq]; ring
      · field_simp; rw [← hv_sq]; ring
    let P' : Fin n → ℝ × ℝ := fun i =>
      if i.val ≤ k then P i else P fk + rot (P i - P fk)
    have hcr_uv : 0 ≤ cross u v := by
      have hsub := fin_sub_lt_of_lt (i := fkm1) (j := fk) (k := fkp1) (by dsimp [fkm1, fk]; omega) (by dsimp [fk, fkp1]; omega)
      have h := hP.1 fkm1 fk fkp1 hsub.1 hsub.2
      dsimp [cross, u, v, fkm1, fk, fkp1] at h ⊢
      linarith [show ((P fk).1 - (P fkm1).1) * ((P fkp1).2 - (P fkm1).2) -
        ((P fk).2 - (P fkm1).2) * ((P fkp1).1 - (P fkm1).1) =
        ((P fk).1 - (P fkm1).1) * ((P fkp1).2 - (P fk).2) -
        ((P fk).2 - (P fkm1).2) * ((P fkp1).1 - (P fk).1) by ring]
    have hs_le : s ≤ 0 := by
      dsimp [s, cross] at hcr_uv ⊢
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (le_of_lt hnu_pos) (le_of_lt hnv_pos))
    have hsin_diff : ∀ a b : ℝ × ℝ,
        0 ≤ cross a u → 0 ≤ cross v b → 0 ≤ cross a b → 0 ≤ cross u b → 0 ≤ cross a v →
        cross u v * (a.1 * b.1 + a.2 * b.2) ≤ (u.1 * v.1 + u.2 * v.2) * cross a b := by
      intro a b hau hvb hab hub hav
      by_cases h0 : cross u v = 0
      · rw [h0, zero_mul]
        have heq_v : (v.1, v.2) = (-(nv / nu) * u.1, -(nv / nu) * u.2) ∨
            (v.1, v.2) = ((nv / nu) * u.1, (nv / nu) * u.2) := by
          have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 = (nu * nv) ^ 2 := by
            have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
            have hv_sq : v.1 ^ 2 + v.2 ^ 2 = nv ^ 2 := by dsimp [nv, v]; rw [sq_pdist]; dsimp [sqdist]; ring
            dsimp [cross] at h0
            nlinarith [show (u.1 * v.1 + u.2 * v.2) ^ 2 + (u.1 * v.2 - u.2 * v.1) ^ 2 =
              (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) by ring]
          rcases eq_or_eq_neg_of_sq_eq_sq (u.1 * v.1 + u.2 * v.2) (nu * nv) (by linarith) with hpos | hneg
          · right
            have hnu' : nu ≠ 0 := ne_of_gt hnu_pos
            have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
            have hv_sq : v.1 ^ 2 + v.2 ^ 2 = nv ^ 2 := by dsimp [nv, v]; rw [sq_pdist]; dsimp [sqdist]; ring
            dsimp [cross] at h0
            have h1 : nu ^ 2 * v.1 = nu * nv * u.1 := by
              rw [← hu_sq]; linear_combination u.1 * hpos - u.2 * h0
            have h2 : nu ^ 2 * v.2 = nu * nv * u.2 := by
              rw [← hu_sq]; linear_combination u.2 * hpos + u.1 * h0
            ext <;> [apply mul_left_cancel₀ (pow_ne_zero 2 hnu'); apply mul_left_cancel₀ (pow_ne_zero 2 hnu')]
            · calc nu ^ 2 * v.1 = nu * nv * u.1 := h1
                _ = nu ^ 2 * (nv / nu * u.1) := by field_simp
            · calc nu ^ 2 * v.2 = nu * nv * u.2 := h2
                _ = nu ^ 2 * (nv / nu * u.2) := by field_simp
          · left
            have hnu' : nu ≠ 0 := ne_of_gt hnu_pos
            have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
            have hv_sq : v.1 ^ 2 + v.2 ^ 2 = nv ^ 2 := by dsimp [nv, v]; rw [sq_pdist]; dsimp [sqdist]; ring
            dsimp [cross] at h0
            have h1 : nu ^ 2 * v.1 = -(nu * nv * u.1) := by
              rw [← hu_sq]; linear_combination u.1 * hneg - u.2 * h0
            have h2 : nu ^ 2 * v.2 = -(nu * nv * u.2) := by
              rw [← hu_sq]; linear_combination u.2 * hneg + u.1 * h0
            ext <;> [apply mul_left_cancel₀ (pow_ne_zero 2 hnu'); apply mul_left_cancel₀ (pow_ne_zero 2 hnu')]
            · calc nu ^ 2 * v.1 = -(nu * nv * u.1) := h1
                _ = nu ^ 2 * (-(nv / nu) * u.1) := by field_simp
            · calc nu ^ 2 * v.2 = -(nu * nv * u.2) := h2
                _ = nu ^ 2 * (-(nv / nu) * u.2) := by field_simp
        rcases heq_v with hv_neg | hv_pos
        · have h1 : (v.1, v.2) = (-(nv / nu) * u.1, -(nv / nu) * u.2) := hv_neg
          have hv1 : v.1 = -(nv / nu) * u.1 := congrArg Prod.fst h1
          have hv2 : v.2 = -(nv / nu) * u.2 := congrArg Prod.snd h1
          dsimp [cross] at hav hvb
          rw [hv1, hv2] at hav hvb
          have h_au : cross a u = 0 := by
            have hle : (nv / nu) * cross a u ≤ 0 := by
              dsimp [cross] at hav ⊢
              linarith [show a.1 * (-(nv / nu) * u.2) - a.2 * (-(nv / nu) * u.1) = -(nv / nu * (a.1 * u.2 - a.2 * u.1)) by ring]
            exact le_antisymm (by nlinarith [div_pos hnv_pos hnu_pos]) hau
          have h_ub : cross u b = 0 := by
            have hle : (nv / nu) * cross u b ≤ 0 := by
              dsimp [cross] at hvb ⊢
              linarith [show -(nv / nu) * u.1 * b.2 - -(nv / nu) * u.2 * b.1 = -(nv / nu * (u.1 * b.2 - u.2 * b.1)) by ring]
            exact le_antisymm (by nlinarith [div_pos hnv_pos hnu_pos]) hub
          have hnu' : nu ≠ 0 := ne_of_gt hnu_pos
          have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
          have h_ab0 : cross a b = 0 := by
            dsimp [cross] at h_au h_ub ⊢
            have : nu ^ 2 * (a.1 * b.2 - a.2 * b.1) = 0 := by
              rw [← hu_sq]
              calc (u.1 ^ 2 + u.2 ^ 2) * (a.1 * b.2 - a.2 * b.1)
                  = (a.1 * u.2 - a.2 * u.1) * (b.1 * u.1 + b.2 * u.2) + (a.1 * u.1 + a.2 * u.2) * (u.1 * b.2 - u.2 * b.1) := by ring
                _ = 0 := by rw [h_au, h_ub]; ring
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h (pow_ne_zero 2 hnu')
            · exact h
          rw [h_ab0, mul_zero]
        · have h1 : (v.1, v.2) = ((nv / nu) * u.1, (nv / nu) * u.2) := hv_pos
          have hv1 : v.1 = (nv / nu) * u.1 := congrArg Prod.fst h1
          have hv2 : v.2 = (nv / nu) * u.2 := congrArg Prod.snd h1
          rw [hv1, hv2]
          have : u.1 * ((nv / nu) * u.1) + u.2 * ((nv / nu) * u.2) = (nv / nu) * (u.1 ^ 2 + u.2 ^ 2) := by ring
          rw [this]; exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hnv_pos) (le_of_lt hnu_pos)) (by positivity)) hab
      · have h_pos : 0 < cross u v := lt_of_le_of_ne hcr_uv (Ne.symm h0)
        let h := cross u v; let p := cross a v; let q := cross a u; let r := cross v b; let t := cross u b
        have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
        have hv_sq : v.1 ^ 2 + v.2 ^ 2 = nv ^ 2 := by dsimp [nv, v]; rw [sq_pdist]; dsimp [sqdist]; ring
        have h_plucker : h * cross a b = p * t - q * r := by
          dsimp [h, p, q, r, t, cross]; ring
        have h_pt_qr : q * r ≤ p * t := by
          have : 0 ≤ h * cross a b := mul_nonneg (le_of_lt h_pos) hab
          linarith
        have h_id : h * ((u.1 * v.1 + u.2 * v.2) * cross a b - h * (a.1 * b.1 + a.2 * b.2)) =
            p * r * nu ^ 2 + q * t * nv ^ 2 - 2 * q * r * (u.1 * v.1 + u.2 * v.2) := by
          rw [← hu_sq, ← hv_sq]
          dsimp [h, p, q, r, t, cross]; ring
        have h_rhs : 0 ≤ p * r * nu ^ 2 + q * t * nv ^ 2 - 2 * q * r * (u.1 * v.1 + u.2 * v.2) := by
          have hcs_uv : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ nu ^ 2 * nv ^ 2 := by
            rw [← hu_sq, ← hv_sq]; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
          have h_sum_nn : 0 ≤ p * r * nu ^ 2 + q * t * nv ^ 2 := by positivity
          have h_sq_ge : (2 * q * r * (u.1 * v.1 + u.2 * v.2)) ^ 2 ≤ (p * r * nu ^ 2 + q * t * nv ^ 2) ^ 2 := by
            have h1 : (2 * q * r * (u.1 * v.1 + u.2 * v.2)) ^ 2 ≤ 4 * (q * r) ^ 2 * nu ^ 2 * nv ^ 2 := by
              have : 0 ≤ 4 * (q * r) ^ 2 := by positivity
              nlinarith
            have h2 : 4 * (q * r) ^ 2 * nu ^ 2 * nv ^ 2 ≤ 4 * (p * t) * (q * r) * nu ^ 2 * nv ^ 2 := by
              have : 0 ≤ 4 * (q * r) * nu ^ 2 * nv ^ 2 := by positivity
              nlinarith
            have h3 : 4 * (p * t) * (q * r) * nu ^ 2 * nv ^ 2 ≤ (p * r * nu ^ 2 + q * t * nv ^ 2) ^ 2 := by
              nlinarith [sq_nonneg (p * r * nu ^ 2 - q * t * nv ^ 2)]
            linarith
          nlinarith
        have h_mul : 0 ≤ h * ((u.1 * v.1 + u.2 * v.2) * cross a b - h * (a.1 * b.1 + a.2 * b.2)) := by
          rw [h_id]; exact h_rhs
        exact le_of_mul_le_mul_left (by linarith) h_pos
    have hrot_cross_dot : ∀ a b : ℝ × ℝ,
        0 ≤ cross a u → 0 ≤ cross v b → 0 ≤ cross a b → 0 ≤ cross u b → 0 ≤ cross a v →
        0 ≤ cross a (rot b) ∧ a.1 * b.1 + a.2 * b.2 ≤ a.1 * (rot b).1 + a.2 * (rot b).2 := by
      intro a b hau hvb hab hub hav
      have hsd := hsin_diff a b hau hvb hab hub hav
      have hden_pos : 0 < nu * nv := mul_pos hnu_pos hnv_pos
      have hcr_id : nu * nv * cross a (rot b) =
          (u.1 * v.1 + u.2 * v.2) * cross a b - cross u v * (a.1 * b.1 + a.2 * b.2) := by
        dsimp [rot, c, s, cross]; field_simp [ne_of_gt hden_pos]; ring
      have hdt_id : nu * nv * ((a.1 * (rot b).1 + a.2 * (rot b).2) - (a.1 * b.1 + a.2 * b.2)) =
          (u.1 * v.1 + u.2 * v.2 - nu * nv) * (a.1 * b.1 + a.2 * b.2) + cross u v * cross a b := by
        dsimp [rot, c, s, cross]; field_simp [ne_of_gt hden_pos]; ring
      constructor
      · exact le_of_mul_le_mul_left (by rw [mul_zero, hcr_id]; linarith) hden_pos
      · have h_nonneg : 0 ≤ (u.1 * v.1 + u.2 * v.2 - nu * nv) * (a.1 * b.1 + a.2 * b.2) + cross u v * cross a b := by
          have hcs_uv : |u.1 * v.1 + u.2 * v.2| ≤ nu * nv := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ nu * nv), ← Real.sqrt_sq_eq_abs]
            apply Real.sqrt_le_sqrt
            have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
            have hv_sq : v.1 ^ 2 + v.2 ^ 2 = nv ^ 2 := by dsimp [nv, v]; rw [sq_pdist]; dsimp [sqdist]; ring
            rw [mul_pow, ← hu_sq, ← hv_sq]; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
          rcases le_or_gt (a.1 * b.1 + a.2 * b.2) 0 with hdot | hdot
          · have h1 : u.1 * v.1 + u.2 * v.2 - nu * nv ≤ 0 := by linarith [le_abs_self (u.1 * v.1 + u.2 * v.2)]
            nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 hdot, mul_nonneg hcr_uv hab]
          · have h_plus : 0 ≤ nu * nv + (u.1 * v.1 + u.2 * v.2) := by linarith [neg_le_abs (u.1 * v.1 + u.2 * v.2)]
            rcases eq_or_lt_of_le h_plus with h0 | h_plus_pos
            · have huv_neg : u.1 * v.1 + u.2 * v.2 = -(nu * nv) := by linarith
              exfalso
              have h_bad := hP.2 fkm1 fk fkp1 h_lt1 h_lt2
              dsimp [u, v, nu, nv] at huv_neg
              rcases h_bad huv_neg with h_eq1 | h_eq2
              · have : nu = 0 := by dsimp [nu]; rw [h_eq1, pdist_self]
                exact hzero.1 this
              · have : nv = 0 := by dsimp [nv]; rw [h_eq2, pdist_self]
                exact hzero.2 this
            · have h_mul_id : (nu * nv + (u.1 * v.1 + u.2 * v.2)) *
                  ((u.1 * v.1 + u.2 * v.2 - nu * nv) * (a.1 * b.1 + a.2 * b.2) + cross u v * cross a b) =
                  cross u v * ((nu * nv + (u.1 * v.1 + u.2 * v.2)) * cross a b - cross u v * (a.1 * b.1 + a.2 * b.2)) := by
                have hu_sq : u.1 ^ 2 + u.2 ^ 2 = nu ^ 2 := by dsimp [nu, u]; rw [sq_pdist]; dsimp [sqdist]; ring
                have hv_sq : v.1 ^ 2 + v.2 ^ 2 = nv ^ 2 := by dsimp [nv, v]; rw [sq_pdist]; dsimp [sqdist]; ring
                have h_pyth : (u.1 * v.1 + u.2 * v.2) ^ 2 + cross u v ^ 2 = (nu * nv) ^ 2 := by
                  rw [mul_pow, ← hu_sq, ← hv_sq]; dsimp [cross]; ring
                dsimp [cross] at h_pyth ⊢; linear_combination (a.1 * b.1 + a.2 * b.2) * h_pyth
              have h_inner : 0 ≤ (nu * nv + (u.1 * v.1 + u.2 * v.2)) * cross a b - cross u v * (a.1 * b.1 + a.2 * b.2) := by
                have : 0 ≤ nu * nv * cross a b := mul_nonneg (le_of_lt hden_pos) hab
                linarith
              exact le_of_mul_le_mul_left (by rw [mul_zero, h_mul_id]; exact mul_nonneg hcr_uv h_inner) h_plus_pos
        exact le_of_mul_le_mul_left (by rw [← sub_nonneg, ← mul_sub, hdt_id]; exact h_nonneg) hden_pos
    have h_cross_ordered : ∀ i j m : Fin n, i < j → j < m → 0 ≤ cross (P j - P i) (P m - P i) := by
      intro i j m hij hjm
      have hsub := fin_sub_lt_of_lt hij hjm
      exact hP.1 i j m hsub.1 hsub.2
    have h_pair_dist : ∀ i j : Fin n, pdist (P i) (P j) ≤ pdist (P' i) (P' j) := by
      intro i j
      wlog hij : i ≤ j generalizing i j
      · rw [pdist_comm (P i) (P j), pdist_comm (P' i) (P' j)]
        exact this j i (le_of_not_ge hij)
      by_cases hjk : j.val ≤ k
      · have hik : i.val ≤ k := le_trans hij hjk
        dsimp [P']; rw [if_pos hik, if_pos hjk]
      · by_cases hik : k ≤ i.val
        · dsimp [P']
          rcases eq_or_lt_of_le hik with rfl_ik | hik_gt
          · rw [if_pos (by omega), if_neg hjk]
            have h1 : P' i = P fk + rot (P i - P fk) := by
              have : i = fk := Fin.ext rfl_ik.symm
              dsimp [P']; rw [if_pos (by omega), this, sub_self]; simp [rot]
            dsimp [pdist, sqdist]
            have h_id : ((P i).1 - ((P fk).1 + (rot (P j - P fk)).1)) ^ 2 +
                ((P i).2 - ((P fk).2 + (rot (P j - P fk)).2)) ^ 2 =
                ((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2 := by
              have : i = fk := Fin.ext rfl_ik.symm
              rw [this]; dsimp [rot]
              calc ((P fk).1 - ((P fk).1 + (c * ((P j).1 - (P fk).1) - s * ((P j).2 - (P fk).2)))) ^ 2 +
                  ((P fk).2 - ((P fk).2 + (s * ((P j).1 - (P fk).1) + c * ((P j).2 - (P fk).2)))) ^ 2
                  = (c ^ 2 + s ^ 2) * (((P fk).1 - (P j).1) ^ 2 + ((P fk).2 - (P j).2) ^ 2) := by ring
                _ = ((P fk).1 - (P j).1) ^ 2 + ((P fk).2 - (P j).2) ^ 2 := by rw [hcs, one_mul]
            rw [h_id]
          · rw [if_neg (by omega), if_neg hjk]
            dsimp [pdist, sqdist]
            have h_id : ((P fk).1 + (rot (P i - P fk)).1 - ((P fk).1 + (rot (P j - P fk)).1)) ^ 2 +
                ((P fk).2 + (rot (P i - P fk)).2 - ((P fk).2 + (rot (P j - P fk)).2)) ^ 2 =
                ((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2 := by
              dsimp [rot]
              calc ((P fk).1 + (c * ((P i).1 - (P fk).1) - s * ((P i).2 - (P fk).2)) -
                    ((P fk).1 + (c * ((P j).1 - (P fk).1) - s * ((P j).2 - (P fk).2)))) ^ 2 +
                  ((P fk).2 + (s * ((P i).1 - (P fk).1) + c * ((P i).2 - (P fk).2)) -
                    ((P fk).2 + (s * ((P j).1 - (P fk).1) + c * ((P j).2 - (P fk).2)))) ^ 2
                  = (c ^ 2 + s ^ 2) * (((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2) := by ring
                _ = ((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2 := by rw [hcs, one_mul]
            rw [h_id]
        · have hi_lt_k : i < fk := by change (i : ℕ) < (fk : ℕ); dsimp [fk]; omega
          have hk_lt_j : fk < j := by change (fk : ℕ) < (j : ℕ); dsimp [fk]; omega
          dsimp [P']; rw [if_pos (show i.val ≤ k by exact le_of_lt hi_lt_k), if_neg hjk]
          let a := P fk - P i
          let b := P j - P fk
          have hau : 0 ≤ cross a u := by
            rcases eq_or_lt_of_le (show i ≤ fkm1 by change (i : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; omega) with rfl | hlt
            · dsimp [a, u, cross]; ring_nf; exact le_rfl
            · have h := h_cross_ordered i fkm1 fk hlt h_lt1
              dsimp [a, u, cross] at h ⊢; linarith
          have hvb : 0 ≤ cross v b := by
            rcases eq_or_lt_of_le (show fkp1 ≤ j by change (fkp1 : ℕ) ≤ (j : ℕ); dsimp [fkp1]; omega) with rfl | hlt
            · dsimp [v, b, cross]; ring_nf; exact le_rfl
            · have h := h_cross_ordered fk fkp1 j h_lt2 hlt
              dsimp [v, b, cross] at h ⊢; linarith
          have hab : 0 ≤ cross a b := by
            have h := h_cross_ordered i fk j hi_lt_k hk_lt_j
            dsimp [a, b, cross] at h ⊢; linarith
          have hub : 0 ≤ cross u b := by
            have h := h_cross_ordered fkm1 fk j h_lt1 hk_lt_j
            dsimp [u, b, cross] at h ⊢; linarith
          have hav : 0 ≤ cross a v := by
            have h := h_cross_ordered i fk fkp1 hi_lt_k h_lt2
            dsimp [a, v, cross] at h ⊢; linarith
          have hdt := (hrot_cross_dot a b hau hvb hab hub hav).2
          rw [← Real.sqrt_sq (pdist_nonneg (P i) (P j)), ← Real.sqrt_sq (pdist_nonneg (P i) (P fk + rot (P j - P fk))),
            sq_pdist, sq_pdist]
          apply Real.sqrt_le_sqrt
          dsimp [sqdist]
          have hrot_sq : (rot b).1 ^ 2 + (rot b).2 ^ 2 = b.1 ^ 2 + b.2 ^ 2 := by
            dsimp [rot]
            calc (c * b.1 - s * b.2) ^ 2 + (s * b.1 + c * b.2) ^ 2 = (c ^ 2 + s ^ 2) * (b.1 ^ 2 + b.2 ^ 2) := by ring
              _ = b.1 ^ 2 + b.2 ^ 2 := by rw [hcs, one_mul]
          have h1 : ((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2 =
              (a.1 ^ 2 + a.2 ^ 2) + (b.1 ^ 2 + b.2 ^ 2) + 2 * (a.1 * b.1 + a.2 * b.2) := by
            dsimp [a, b]; ring
          have h2 : ((P i).1 - ((P fk).1 + (rot (P j - P fk)).1)) ^ 2 +
              ((P i).2 - ((P fk).2 + (rot (P j - P fk)).2)) ^ 2 =
              (a.1 ^ 2 + a.2 ^ 2) + ((rot b).1 ^ 2 + (rot b).2 ^ 2) + 2 * (a.1 * (rot b).1 + a.2 * (rot b).2) := by
            dsimp [a, b]; ring
          rw [h1, h2, hrot_sq]; linarith
    have hrot_sub : ∀ x y : Fin n, k ≤ x.val → k ≤ y.val → P' y - P' x = rot (P y - P x) := by
      intro x y hx hy; dsimp [P']
      by_cases hx' : x.val ≤ k <;> by_cases hy' : y.val ≤ k
      · have hxf : x = fk := Fin.ext (le_antisymm hx' hx)
        have hyf : y = fk := Fin.ext (le_antisymm hy' hy)
        rw [if_pos hx', if_pos hy', hxf, hyf]; ext <;> dsimp [rot] <;> ring
      · have hxf : x = fk := Fin.ext (le_antisymm hx' hx)
        rw [if_pos hx', if_neg hy', hxf]; ext <;> dsimp [rot] <;> ring
      · have hyf : y = fk := Fin.ext (le_antisymm hy' hy)
        rw [if_neg hx', if_pos hy', hyf]; ext <;> dsimp [rot] <;> ring
      · rw [if_neg hx', if_neg hy']; ext <;> dsimp [rot] <;> ring
    have h_chain' : ∀ i j m l : Fin n, i < j → j ≤ m → m < l → 0 ≤ cross (P' j - P' i) (P' l - P' m) := by
      intro i j m l hij hjm hml
      by_cases hlk : l.val ≤ k
      · dsimp [P']
        have hik' : i.val ≤ k := by omega
        have hjk' : j.val ≤ k := by omega
        have hmk' : m.val ≤ k := by omega
        rw [if_pos hjk', if_pos hik', if_pos hlk, if_pos hmk']
        exact h_chain i j m l hij hjm hml
      · by_cases hik : k ≤ i.val
        · have hij_v : i.val < j.val := hij
          have hjm_v : j.val ≤ m.val := hjm
          have hml_v : m.val < l.val := hml
          rw [hrot_sub i j hik (by omega), hrot_sub m l (by omega) (by omega)]
          have h_cr := h_chain i j m l hij hjm hml
          dsimp [rot, cross] at h_cr ⊢
          have hid : (c * ((P j).1 - (P i).1) - s * ((P j).2 - (P i).2)) *
                (s * ((P l).1 - (P m).1) + c * ((P l).2 - (P m).2)) -
              (s * ((P j).1 - (P i).1) + c * ((P j).2 - (P i).2)) *
                (c * ((P l).1 - (P m).1) - s * ((P l).2 - (P m).2)) =
              (c ^ 2 + s ^ 2) * (((P j).1 - (P i).1) * ((P l).2 - (P m).2) -
                ((P j).2 - (P i).2) * ((P l).1 - (P m).1)) := by ring
          rw [hid, hcs, one_mul]; exact h_cr
        · by_cases hjk : j.val ≤ k
          · by_cases hmk : m.val ≤ k
            · -- i < j ≤ m ≤ k < l: P' j - P' i = P j - P i, P' l - P' m = (P fk - P m) + rot (P l - P fk)
              dsimp [P']
              rw [if_pos (show j.val ≤ k from hjk), if_pos (show i.val ≤ k by omega),
                if_neg (show ¬ l.val ≤ k from hlk), if_pos (show m.val ≤ k from hmk)]
              have hk_lt_l : fk < l := by change (fk : ℕ) < (l : ℕ); dsimp [fk]; omega
              let a2 := P j - P i
              let b := P l - P fk
              have ha2u : 0 ≤ cross a2 u := by
                by_cases hj_fk : j = fk
                · subst hj_fk
                  rcases eq_or_lt_of_le (show i ≤ fkm1 by change (i : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; omega) with rfl | hlt
                  · dsimp [a2, u, cross]; ring_nf; exact le_rfl
                  · have h := h_cross_ordered i fkm1 fk hlt h_lt1; dsimp [a2, u, cross] at h ⊢; linarith
                · exact h_chain i j fkm1 fk hij (by change (j : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; have : j.val ≠ k := fun h => hj_fk (Fin.ext h); omega) h_lt1
              have hvb : 0 ≤ cross v b := by
                rcases eq_or_lt_of_le (show fkp1 ≤ l by change (fkp1 : ℕ) ≤ (l : ℕ); dsimp [fkp1]; omega) with rfl | hlt
                · dsimp [v, b, cross]; ring_nf; exact le_rfl
                · have h := h_cross_ordered fk fkp1 l h_lt2 hlt; dsimp [v, b, cross] at h ⊢; linarith
              have ha2b : 0 ≤ cross a2 b := h_chain i j fk l hij (by change (j : ℕ) ≤ (fk : ℕ); dsimp [fk]; omega) hk_lt_l
              have hub : 0 ≤ cross u b := by
                have h := h_cross_ordered fkm1 fk l h_lt1 hk_lt_l; dsimp [u, b, cross] at h ⊢; linarith
              have ha2v : 0 ≤ cross a2 v := h_chain i j fk fkp1 hij (by change (j : ℕ) ≤ (fk : ℕ); dsimp [fk]; omega) h_lt2
              have hcr2 : 0 ≤ cross a2 (rot b) := (hrot_cross_dot a2 b ha2u hvb ha2b hub ha2v).1
              have hcr1 : 0 ≤ cross (P j - P i) (P fk - P m) := by
                rcases eq_or_lt_of_le (show m ≤ fk by change (m : ℕ) ≤ (fk : ℕ); dsimp [fk]; omega) with rfl | hlt
                · rw [sub_self]; dsimp [cross]; norm_num
                · exact h_chain i j m fk hij hjm hlt
              dsimp [a2, b, cross] at hcr1 hcr2 ⊢; linarith
            · -- i < j ≤ k < m < l: P' j - P' i = P j - P i, P' l - P' m = rot (P l - P m)
              dsimp [P']
              rw [if_pos (show j.val ≤ k from hjk), if_pos (show i.val ≤ k by omega),
                if_neg (show ¬ l.val ≤ k from hlk), if_neg (show ¬ m.val ≤ k from hmk)]
              have hrot_sub : P fk + rot (P l - P fk) - (P fk + rot (P m - P fk)) = rot (P l - P m) := by
                ext <;> dsimp [rot] <;> ring
              rw [hrot_sub]
              have hk_lt_m : fk < m := by change (fk : ℕ) < (m : ℕ); dsimp [fk]; omega
              let a2 := P j - P i; let b := P l - P m
              have ha2u : 0 ≤ cross a2 u := by
                by_cases hj_fk : j = fk
                · subst hj_fk
                  rcases eq_or_lt_of_le (show i ≤ fkm1 by change (i : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; omega) with rfl | hlt
                  · dsimp [a2, u, cross]; ring_nf; exact le_rfl
                  · have h := h_cross_ordered i fkm1 fk hlt h_lt1; dsimp [a2, u, cross] at h ⊢; linarith
                · exact h_chain i j fkm1 fk hij (by change (j : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; have : j.val ≠ k := fun h => hj_fk (Fin.ext h); omega) h_lt1
              have hvb : 0 ≤ cross v b := h_chain fk fkp1 m l h_lt2 (by change (fkp1 : ℕ) ≤ (m : ℕ); dsimp [fkp1]; omega) hml
              have ha2b : 0 ≤ cross a2 b := h_chain i j m l hij hjm hml
              have hub : 0 ≤ cross u b := h_chain fkm1 fk m l h_lt1 (by change (fk : ℕ) ≤ (m : ℕ); dsimp [fk]; omega) hml
              have ha2v : 0 ≤ cross a2 v := h_chain i j fk fkp1 hij (by change (j : ℕ) ≤ (fk : ℕ); dsimp [fk]; omega) h_lt2
              exact (hrot_cross_dot a2 b ha2u hvb ha2b hub ha2v).1
          · -- i < k < j ≤ m < l: P' j - P' i = (P fk - P i) + rot (P j - P fk), P' l - P' m = rot (P l - P m)
            dsimp [P']
            rw [if_neg (show ¬ j.val ≤ k from hjk), if_pos (show i.val ≤ k by omega),
              if_neg (show ¬ l.val ≤ k from hlk), if_neg (show ¬ m.val ≤ k by omega)]
            have hrot_sub : P fk + rot (P l - P fk) - (P fk + rot (P m - P fk)) = rot (P l - P m) := by
              ext <;> dsimp [rot] <;> ring
            rw [hrot_sub]
            have hi_lt_k : i < fk := by change (i : ℕ) < (fk : ℕ); dsimp [fk]; omega
            have hk_lt_j : fk < j := by change (fk : ℕ) < (j : ℕ); dsimp [fk]; omega
            let a := P fk - P i; let b := P l - P m
            have hau : 0 ≤ cross a u := by
              rcases eq_or_lt_of_le (show i ≤ fkm1 by change (i : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; omega) with rfl | hlt
              · dsimp [a, u, cross]; ring_nf; exact le_rfl
              · have h := h_cross_ordered i fkm1 fk hlt h_lt1; dsimp [a, u, cross] at h ⊢; linarith
            have hvb : 0 ≤ cross v b := h_chain fk fkp1 m l h_lt2 (by change (fkp1 : ℕ) ≤ (m : ℕ); dsimp [fkp1]; omega) hml
            have hab : 0 ≤ cross a b := h_chain i fk m l hi_lt_k (by change (fk : ℕ) ≤ (m : ℕ); dsimp [fk]; omega) hml
            have hub : 0 ≤ cross u b := h_chain fkm1 fk m l h_lt1 (by change (fk : ℕ) ≤ (m : ℕ); dsimp [fk]; omega) hml
            have hav : 0 ≤ cross a v := by
              have h := h_cross_ordered i fk fkp1 hi_lt_k h_lt2; dsimp [a, v, cross] at h ⊢; linarith
            have hcr1 : 0 ≤ cross a (rot b) := (hrot_cross_dot a b hau hvb hab hub hav).1
            have hcr2 : 0 ≤ cross (rot (P j - P fk)) (rot (P l - P m)) := by
              have h_cr := h_chain fk j m l hk_lt_j hjm hml
              dsimp [rot, cross] at h_cr ⊢
              have hid : (c * ((P j).1 - (P fk).1) - s * ((P j).2 - (P fk).2)) *
                    (s * ((P l).1 - (P m).1) + c * ((P l).2 - (P m).2)) -
                  (s * ((P j).1 - (P fk).1) + c * ((P j).2 - (P fk).2)) *
                    (c * ((P l).1 - (P m).1) - s * ((P l).2 - (P m).2)) =
                  (c ^ 2 + s ^ 2) * (((P j).1 - (P fk).1) * ((P l).2 - (P m).2) -
                    ((P j).2 - (P fk).2) * ((P l).1 - (P m).1)) := by ring
              rw [hid, hcs, one_mul]; exact h_cr
            dsimp [a, b, cross] at hcr1 hcr2 ⊢; linarith
    refine ⟨P', ?_, h_chain', fun i hi => by dsimp [P']; rw [if_pos hi], h_pair_dist, ?_, ?_, ?_, ?_⟩
    · -- IsGoodConvexNGon P'
      constructor
      · have h_ord : ∀ i j m : Fin n, i < j → j < m → 0 ≤ cross (P' j - P' i) (P' m - P' i) := by
          intro i j m hij hjm
          have h := h_chain' i j j m hij le_rfl hjm
          dsimp [cross] at h ⊢
          linarith [show ((P' j).1 - (P' i).1) * ((P' m).2 - (P' i).2) -
              ((P' j).2 - (P' i).2) * ((P' m).1 - (P' i).1) =
              ((P' j).1 - (P' i).1) * ((P' m).2 - (P' j).2) -
              ((P' j).2 - (P' i).2) * ((P' m).1 - (P' j).1) by ring]
        intro i j m hij hjm
        have hval : ∀ a b : Fin n, (b - a).val = if a ≤ b then b.val - a.val else n + b.val - a.val := by
          intro a b
          by_cases hab : a ≤ b
          · rw [if_pos hab, Fin.coe_sub_iff_le.mpr hab]
          · rw [if_neg hab, Fin.sub_def]
            change (n - a.val + b.val) % n = n + b.val - a.val
            rw [show n - a.val + b.val = n + b.val - a.val by omega, Nat.mod_eq_of_lt (by omega)]
        have hij_v : 0 < (j - i).val := hij
        have hjm_v : (j - i).val < (m - i).val := hjm
        rw [hval i j] at hij_v hjm_v
        rw [hval i m] at hjm_v
        rcases lt_trichotomy i j with hij' | rfl | hij'
        · rw [if_pos (le_of_lt hij')] at hij_v hjm_v
          rcases lt_trichotomy j m with hjm' | rfl | hjm'
          · exact h_ord i j m hij' hjm'
          · exfalso; rw [if_pos (le_of_lt hij')] at hjm_v; omega
          · rcases lt_trichotomy m i with hmi' | rfl | hmi'
            · have h := h_ord m i j hmi' hij'
              dsimp [cross] at h ⊢
              linarith [show ((P' j).1 - (P' i).1) * ((P' m).2 - (P' i).2) -
                  ((P' j).2 - (P' i).2) * ((P' m).1 - (P' i).1) =
                  ((P' i).1 - (P' m).1) * ((P' j).2 - (P' m).2) -
                  ((P' i).2 - (P' m).2) * ((P' j).1 - (P' m).1) by ring]
            · exfalso; rw [if_pos le_rfl] at hjm_v; omega
            · exfalso; rw [if_pos (le_of_lt hmi')] at hjm_v; omega
        · exfalso; rw [if_pos le_rfl] at hij_v; omega
        · rw [if_neg (not_le_of_gt hij')] at hij_v hjm_v
          rcases lt_trichotomy j m with hjm' | rfl | hjm'
          · rcases lt_trichotomy m i with hmi' | rfl | hmi'
            · have h := h_ord j m i hjm' hmi'
              dsimp [cross] at h ⊢
              linarith [show ((P' j).1 - (P' i).1) * ((P' m).2 - (P' i).2) -
                  ((P' j).2 - (P' i).2) * ((P' m).1 - (P' i).1) =
                  ((P' m).1 - (P' j).1) * ((P' i).2 - (P' j).2) -
                  ((P' m).2 - (P' j).2) * ((P' i).1 - (P' j).1) by ring]
            · exfalso; rw [if_pos le_rfl] at hjm_v; omega
            · exfalso; rw [if_pos (le_of_lt hmi')] at hjm_v; omega
          · exfalso; rw [if_neg (not_le_of_gt hij')] at hjm_v; omega
          · exfalso; rw [if_neg (not_le_of_gt (lt_trans hjm' hij'))] at hjm_v; omega
      · intro i j m hij hjm hdot
        by_cases hmk : m.val ≤ k
        · dsimp [P'] at hdot ⊢; rw [if_pos (by omega), if_pos (by omega)] at hdot ⊢; rw [if_pos hmk] at hdot ⊢
          exact hP.2 i j m hij hjm hdot
        · by_cases hik : k ≤ i.val
          · have hrot_eq : ∀ a b : ℝ × ℝ, (rot a).1 * (rot b).1 + (rot a).2 * (rot b).2 = a.1 * b.1 + a.2 * b.2 := by
              intro a b; dsimp [rot]; calc (c * a.1 - s * a.2) * (c * b.1 - s * b.2) + (s * a.1 + c * a.2) * (s * b.1 + c * b.2) =
                (c ^ 2 + s ^ 2) * (a.1 * b.1 + a.2 * b.2) := by ring
                _ = a.1 * b.1 + a.2 * b.2 := by rw [hcs, one_mul]
            have h1 : pdist (P' i) (P' j) = pdist (P i) (P j) := by
              dsimp [pdist, sqdist]
              have heq := hrot_sub i j hik (by omega)
              have hx : (P' i).1 - (P' j).1 = -(rot (P j - P i)).1 := by
                have := congrArg Prod.fst heq; dsimp at this ⊢; linarith
              have hy : (P' i).2 - (P' j).2 = -(rot (P j - P i)).2 := by
                have := congrArg Prod.snd heq; dsimp at this ⊢; linarith
              rw [hx, hy]; dsimp [rot]
              have hid : (-(c * ((P j).1 - (P i).1) - s * ((P j).2 - (P i).2))) ^ 2 +
                  (-(s * ((P j).1 - (P i).1) + c * ((P j).2 - (P i).2))) ^ 2 =
                  (c ^ 2 + s ^ 2) * (((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2) := by ring
              rw [hid, hcs, one_mul]
            have h2 : pdist (P' j) (P' m) = pdist (P j) (P m) := by
              dsimp [pdist, sqdist]
              have heq := hrot_sub j m (by omega) (by omega)
              have hx : (P' j).1 - (P' m).1 = -(rot (P m - P j)).1 := by
                have := congrArg Prod.fst heq; dsimp at this ⊢; linarith
              have hy : (P' j).2 - (P' m).2 = -(rot (P m - P j)).2 := by
                have := congrArg Prod.snd heq; dsimp at this ⊢; linarith
              rw [hx, hy]; dsimp [rot]
              have hid : (-(c * ((P m).1 - (P j).1) - s * ((P m).2 - (P j).2))) ^ 2 +
                  (-(s * ((P m).1 - (P j).1) + c * ((P m).2 - (P j).2))) ^ 2 =
                  (c ^ 2 + s ^ 2) * (((P j).1 - (P m).1) ^ 2 + ((P j).2 - (P m).2) ^ 2) := by ring
              rw [hid, hcs, one_mul]
            rw [hrot_sub i j hik (by omega), hrot_sub j m (by omega) (by omega), hrot_eq, h1, h2] at hdot
            rcases hP.2 i j m hij hjm hdot with h_eq1 | h_eq2
            · left; rw [← sub_eq_zero, hrot_sub i j hik (by omega), h_eq1, sub_self]; simp [rot]
            · right; rw [← sub_eq_zero, hrot_sub j m (by omega) (by omega), h_eq2, sub_self]; simp [rot]
          · have h_cs_orig : -(pdist (P i) (P j) * pdist (P j) (P m)) ≤
                (P j - P i).1 * (P m - P j).1 + (P j - P i).2 * (P m - P j).2 := by
              have hsq : ((P j - P i).1 * (P m - P j).1 + (P j - P i).2 * (P m - P j).2) ^ 2 ≤
                  (pdist (P i) (P j) * pdist (P j) (P m)) ^ 2 := by
                rw [mul_pow, sq_pdist, sq_pdist]; dsimp [sqdist]
                nlinarith [sq_nonneg (((P j).1 - (P i).1) * ((P m).2 - (P j).2) -
                  ((P j).2 - (P i).2) * ((P m).1 - (P j).1))]
              exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (pdist_nonneg _ _) (pdist_nonneg _ _))).1
            have h_dot_ge : (P j - P i).1 * (P m - P j).1 + (P j - P i).2 * (P m - P j).2 ≤
                (P' j - P' i).1 * (P' m - P' j).1 + (P' j - P' i).2 * (P' m - P' j).2 := by
              by_cases hjk : j.val ≤ k
              · have hk_lt_m : fk < m := by change (fk : ℕ) < (m : ℕ); dsimp [fk]; omega
                dsimp [P']
                rw [if_pos (show j.val ≤ k from hjk), if_pos (show i.val ≤ k by omega),
                  if_neg (show ¬ m.val ≤ k from hmk)]
                let a2 := P j - P i; let b := P m - P fk
                have ha2u : 0 ≤ cross a2 u := by
                  by_cases hj_fk : j = fk
                  · subst hj_fk
                    rcases eq_or_lt_of_le (show i ≤ fkm1 by change (i : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; omega) with rfl | hlt
                    · dsimp [a2, u, cross]; ring_nf; exact le_rfl
                    · have h := h_cross_ordered i fkm1 fk hlt h_lt1; dsimp [a2, u, cross] at h ⊢; linarith
                  · exact h_chain i j fkm1 fk hij (by change (j : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; have : j.val ≠ k := fun h => hj_fk (Fin.ext h); omega) h_lt1
                have hvb : 0 ≤ cross v b := by
                  rcases eq_or_lt_of_le (show fkp1 ≤ m by change (fkp1 : ℕ) ≤ (m : ℕ); dsimp [fkp1]; omega) with rfl | hlt
                  · dsimp [v, b, cross]; ring_nf; exact le_rfl
                  · have h := h_cross_ordered fk fkp1 m h_lt2 hlt; dsimp [v, b, cross] at h ⊢; linarith
                have ha2b : 0 ≤ cross a2 b := h_chain i j fk m hij (by change (j : ℕ) ≤ (fk : ℕ); dsimp [fk]; omega) hk_lt_m
                have hub : 0 ≤ cross u b := by
                  have h := h_cross_ordered fkm1 fk m h_lt1 hk_lt_m; dsimp [u, b, cross] at h ⊢; linarith
                have ha2v : 0 ≤ cross a2 v := h_chain i j fk fkp1 hij (by change (j : ℕ) ≤ (fk : ℕ); dsimp [fk]; omega) h_lt2
                have hdt := (hrot_cross_dot a2 b ha2u hvb ha2b hub ha2v).2
                dsimp [a2, b] at hdt ⊢; linarith
              · have hi_lt_k : i < fk := by change (i : ℕ) < (fk : ℕ); dsimp [fk]; omega
                dsimp [P']
                rw [if_neg (show ¬ j.val ≤ k from hjk), if_pos (show i.val ≤ k by omega),
                  if_neg (show ¬ m.val ≤ k from hmk)]
                let a := P fk - P i; let b := P m - P j
                have hau : 0 ≤ cross a u := by
                  rcases eq_or_lt_of_le (show i ≤ fkm1 by change (i : ℕ) ≤ (fkm1 : ℕ); dsimp [fkm1]; omega) with rfl | hlt
                  · dsimp [a, u, cross]; ring_nf; exact le_rfl
                  · have h := h_cross_ordered i fkm1 fk hlt h_lt1; dsimp [a, u, cross] at h ⊢; linarith
                have hvb : 0 ≤ cross v b := h_chain fk fkp1 j m h_lt2 (by change (fkp1 : ℕ) ≤ (j : ℕ); dsimp [fkp1]; omega) hjm
                have hab : 0 ≤ cross a b := h_chain i fk j m hi_lt_k (by change (fk : ℕ) ≤ (j : ℕ); dsimp [fk]; omega) hjm
                have hub : 0 ≤ cross u b := h_chain fkm1 fk j m h_lt1 (by change (fk : ℕ) ≤ (j : ℕ); dsimp [fk]; omega) hjm
                have hav : 0 ≤ cross a v := by
                  have h := h_cross_ordered i fk fkp1 hi_lt_k h_lt2; dsimp [a, v, cross] at h ⊢; linarith
                have hdt := (hrot_cross_dot a b hau hvb hab hub hav).2
                have hrot_eq : (rot (P j - P fk)).1 * (rot (P m - P j)).1 + (rot (P j - P fk)).2 * (rot (P m - P j)).2 =
                    (P j - P fk).1 * (P m - P j).1 + (P j - P fk).2 * (P m - P j).2 := by
                  dsimp [rot]; calc (c * (P j - P fk).1 - s * (P j - P fk).2) * (c * (P m - P j).1 - s * (P m - P j).2) +
                      (s * (P j - P fk).1 + c * (P j - P fk).2) * (s * (P m - P j).1 + c * (P m - P j).2) =
                      (c ^ 2 + s ^ 2) * ((P j - P fk).1 * (P m - P j).1 + (P j - P fk).2 * (P m - P j).2) := by ring
                    _ = (P j - P fk).1 * (P m - P j).1 + (P j - P fk).2 * (P m - P j).2 := by rw [hcs, one_mul]
                have hid : ((P fk + rot (P j - P fk)).1 - (P i).1) *
                      ((P fk + rot (P m - P fk)).1 - (P fk + rot (P j - P fk)).1) +
                    ((P fk + rot (P j - P fk)).2 - (P i).2) *
                      ((P fk + rot (P m - P fk)).2 - (P fk + rot (P j - P fk)).2) =
                    (a.1 * (rot b).1 + a.2 * (rot b).2) +
                    ((rot (P j - P fk)).1 * (rot (P m - P j)).1 + (rot (P j - P fk)).2 * (rot (P m - P j)).2) := by
                  dsimp [a, b, rot]; ring
                have h_ge_ab : a.1 * b.1 + a.2 * b.2 ≤ a.1 * (rot b).1 + a.2 * (rot b).2 := hdt
                have h_orig_sum : ((P j).1 - (P i).1) * ((P m).1 - (P j).1) +
                      ((P j).2 - (P i).2) * ((P m).2 - (P j).2) =
                    (a.1 * b.1 + a.2 * b.2) +
                    ((P j - P fk).1 * (P m - P j).1 + (P j - P fk).2 * (P m - P j).2) := by
                  dsimp [a, b]; ring
                rw [hid, hrot_eq]; linarith [h_ge_ab, h_orig_sum]
            have hd1 := h_pair_dist i j
            have hd2 := h_pair_dist j m
            have hmul_le : pdist (P i) (P j) * pdist (P j) (P m) ≤ pdist (P' i) (P' j) * pdist (P' j) (P' m) :=
              mul_le_mul hd1 hd2 (pdist_nonneg _ _) (pdist_nonneg _ _)
            have h_orig_eq : (P j - P i).1 * (P m - P j).1 + (P j - P i).2 * (P m - P j).2 =
                -(pdist (P i) (P j) * pdist (P j) (P m)) := by linarith
            rcases hP.2 i j m hij hjm h_orig_eq with h_eq1 | h_eq2
            · have h_pij0 : pdist (P i) (P j) = 0 := by rw [h_eq1, pdist_self]
              by_cases hjk : j.val ≤ k
              · left; dsimp [P']
                rw [if_pos (show i.val ≤ k by omega), if_pos (show j.val ≤ k from hjk)]; exact h_eq1
              · have h_pjm0 : pdist (P' j) (P' m) = 0 ∨ pdist (P' i) (P' j) = 0 := by
                  by_contra hnot; push_neg at hnot
                  have h1 : 0 < pdist (P' i) (P' j) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hnot.2)
                  have h2 : 0 < pdist (P' j) (P' m) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hnot.1)
                  rw [h_pij0, zero_mul] at h_orig_eq
                  linarith [mul_pos h1 h2]
                rcases h_pjm0 with h0 | h0
                · right; have hsq : sqdist (P' j) (P' m) = 0 := by rw [← sq_pdist, h0, zero_pow (by norm_num)]
                  dsimp [sqdist] at hsq; exact Prod.ext (by nlinarith [sq_nonneg ((P' j).1 - (P' m).1), sq_nonneg ((P' j).2 - (P' m).2)])
                    (by nlinarith [sq_nonneg ((P' j).1 - (P' m).1), sq_nonneg ((P' j).2 - (P' m).2)]) |>.symm
                · left; have hsq : sqdist (P' i) (P' j) = 0 := by rw [← sq_pdist, h0, zero_pow (by norm_num)]
                  dsimp [sqdist] at hsq; exact Prod.ext (by nlinarith [sq_nonneg ((P' i).1 - (P' j).1), sq_nonneg ((P' i).2 - (P' j).2)])
                    (by nlinarith [sq_nonneg ((P' i).1 - (P' j).1), sq_nonneg ((P' i).2 - (P' j).2)]) |>.symm
            · have h_pjm0 : pdist (P j) (P m) = 0 := by rw [h_eq2, pdist_self]
              by_cases hjk : j.val ≤ k
              · have h_p0 : pdist (P' j) (P' m) = 0 ∨ pdist (P' i) (P' j) = 0 := by
                  by_contra hnot; push_neg at hnot
                  have h1 : 0 < pdist (P' i) (P' j) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hnot.2)
                  have h2 : 0 < pdist (P' j) (P' m) := lt_of_le_of_ne (pdist_nonneg _ _) (Ne.symm hnot.1)
                  rw [h_pjm0, mul_zero] at h_orig_eq
                  linarith [mul_pos h1 h2]
                rcases h_p0 with h0 | h0
                · right; have hsq : sqdist (P' j) (P' m) = 0 := by rw [← sq_pdist, h0, zero_pow (by norm_num)]
                  dsimp [sqdist] at hsq; exact Prod.ext (by nlinarith [sq_nonneg ((P' j).1 - (P' m).1), sq_nonneg ((P' j).2 - (P' m).2)])
                    (by nlinarith [sq_nonneg ((P' j).1 - (P' m).1), sq_nonneg ((P' j).2 - (P' m).2)]) |>.symm
                · left; have hsq : sqdist (P' i) (P' j) = 0 := by rw [← sq_pdist, h0, zero_pow (by norm_num)]
                  dsimp [sqdist] at hsq; exact Prod.ext (by nlinarith [sq_nonneg ((P' i).1 - (P' j).1), sq_nonneg ((P' i).2 - (P' j).2)])
                    (by nlinarith [sq_nonneg ((P' i).1 - (P' j).1), sq_nonneg ((P' i).2 - (P' j).2)]) |>.symm
              · right; dsimp [P']; rw [if_neg hjk, if_neg hmk, h_eq2]
    · intro i j hi hj; dsimp [P']; rw [if_pos hi, if_pos hj]
    · intro i j hi hj
      dsimp [P']
      rcases eq_or_lt_of_le hi with rfl_i | hi_gt <;> rcases eq_or_lt_of_le hj with rfl_j | hj_gt
      · rw [if_pos (show i.val ≤ k by omega), if_pos (show j.val ≤ k by omega)]
      · rw [if_pos (show i.val ≤ k by omega), if_neg (show ¬ j.val ≤ k by omega)]
        have : i = fk := Fin.ext rfl_i.symm; rw [this]
        dsimp [pdist, sqdist, rot]
        rw [show ((P fk).1 - ((P fk).1 + (c * ((P j).1 - (P fk).1) - s * ((P j).2 - (P fk).2)))) ^ 2 +
            ((P fk).2 - ((P fk).2 + (s * ((P j).1 - (P fk).1) + c * ((P j).2 - (P fk).2)))) ^ 2 =
            (c ^ 2 + s ^ 2) * (((P fk).1 - (P j).1) ^ 2 + ((P fk).2 - (P j).2) ^ 2) by ring, hcs, one_mul]
      · rw [if_neg (show ¬ i.val ≤ k by omega), if_pos (show j.val ≤ k by omega)]
        have : j = fk := Fin.ext rfl_j.symm; rw [this]
        dsimp [pdist, sqdist, rot]
        rw [show ((P fk).1 + (c * ((P i).1 - (P fk).1) - s * ((P i).2 - (P fk).2)) - (P fk).1) ^ 2 +
            ((P fk).2 + (s * ((P i).1 - (P fk).1) + c * ((P i).2 - (P fk).2)) - (P fk).2) ^ 2 =
            (c ^ 2 + s ^ 2) * (((P i).1 - (P fk).1) ^ 2 + ((P i).2 - (P fk).2) ^ 2) by ring, hcs, one_mul]
      · rw [if_neg (show ¬ i.val ≤ k by omega), if_neg (show ¬ j.val ≤ k by omega)]
        dsimp [pdist, sqdist, rot]
        rw [show ((P fk).1 + (c * ((P i).1 - (P fk).1) - s * ((P i).2 - (P fk).2)) -
              ((P fk).1 + (c * ((P j).1 - (P fk).1) - s * ((P j).2 - (P fk).2)))) ^ 2 +
            ((P fk).2 + (s * ((P i).1 - (P fk).1) + c * ((P i).2 - (P fk).2)) -
              ((P fk).2 + (s * ((P j).1 - (P fk).1) + c * ((P j).2 - (P fk).2)))) ^ 2 =
            (c ^ 2 + s ^ 2) * (((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2) by ring, hcs, one_mul]
    · intro i hi
      by_cases hik : i.val + 1 ≤ k
      · dsimp [P']; rw [if_pos (by omega), if_pos hik]
      · have hik' : k ≤ i.val := by omega
        dsimp [P']
        rcases eq_or_lt_of_le hik' with rfl_i | hi_gt
        · rw [if_pos (show i.val ≤ k by omega), if_neg (show ¬ i.val + 1 ≤ k from hik)]
          dsimp [pdist, sqdist, rot]
          have hix : (P i).1 = (P fk).1 := congrArg (fun x => (P x).1) (Fin.ext rfl_i.symm)
          have hiy : (P i).2 = (P fk).2 := congrArg (fun x => (P x).2) (Fin.ext rfl_i.symm)
          rw [hix, hiy]
          rw [show ((P fk).1 - ((P fk).1 + (c * ((P ⟨i.val + 1, hi⟩).1 - (P fk).1) - s * ((P ⟨i.val + 1, hi⟩).2 - (P fk).2)))) ^ 2 +
              ((P fk).2 - ((P fk).2 + (s * ((P ⟨i.val + 1, hi⟩).1 - (P fk).1) + c * ((P ⟨i.val + 1, hi⟩).2 - (P fk).2)))) ^ 2 =
              (c ^ 2 + s ^ 2) * (((P fk).1 - (P ⟨i.val + 1, hi⟩).1) ^ 2 + ((P fk).2 - (P ⟨i.val + 1, hi⟩).2) ^ 2) by ring, hcs, one_mul]
        · rw [if_neg (by omega), if_neg (by omega)]
          dsimp [pdist, sqdist, rot]
          rw [show ((P fk).1 + (c * ((P i).1 - (P fk).1) - s * ((P i).2 - (P fk).2)) -
                ((P fk).1 + (c * ((P ⟨i.val + 1, hi⟩).1 - (P fk).1) - s * ((P ⟨i.val + 1, hi⟩).2 - (P fk).2)))) ^ 2 +
              ((P fk).2 + (s * ((P i).1 - (P fk).1) + c * ((P i).2 - (P fk).2)) -
                ((P fk).2 + (s * ((P ⟨i.val + 1, hi⟩).1 - (P fk).1) + c * ((P ⟨i.val + 1, hi⟩).2 - (P fk).2)))) ^ 2 =
              (c ^ 2 + s ^ 2) * (((P i).1 - (P ⟨i.val + 1, hi⟩).1) ^ 2 + ((P i).2 - (P ⟨i.val + 1, hi⟩).2) ^ 2) by ring, hcs, one_mul]
    · dsimp [P']
      rw [if_pos (by omega), if_pos le_rfl, if_neg (by omega)]
      have h_v' : (P fk + rot (P fkp1 - P fk)) - P fk = ((nv / nu) * u.1, (nv / nu) * u.2) := by
        rw [add_sub_cancel_left]; exact hrot_v
      have h_fk' : (⟨k, by omega⟩ : Fin n) = fk := rfl
      have h_fkm1' : (⟨k - 1, by omega⟩ : Fin n) = fkm1 := rfl
      have h_fkp1' : (⟨k + 1, by omega⟩ : Fin n) = fkp1 := rfl
      rw [h_fk', h_fkm1', h_fkp1']
      have hv1 : (P fk + rot (P fkp1 - P fk)).1 - (P fk).1 = (nv / nu) * u.1 := congrArg Prod.fst h_v'
      have hv2 : (P fk + rot (P fkp1 - P fk)).2 - (P fk).2 = (nv / nu) * u.2 := congrArg Prod.snd h_v'
      constructor
      · dsimp [u] at hv1 hv2 ⊢
        rw [show ((P fkm1).1 - (P fk).1) * ((P fk).1 - ((P fk).1 + (rot (P fkp1 - P fk)).1)) +
            ((P fkm1).2 - (P fk).2) * ((P fk).2 - ((P fk).2 + (rot (P fkp1 - P fk)).2)) =
            ((P fk).1 - (P fkm1).1) * ((P fk).1 + (rot (P fkp1 - P fk)).1 - (P fk).1) +
            ((P fk).2 - (P fkm1).2) * ((P fk).2 + (rot (P fkp1 - P fk)).2 - (P fk).2) by ring, hv1, hv2]
        have : ((P fk).1 - (P fkm1).1) * ((nv / nu) * ((P fk).1 - (P fkm1).1)) +
            ((P fk).2 - (P fkm1).2) * ((nv / nu) * ((P fk).2 - (P fkm1).2)) =
            (nv / nu) * (((P fk).1 - (P fkm1).1) ^ 2 + ((P fk).2 - (P fkm1).2) ^ 2) := by ring
        rw [this]; positivity
      · dsimp [cross, u] at hv1 hv2 ⊢
        rw [hv1, hv2]; ring

end ClassB_Cycle
