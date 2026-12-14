import HelperCycleConvex
import Mathlib.Tactic

namespace CycleConvex

local instance : Sub (ℝ × ℝ) := ⟨fun a b => (a.1 - b.1, a.2 - b.2)⟩
local instance : Neg (ℝ × ℝ) := ⟨fun a => (-a.1, -a.2)⟩
local instance : Zero (ℝ × ℝ) := ⟨(0, 0)⟩

lemma pdist_le_crossDist (L : ℝ) (a b : ℝ × ℝ) : pdist a b ≤ crossDist L a b := by
  dsimp [crossDist]
  split_ifs
  · exact le_rfl
  · exact le_min (pdist_triangle a (0, 0) b) (pdist_triangle a (L, 0) b)

lemma pdist_reflect_x (L : ℝ) (a b : ℝ × ℝ) :
    pdist (L - a.1, a.2) (L - b.1, b.2) = pdist a b := by
  dsimp [pdist, sqdist]; congr 1; ring

lemma crossDist_reflect_x (L : ℝ) (a b : ℝ × ℝ) :
    crossDist L (L - a.1, a.2) (L - b.1, b.2) = crossDist L a b := by
  dsimp [crossDist]
  have hcond :
      ((0 < b.2 - a.2 ∧ 0 ≤ b.2 * (L - a.1) - a.2 * (L - b.1) ∧
          b.2 * (L - a.1) - a.2 * (L - b.1) ≤ L * (b.2 - a.2)) ∨
        (a.2 = 0 ∧ b.2 = 0 ∧ 0 ≤ max (L - a.1) (L - b.1) ∧ min (L - a.1) (L - b.1) ≤ L)) ↔
      ((0 < b.2 - a.2 ∧ 0 ≤ b.2 * a.1 - a.2 * b.1 ∧
          b.2 * a.1 - a.2 * b.1 ≤ L * (b.2 - a.2)) ∨
        (a.2 = 0 ∧ b.2 = 0 ∧ 0 ≤ max a.1 b.1 ∧ min a.1 b.1 ≤ L)) := by
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
      · left; exact ⟨h1, by linarith, by linarith⟩
      · right; refine ⟨h1, h2, ?_, ?_⟩
        · rw [le_max_iff]; rw [min_le_iff] at h4
          rcases h4 with h4 | h4 <;> [left; right] <;> linarith
        · rw [min_le_iff]; rw [le_max_iff] at h3
          rcases h3 with h3 | h3 <;> [left; right] <;> linarith
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
      · left; exact ⟨h1, by linarith, by linarith⟩
      · right; refine ⟨h1, h2, ?_, ?_⟩
        · rw [le_max_iff]; rw [min_le_iff] at h4
          rcases h4 with h4 | h4 <;> [left; right] <;> linarith
        · rw [min_le_iff]; rw [le_max_iff] at h3
          rcases h3 with h3 | h3 <;> [left; right] <;> linarith
  by_cases hc :
      (0 < b.2 - a.2 ∧ 0 ≤ b.2 * a.1 - a.2 * b.1 ∧ b.2 * a.1 - a.2 * b.1 ≤ L * (b.2 - a.2)) ∨
      (a.2 = 0 ∧ b.2 = 0 ∧ 0 ≤ max a.1 b.1 ∧ min a.1 b.1 ≤ L)
  · rw [if_pos (hcond.mpr hc), if_pos hc]; exact pdist_reflect_x L a b
  · rw [if_neg (mt hcond.mp hc), if_neg hc]
    rw [show pdist (L - a.1, a.2) (0, 0) = pdist a (L, 0) by dsimp [pdist, sqdist]; congr 1; ring,
        show pdist (0, 0) (L - b.1, b.2) = pdist (L, 0) b by dsimp [pdist, sqdist]; congr 1; ring,
        show pdist (L - a.1, a.2) (L, 0) = pdist a (0, 0) by dsimp [pdist, sqdist]; congr 1; ring,
        show pdist (L, 0) (L - b.1, b.2) = pdist (0, 0) b by dsimp [pdist, sqdist]; congr 1; ring,
        min_comm]

private lemma pdist_zero_le_sum {u v : ℝ × ℝ} (hu : u.2 ≤ 0) (hv : 0 ≤ v.2)
    (hneg : v.2 * u.1 - u.2 * v.1 ≤ 0) (hnot0 : ¬ (u.2 = 0 ∧ v.2 = 0))
    {t : ℝ} (ht : 0 ≤ t) :
    pdist u (0, 0) + pdist (0, 0) v ≤ pdist u (t, 0) + pdist (t, 0) v := by
  by_cases hu0 : pdist u (0, 0) = 0
  · have hu_eq : u = (0, 0) := pdist_eq_zero_iff.mp hu0
    rw [hu_eq, pdist_self, zero_add]; exact pdist_triangle (0, 0) (t, 0) v
  by_cases hv0 : pdist (0, 0) v = 0
  · have hv_eq : v = (0, 0) := (pdist_eq_zero_iff.mp hv0).symm
    rw [hv_eq, pdist_self, add_zero]; exact pdist_triangle u (t, 0) (0, 0)
  have hdu : 0 < pdist u (0, 0) := lt_of_le_of_ne (pdist_nonneg' _ _) (Ne.symm hu0)
  have hdv : 0 < pdist (0, 0) v := lt_of_le_of_ne (pdist_nonneg' _ _) (Ne.symm hv0)
  have h1 : ∀ (a : ℝ × ℝ), pdist a (0, 0) ^ 2 - t * a.1 ≤ pdist a (0, 0) * pdist a (t, 0) := by
    intro a
    by_cases hle : pdist a (0, 0) ^ 2 - t * a.1 ≤ 0
    · exact le_trans hle (mul_nonneg (pdist_nonneg' _ _) (pdist_nonneg' _ _))
    · push_neg at hle
      have hsq : (pdist a (0, 0) ^ 2 - t * a.1) ^ 2 ≤ (pdist a (0, 0) * pdist a (t, 0)) ^ 2 := by
        rw [mul_pow, sq_pdist', sq_pdist']; nlinarith [sq_nonneg (t * a.2)]
      nlinarith [mul_nonneg (pdist_nonneg' a (0, 0)) (pdist_nonneg' a (t, 0))]
  have h1u := h1 u
  have h1v := h1 v
  rw [pdist_comm v (0, 0), pdist_comm v (t, 0)] at h1v
  have hcross : pdist (0, 0) v * u.1 + pdist u (0, 0) * v.1 ≤ 0 := by
    rcases le_or_gt u.1 0 with hu1 | hu1 <;> rcases le_or_gt v.1 0 with hv1 | hv1
    · nlinarith [pdist_nonneg' u (0, 0), pdist_nonneg' (0, 0) v]
    · have hprod : pdist u (0, 0) * v.1 ≤ pdist (0, 0) v * (-u.1) := by
        have hsq : (pdist u (0, 0) * v.1) ^ 2 ≤ (pdist (0, 0) v * (-u.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist', sq_pdist']
          have hmul : 0 ≤ (v.2 * (-u.1)) ^ 2 - ((-u.2) * v.1) ^ 2 := by
            have ha : 0 ≤ v.2 * (-u.1) - (-u.2) * v.1 := by linarith
            have hb : 0 ≤ v.2 * (-u.1) + (-u.2) * v.1 := by nlinarith
            nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist_nonneg' (0, 0) v) (by linarith : 0 ≤ -u.1),
          mul_nonneg (pdist_nonneg' u (0, 0)) (le_of_lt hv1)]
      linarith
    · have hprod : pdist (0, 0) v * u.1 ≤ pdist u (0, 0) * (-v.1) := by
        have hsq : (pdist (0, 0) v * u.1) ^ 2 ≤ (pdist u (0, 0) * (-v.1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_pdist', sq_pdist']
          have hmul : 0 ≤ ((-u.2) * (-v.1)) ^ 2 - (v.2 * u.1) ^ 2 := by
            have ha : 0 ≤ (-u.2) * (-v.1) - v.2 * u.1 := by linarith
            have hb : 0 ≤ (-u.2) * (-v.1) + v.2 * u.1 := by nlinarith
            nlinarith
          nlinarith
        nlinarith [mul_nonneg (pdist_nonneg' u (0, 0)) (by linarith : 0 ≤ -v.1),
          mul_nonneg (pdist_nonneg' (0, 0) v) (le_of_lt hu1)]
      linarith
    · exfalso
      have : 0 < v.2 * u.1 - u.2 * v.1 := by
        rcases eq_or_lt_of_le hu with hu2 | hu2
        · have hv2 : 0 < v.2 := lt_of_le_of_ne hv (fun h => hnot0 ⟨hu2, h.symm⟩)
          rw [hu2]; nlinarith
        · nlinarith
      linarith
  have hmul : pdist u (0, 0) * pdist (0, 0) v * (pdist u (0, 0) + pdist (0, 0) v) ≤
      pdist u (0, 0) * pdist (0, 0) v * (pdist u (t, 0) + pdist (t, 0) v) := by
    have hA : pdist (0, 0) v * (pdist u (0, 0) ^ 2 - t * u.1) ≤
        pdist (0, 0) v * (pdist u (0, 0) * pdist u (t, 0)) :=
      mul_le_mul_of_nonneg_left h1u (le_of_lt hdv)
    have hB : pdist u (0, 0) * (pdist (0, 0) v ^ 2 - t * v.1) ≤
        pdist u (0, 0) * (pdist (0, 0) v * pdist (t, 0) v) :=
      mul_le_mul_of_nonneg_left h1v (le_of_lt hdu)
    have hC : 0 ≤ -t * (pdist (0, 0) v * u.1 + pdist u (0, 0) * v.1) := by nlinarith
    linarith
  exact le_of_mul_le_mul_left hmul (mul_pos hdu hdv)

private lemma rot_opposite_ray_le {u b d : ℝ × ℝ} (hu : 0 ≤ u.2) (hb : 0 ≤ b.2) (hd : d.2 ≤ 0)
    (hb0 : 0 < pdist b (0, 0))
    (hbd : b.2 * d.1 - d.2 * b.1 < 0) (hud : 0 < u.2 * d.1 - d.2 * u.1) :
    let s := pdist d (0, 0) / pdist b (0, 0)
    let d' : ℝ × ℝ := (-s * b.1, -s * b.2)
    pdist u d' ≤ pdist u d := by
  intro s d'
  have hd'_norm : pdist d' (0, 0) = pdist d (0, 0) := by
    dsimp [d', s, pdist, sqdist]
    rw [show (-(Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1 - 0) ^ 2 +
        (-(Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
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
      · have hd_eq : d = (0, 0) := pdist_eq_zero_iff.mp hd0
        rw [hd_eq, pdist_self]; simp
      · have hd_pos : 0 < pdist d (0, 0) := lt_of_le_of_ne (pdist_nonneg' _ _) (Ne.symm hd0)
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
        rcases le_or_gt (u.1 * d.1 + u.2 * d.2) 0 with hud_dot | hud_dot
        · rcases le_or_gt (u.1 * b.1 + u.2 * b.2) 0 with hub_dot | hub_dot
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb0) hud_dot)
              (mul_nonneg (le_of_lt hd_pos) (by linarith))
          · have hsq : (pdist d (0, 0) * -(u.1 * b.1 + u.2 * b.2)) ^ 2 ≤
                (pdist b (0, 0) * (u.1 * d.1 + u.2 * d.2)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_pdist', sq_pdist']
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
          have hsq : (pdist b (0, 0) * (u.1 * d.1 + u.2 * d.2)) ^ 2 ≤
              (pdist d (0, 0) * -(u.1 * b.1 + u.2 * b.2)) ^ 2 := by
            rw [mul_pow, mul_pow, sq_pdist', sq_pdist']
            have hid : ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) * (-(u.1 * b.1 + u.2 * b.2)) ^ 2 -
                ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) * (u.1 * d.1 + u.2 * d.2) ^ 2 =
                -(b.2 * d.1 - d.2 * b.1) * ((u.1 * d.2 - u.2 * d.1) * (u.1 * b.1 + u.2 * b.2) +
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
    have hdiv := (le_div_iff₀' hb0).mpr hmul
    have hrhs : pdist d (0, 0) * -(u.1 * b.1 + u.2 * b.2) / pdist b (0, 0) =
        u.1 * (-(pdist d (0, 0) / pdist b (0, 0)) * b.1) +
        u.2 * (-(pdist d (0, 0) / pdist b (0, 0)) * b.2) := by ring
    linarith
  have hsq : pdist u d' ^ 2 ≤ pdist u d ^ 2 := by
    rw [sq_pdist', sq_pdist']
    have hnorm_sq : d'.1 ^ 2 + d'.2 ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by
      have h1 := sq_pdist' d' (0, 0); have h2 := sq_pdist' d (0, 0)
      rw [hd'_norm] at h1; linarith
    nlinarith
  nlinarith [pdist_nonneg' u d', pdist_nonneg' u d]

private lemma pdist_collinear_add' {u v w : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : w = ((1 - s) * u.1 + s * v.1, (1 - s) * u.2 + s * v.2)) :
    pdist u w + pdist w v = pdist u v := by
  have h := pdist_collinear_part (A := u) (B := v) hs0 hs1
  rw [← hw] at h
  linarith [h.1, h.2]

private lemma crossDist_ge_zero_sum {L : ℝ} (hL : 0 ≤ L) {d u : ℝ × ℝ}
    (hd : d.2 ≤ 0) (hu : 0 ≤ u.2)
    (hud : u.2 * d.1 - d.2 * u.1 ≤ 0)
    (hd_le_0 : d.2 = 0 → d.1 ≤ 0) :
    pdist d (0, 0) + pdist (0, 0) u ≤ crossDist L d u := by
  dsimp [crossDist]
  split_ifs with hif
  · rcases hif with ⟨hpos, h0, _⟩ | ⟨hd0, hu0, hmax, _⟩
    · have h00 : u.2 * d.1 - d.2 * u.1 = 0 := le_antisymm hud h0
      have hw : ((0 : ℝ), (0 : ℝ)) =
          ((1 - (-d.2 / (u.2 - d.2))) * d.1 + (-d.2 / (u.2 - d.2)) * u.1,
           (1 - (-d.2 / (u.2 - d.2))) * d.2 + (-d.2 / (u.2 - d.2)) * u.2) := by
        ext <;> field_simp [ne_of_gt hpos] <;> linarith [h00]
      exact le_of_eq (pdist_collinear_add' (div_nonneg (by linarith) (le_of_lt hpos))
        ((div_le_one hpos).mpr (by linarith)) hw)
    · have hd1 := hd_le_0 hd0
      rcases le_or_gt u.1 0 with hu1 | hu1
      · have hmax0 : max d.1 u.1 = 0 := le_antisymm (max_le hd1 hu1) hmax
        rcases max_eq_iff.mp hmax0 with ⟨hd0', _⟩ | ⟨hu0', _⟩
        · dsimp [pdist, sqdist]; rw [hd0, hu0, hd0']; simp
        · dsimp [pdist, sqdist]; rw [hd0, hu0, hu0']; simp
      · dsimp [pdist, sqdist]; rw [hd0, hu0]
        simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
        rw [abs_of_nonpos hd1, abs_of_pos hu1, abs_of_nonpos (by linarith : d.1 - u.1 ≤ 0)]
        linarith
  · refine le_min le_rfl ?_
    by_cases hnot0 : d.2 = 0 ∧ u.2 = 0
    · rcases hnot0 with ⟨hd0, hu0⟩
      have hd1 := hd_le_0 hd0
      have hmax_neg : max d.1 u.1 < 0 := by
        by_contra hge; push_neg at hge
        have hmin_le : min d.1 u.1 ≤ L := le_trans (min_le_left _ _) (le_trans hd1 hL)
        exact hif (Or.inr ⟨hd0, hu0, hge, hmin_le⟩)
      have hu1 : u.1 < 0 := lt_of_le_of_lt (le_max_right _ _) hmax_neg
      dsimp [pdist, sqdist]; rw [hd0, hu0]
      simp only [sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, zero_add, Real.sqrt_sq_eq_abs, abs_neg]
      rw [abs_of_nonpos hd1, abs_of_nonpos (le_of_lt hu1),
          abs_of_nonpos (by linarith : d.1 - L ≤ 0), abs_of_nonneg (by linarith : 0 ≤ L - u.1)]
      linarith
    · exact pdist_zero_le_sum hd hu hud hnot0 hL

/-- Full straightening lemma at `(0, 0)`: covers BOTH strict non-convexity (`0 < cross2 b d`)
and collinear hair-pin (`b.2 = 0 ∧ d.2 = 0 ∧ b.1 < 0 ∧ d.1 < 0`). -/
lemma glued_straighten_zero_full {L : ℝ} (hL : 0 ≤ L) {b d : ℝ × ℝ}
    (hb : 0 ≤ b.2) (hd : d.2 ≤ 0) (hb_ne : b ≠ (0, 0)) (hd_ne : d ≠ (0, 0))
    (hnc : 0 < cross2 b d ∨ (b.2 = 0 ∧ d.2 = 0 ∧ b.1 < 0 ∧ d.1 < 0)) :
    crossDist L d b = pdist b (0, 0) + pdist (0, 0) d ∧
    let b0 := pdist b (0, 0)
    let d0 := pdist d (0, 0)
    let s := b0 / (b0 + d0)
    0 ≤ s ∧ s ≤ 1 ∧
    ∀ u : ℝ × ℝ, 0 ≤ u.2 →
      pdist (0, 0) u ^ 2 ≤
        (1 - s) * pdist b u ^ 2 + s * crossDist L d u ^ 2 -
        s * (1 - s) * (b0 + d0) ^ 2 := by
  have hb0_pos : 0 < pdist b (0, 0) := pdist_pos_iff.mpr hb_ne
  have hd0_pos : 0 < pdist d (0, 0) := pdist_pos_iff.mpr hd_ne
  have hd_le_0 : d.2 = 0 → d.1 ≤ 0 := by
    intro hd0
    rcases hnc with hbd | ⟨_, _, _, hd1⟩
    · dsimp [cross2] at hbd; rw [hd0, mul_zero, zero_sub] at hbd
      by_contra hpos; push_neg at hpos
      have : 0 ≤ b.2 * d.1 := mul_nonneg hb (le_of_lt hpos); linarith
    · exact le_of_lt hd1
  have hbd_le : b.2 * d.1 - d.2 * b.1 ≤ 0 := by
    rcases hnc with hbd | ⟨hb0', hd0', _, _⟩
    · dsimp [cross2] at hbd; linarith
    · rw [hb0', hd0']; simp
  have hcd_eq : crossDist L d b = pdist b (0, 0) + pdist (0, 0) d := by
    have hle1 : crossDist L d b ≤ pdist d (0, 0) + pdist (0, 0) b :=
      crossDist_le_via hL hd hb le_rfl hL
    have hle2 : pdist d (0, 0) + pdist (0, 0) b ≤ crossDist L d b :=
      crossDist_ge_zero_sum hL hd hb hbd_le hd_le_0
    rw [pdist_comm d (0, 0), pdist_comm (0, 0) b] at hle1 hle2
    linarith
  refine ⟨hcd_eq, ?_⟩
  dsimp
  have hs0 : 0 ≤ pdist b (0, 0) / (pdist b (0, 0) + pdist d (0, 0)) := by positivity
  have hs1 : pdist b (0, 0) / (pdist b (0, 0) + pdist d (0, 0)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [pdist_nonneg' d (0, 0)])
  refine ⟨hs0, hs1, fun u hu => ?_⟩
  let b0 := pdist b (0, 0)
  let d0 := pdist d (0, 0)
  let s := b0 / (b0 + d0)
  let r := d0 / b0
  let d' : ℝ × ℝ := (-r * b.1, -r * b.2)
  have h0_eq : ((0 : ℝ), (0 : ℝ)) = ((1 - s) * b.1 + s * d'.1, (1 - s) * b.2 + s * d'.2) := by
    dsimp [d', s, r, b0, d0]
    have hsum_ne : pdist b (0, 0) + pdist d (0, 0) ≠ 0 := by positivity
    have hb0_ne : pdist b (0, 0) ≠ 0 := ne_of_gt hb0_pos
    ext <;> field_simp <;> ring
  have hstew := stewart_sq b d' u s
  rw [← h0_eq] at hstew
  have hbd' : pdist b d' = b0 + d0 := by
    dsimp [d', r, b0, d0, pdist, sqdist]
    rw [show (b.1 - -(Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1) ^ 2 +
        (b.2 - -(Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.2) ^ 2 =
        (1 + Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hb0_ne : Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) ≠ 0 := ne_of_gt hb0_pos
    rw [add_mul, one_mul, div_mul_cancel₀ _ hb0_ne]
  have hd'_norm : pdist d' (0, 0) = d0 := by
    dsimp [d', r, b0, d0, pdist, sqdist]
    rw [show (-(Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.1 - 0) ^ 2 +
        (-(Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) * b.2 - 0) ^ 2 =
        (Real.sqrt ((d.1 - 0) ^ 2 + (d.2 - 0) ^ 2) /
          Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2)) ^ 2 * ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hb0_ne : Real.sqrt ((b.1 - 0) ^ 2 + (b.2 - 0) ^ 2) ≠ 0 := ne_of_gt hb0_pos
    field_simp
  have hdu_bound : pdist d' u ≤ crossDist L d u := by
    by_cases hud : 0 < u.2 * d.1 - d.2 * u.1
    · rcases hnc with hbd | ⟨_, hd0', _, hd1'⟩
      · have hbd_neg : b.2 * d.1 - d.2 * b.1 < 0 := by dsimp [cross2] at hbd; linarith
        rw [pdist_comm]
        exact le_trans (rot_opposite_ray_le hu hb hd hb0_pos hbd_neg hud)
          (by rw [pdist_comm]; exact pdist_le_crossDist L d u)
      · rw [hd0', zero_mul, sub_zero] at hud
        have : u.2 * d.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu (le_of_lt hd1')
        linarith
    · push_neg at hud
      have htri : pdist d' u ≤ d0 + pdist (0, 0) u := by
        rw [← hd'_norm]; exact pdist_triangle d' (0, 0) u
      exact le_trans htri (crossDist_ge_zero_sum hL hd hu hud hd_le_0)
  have hsq : pdist d' u ^ 2 ≤ crossDist L d u ^ 2 :=
    sq_le_sq' (by linarith [pdist_nonneg' d' u, pdist_nonneg' d u, pdist_le_crossDist L d u]) hdu_bound
  rw [hstew, hbd']
  nlinarith

/-- Symmetric straightening lemma at `(L, 0)`, obtained by reflecting `x ↦ L - x`. -/
lemma glued_straighten_L_full {L : ℝ} (hL : 0 ≤ L) {b d : ℝ × ℝ}
    (hb : 0 ≤ b.2) (hd : d.2 ≤ 0) (hb_ne : b ≠ (L, 0)) (hd_ne : d ≠ (L, 0))
    (hnc : 0 < cross2 (d - (L, 0)) (b - (L, 0)) ∨ (b.2 = 0 ∧ d.2 = 0 ∧ L < b.1 ∧ L < d.1)) :
    crossDist L d b = pdist b (L, 0) + pdist (L, 0) d ∧
    let bL := pdist b (L, 0)
    let dL := pdist d (L, 0)
    let s := bL / (bL + dL)
    0 ≤ s ∧ s ≤ 1 ∧
    ∀ u : ℝ × ℝ, 0 ≤ u.2 →
      pdist (L, 0) u ^ 2 ≤
        (1 - s) * pdist b u ^ 2 + s * crossDist L d u ^ 2 -
        s * (1 - s) * (bL + dL) ^ 2 := by
  let b' : ℝ × ℝ := (L - b.1, b.2)
  let d' : ℝ × ℝ := (L - d.1, d.2)
  have hb'_ne : b' ≠ (0, 0) := fun h => hb_ne (by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp [b'] at h1 h2; ext <;> linarith)
  have hd'_ne : d' ≠ (0, 0) := fun h => hd_ne (by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp [d'] at h1 h2; ext <;> linarith)
  have hnc' : 0 < cross2 b' d' ∨ (b'.2 = 0 ∧ d'.2 = 0 ∧ b'.1 < 0 ∧ d'.1 < 0) := by
    rcases hnc with hcr | ⟨h1, h2, h3, h4⟩
    · left; dsimp [cross2, b', d'] at hcr ⊢; linarith
    · right; dsimp [b', d']; exact ⟨h1, h2, by linarith, by linarith⟩
  have hres := glued_straighten_zero_full hL (b := b') (d := d') hb hd hb'_ne hd'_ne hnc'
  have hbL_eq : pdist b' (0, 0) = pdist b (L, 0) := by
    dsimp [b', pdist, sqdist]; congr 1; ring
  have hdL_eq : pdist d' (0, 0) = pdist d (L, 0) := by
    dsimp [d', pdist, sqdist]; congr 1; ring
  have hdL_eq' : pdist (0, 0) d' = pdist (L, 0) d := by
    rw [pdist_comm, hdL_eq, pdist_comm]
  have hcd_eq : crossDist L d' b' = crossDist L d b := crossDist_reflect_x L d b
  rw [hcd_eq, hbL_eq, hdL_eq'] at hres
  refine ⟨hres.1, ?_⟩
  dsimp at hres ⊢
  rw [hdL_eq] at hres
  refine ⟨hres.2.1, hres.2.2.1, fun u hu => ?_⟩
  have hu' := hres.2.2.2 (L - u.1, u.2) hu
  rw [crossDist_reflect_x L d u, pdist_reflect_x L b u,
      show pdist (0, 0) (L - u.1, u.2) = pdist (L, 0) u by dsimp [pdist, sqdist]; congr 1; ring] at hu'
  exact hu'

/-- Segment intersection from four cross-product signs when the two lines are not parallel. -/
private lemma segIntersect_of_cross2 {A B P Q : ℝ × ℝ}
    (hd1 : 0 ≤ cross2 (B - A) (P - A))
    (hd2 : cross2 (B - A) (Q - A) ≤ 0)
    (he1 : cross2 (Q - P) (A - P) ≤ 0)
    (he2 : 0 ≤ cross2 (Q - P) (B - P))
    (hD : 0 < cross2 (B - A) (P - Q)) :
    SegIntersect A B P Q := by
  let D := cross2 (B - A) (P - Q)
  have hD_eq1 : D = cross2 (B - A) (P - A) - cross2 (B - A) (Q - A) := by
    dsimp [D, cross2]; ring
  have hD_eq2 : D = cross2 (Q - P) (B - P) - cross2 (Q - P) (A - P) := by
    dsimp [D, cross2]; ring
  let s := -cross2 (Q - P) (A - P) / D
  let t := cross2 (B - A) (P - A) / D
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hD)
  have hs1 : s ≤ 1 := (div_le_one hD).mpr (by linarith)
  have ht0 : 0 ≤ t := div_nonneg hd1 (le_of_lt hD)
  have ht1 : t ≤ 1 := (div_le_one hD).mpr (by linarith)
  refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
  have hD_ne : D ≠ 0 := ne_of_gt hD
  ext <;> dsimp [s, t] <;> field_simp [hD_ne] <;> dsimp [D, cross2] <;> ring

/-- 1D interval intersection implies `SegIntersect` when all four points lie on `y = 0`. -/
private lemma segIntersect_horiz {A B P Q : ℝ × ℝ}
    (hA : A.2 = 0) (hB : B.2 = 0) (hP : P.2 = 0) (hQ : Q.2 = 0)
    (h1 : min A.1 B.1 ≤ max P.1 Q.1) (h2 : min P.1 Q.1 ≤ max A.1 B.1) :
    SegIntersect A B P Q := by
  let m := max (min A.1 B.1) (min P.1 Q.1)
  have hmAB_lo : min A.1 B.1 ≤ m := le_max_left _ _
  have hmAB_hi : m ≤ max A.1 B.1 := max_le (min_le_max) h2
  have hmPQ_lo : min P.1 Q.1 ≤ m := le_max_right _ _
  have hmPQ_hi : m ≤ max P.1 Q.1 := max_le h1 (min_le_max)
  have hex : ∀ x y : ℝ, min x y ≤ m → m ≤ max x y →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 - s) * x + s * y = m := by
    intro x y hlo hhi
    by_cases hxy : x = y
    · subst hxy
      rw [min_self] at hlo; rw [max_self] at hhi
      exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · refine ⟨(m - x) / (y - x), ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt)] at hlo
          exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left (le_of_lt hgt)] at hhi
          exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rw [max_eq_right (le_of_lt hlt)] at hhi
          exact (div_le_one (by linarith)).mpr (by linarith)
        · rw [min_eq_right (le_of_lt hgt)] at hlo
          rw [div_le_iff_of_neg (by linarith)]; linarith
      · field_simp [sub_ne_zero.mpr (Ne.symm hxy)]; ring
  rcases hex A.1 B.1 hmAB_lo hmAB_hi with ⟨s, hs0, hs1, hs_eq⟩
  rcases hex P.1 Q.1 hmPQ_lo hmPQ_hi with ⟨t, ht0, ht1, ht_eq⟩
  refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
  ext
  · dsimp; linarith
  · dsimp; rw [hA, hB, hP, hQ]; ring

set_option maxHeartbeats 800000 in
/-- When both seam ends `0` and `n - 1` are convex (no strict reflex angle and no collinear
hair-pin), gluing `C` in `y ≤ 0` onto `P` yields `IsConvexCycle (Fin.snoc P C)` and
`crossDist L C (P i) = pdist C (P i)` for every `i : Fin n`. -/
lemma isConvexCycle_glue_ends {n : ℕ} [NeZero n] (hn : 3 ≤ n) {L : ℝ} (hL : 0 < L)
    {P : Fin n → ℝ × ℝ} (hP : IsConvexCycle P)
    (hP0 : P 0 = (0, 0)) (hPn : P ⟨n - 1, by omega⟩ = (L, 0))
    (hPy : ∀ i : Fin n, 0 ≤ (P i).2) (hPinj : ∀ i j : Fin n, i ≠ j → P i ≠ P j)
    {C : ℝ × ℝ} (hCy : C.2 ≤ 0) (hC0 : C ≠ (0, 0)) (hCL : C ≠ (L, 0))
    (hconv0 : cross2 (P ⟨1, by omega⟩) C ≤ 0 ∧
      ((P ⟨1, by omega⟩).2 = 0 ∧ C.2 = 0 → ¬ ((P ⟨1, by omega⟩).1 < 0 ∧ C.1 < 0)))
    (hconvL : cross2 (C - (L, 0)) (P ⟨n - 2, by omega⟩ - (L, 0)) ≤ 0 ∧
      ((P ⟨n - 2, by omega⟩).2 = 0 ∧ C.2 = 0 → ¬ (L < (P ⟨n - 2, by omega⟩).1 ∧ L < C.1))) :
    IsConvexCycle (Fin.snoc P C) ∧
    ∀ i : Fin n, crossDist L C (P i) = pdist C (P i) := by
  have hA : ∀ i : Fin n, 0 < i.val → cross2 (P i) C ≤ 0 := by
    intro i hi0
    by_cases hin : i.val = n - 1
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hin
      rw [hi_eq, hPn]; dsimp [cross2]; nlinarith
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi_eq]; exact hconv0.1
      · have hseg := hP.2 0 ⟨1, by omega⟩ i ⟨n - 1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by dsimp; omega))
        rcases hseg with ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
        rw [hP0, hPn] at heq
        have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
        dsimp at hx hy
        by_cases hs : s = 0
        · rw [hs] at hx hy
          have ht_ne0 : t ≠ 0 := by
            intro ht0'; rw [ht0'] at hx hy
            exact hPinj ⟨1, by omega⟩ 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by rw [hP0]; ext <;> linarith)
          have ht_ne1 : t ≠ 1 := by
            intro ht1'; rw [ht1'] at hx; linarith
          have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_ne0)
          have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht_ne1]
          have hP1y : (P ⟨1, by omega⟩).2 = 0 := by nlinarith
          have hP1x : (P ⟨1, by omega⟩).1 < 0 := by nlinarith
          have hCy0 : C.2 = 0 := by
            have hcr := hconv0.1; dsimp [cross2] at hcr; rw [hP1y] at hcr; nlinarith
          have hCx0 : 0 ≤ C.1 := by
            by_contra hlt; push_neg at hlt
            exact hconv0.2 ⟨hP1y, hCy0⟩ ⟨hP1x, hlt⟩
          dsimp [cross2]; rw [hCy0]; nlinarith [hPy i]
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
          have hmul : s * cross2 (P i) C =
              (1 - t) * cross2 (P ⟨1, by omega⟩) C + t * (L * C.2) := by
            dsimp [cross2]; linear_combination C.2 * hx - C.1 * hy
          have hle : s * cross2 (P i) C ≤ 0 := by
            rw [hmul]
            have h1 : (1 - t) * cross2 (P ⟨1, by omega⟩) C ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) hconv0.1
            have h2 : t * (L * C.2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht0 (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL) hCy)
            linarith
          exact nonpos_of_mul_nonpos_right hle hs_pos
  have hB : ∀ i : Fin n, i.val < n - 1 → cross2 (C - (L, 0)) (P i - (L, 0)) ≤ 0 := by
    intro i hin
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, hP0]; dsimp [cross2]; nlinarith
    · by_cases hi2 : i.val = n - 2
      · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext hi2
        rw [hi_eq]; exact hconvL.1
      · have hseg := hP.2 0 i ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by dsimp; omega))
        rcases hseg with ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
        rw [hP0, hPn] at heq
        have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
        dsimp at hx hy
        by_cases ht : t = 1
        · rw [ht] at hx hy
          have hs_ne0 : s ≠ 0 := by
            intro hs0'; rw [hs0'] at hx; linarith
          have hs_ne1 : s ≠ 1 := by
            intro hs1'; rw [hs1'] at hx hy
            exact hPinj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by rw [hPn]; ext <;> linarith)
          have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_ne0)
          have h1s_pos : 0 < 1 - s := by linarith [lt_of_le_of_ne hs1 hs_ne1]
          have hP2y : (P ⟨n - 2, by omega⟩).2 = 0 := by nlinarith
          have hP2x : L < (P ⟨n - 2, by omega⟩).1 := by nlinarith
          have hCy0 : C.2 = 0 := by
            have hcr := hconvL.1; dsimp [cross2] at hcr; rw [hP2y] at hcr; nlinarith
          have hCxL : C.1 ≤ L := by
            by_contra hgt; push_neg at hgt
            exact hconvL.2 ⟨hP2y, hCy0⟩ ⟨hP2x, hgt⟩
          dsimp [cross2]; rw [hCy0]; nlinarith [hPy i]
        · have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht]
          have hmul : (1 - t) * cross2 (C - (L, 0)) (P i - (L, 0)) =
              s * cross2 (C - (L, 0)) (P ⟨n - 2, by omega⟩ - (L, 0)) + (1 - s) * (L * C.2) := by
            dsimp [cross2]; linear_combination C.2 * hx - (C.1 - L) * hy
          have hle : (1 - t) * cross2 (C - (L, 0)) (P i - (L, 0)) ≤ 0 := by
            rw [hmul]
            have h1 : s * cross2 (C - (L, 0)) (P ⟨n - 2, by omega⟩ - (L, 0)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hs0 hconvL.1
            have h2 : (1 - s) * (L * C.2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL) hCy)
            linarith
          exact nonpos_of_mul_nonpos_right hle h1t_pos
  have hno_neg : ∀ i : Fin n, (P i).2 = 0 → C.2 = 0 → ¬ ((P i).1 < 0 ∧ C.1 < 0) := by
    intro i hPiy hCy0 ⟨hPix, hCx⟩
    have hi0 : i.val ≠ 0 := by
      intro h; have : i = 0 := Fin.ext h; rw [this, hP0] at hPix; dsimp at hPix; linarith
    have hin : i.val ≠ n - 1 := by
      intro h; have : i = ⟨n - 1, by omega⟩ := Fin.ext h; rw [this, hPn] at hPix; dsimp at hPix; linarith
    by_cases hi1 : i.val = 1
    · have : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [this] at hPiy hPix; exact hconv0.2 ⟨hPiy, hCy0⟩ ⟨hPix, hCx⟩
    · have hseg := hP.2 0 ⟨1, by omega⟩ i ⟨n - 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
      rcases hseg with ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
      rw [hP0, hPn] at heq
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
      dsimp at hx hy
      have ht_ne1 : t ≠ 1 := by
        intro ht1'; rw [ht1'] at hx; nlinarith
      have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht_ne1]
      have hP1y : (P ⟨1, by omega⟩).2 = 0 := by rw [hPiy] at hy; nlinarith
      have hP1x_le : (P ⟨1, by omega⟩).1 ≤ 0 := by nlinarith
      have hP1x_ne : (P ⟨1, by omega⟩).1 ≠ 0 := by
        intro hx0
        exact hPinj ⟨1, by omega⟩ 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by rw [hP0]; exact Prod.ext hx0 hP1y)
      exact hconv0.2 ⟨hP1y, hCy0⟩ ⟨lt_of_le_of_ne hP1x_le hP1x_ne, hCx⟩
  have hno_gtL : ∀ i : Fin n, (P i).2 = 0 → C.2 = 0 → ¬ (L < (P i).1 ∧ L < C.1) := by
    intro i hPiy hCy0 ⟨hPix, hCx⟩
    have hi0 : i.val ≠ 0 := by
      intro h; have : i = 0 := Fin.ext h; rw [this, hP0] at hPix; dsimp at hPix; linarith
    have hin : i.val ≠ n - 1 := by
      intro h; have : i = ⟨n - 1, by omega⟩ := Fin.ext h; rw [this, hPn] at hPix; dsimp at hPix; linarith
    by_cases hi2 : i.val = n - 2
    · have : i = ⟨n - 2, by omega⟩ := Fin.ext hi2
      rw [this] at hPiy hPix; exact hconvL.2 ⟨hPiy, hCy0⟩ ⟨hPix, hCx⟩
    · have hseg := hP.2 0 i ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
      rcases hseg with ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
      rw [hP0, hPn] at heq
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
      dsimp at hx hy
      have hs_ne0 : s ≠ 0 := by
        intro hs0'; rw [hs0'] at hx; nlinarith
      have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_ne0)
      have hP2y : (P ⟨n - 2, by omega⟩).2 = 0 := by rw [hPiy] at hy; nlinarith
      have hP2x_ge : L ≤ (P ⟨n - 2, by omega⟩).1 := by nlinarith
      have hP2x_ne : (P ⟨n - 2, by omega⟩).1 ≠ L := by
        intro hxL
        exact hPinj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by rw [hPn]; exact Prod.ext hxL hP2y)
      exact hconvL.2 ⟨hP2y, hCy0⟩ ⟨lt_of_le_of_ne hP2x_ge (Ne.symm hP2x_ne), hCx⟩
  have hC_dist : ∀ i : Fin n, crossDist L C (P i) = pdist C (P i) := by
    intro i
    dsimp [crossDist]
    rw [if_pos]
    by_cases hdiff : 0 < (P i).2 - C.2
    · left
      refine ⟨hdiff, ?_, ?_⟩
      · by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; rw [this, hP0]; dsimp; linarith
        · have := hA i (Nat.pos_of_ne_zero hi0); dsimp [cross2] at this; linarith
      · by_cases hin : i.val = n - 1
        · have : i = ⟨n - 1, by omega⟩ := Fin.ext hin; rw [this, hPn]; dsimp; linarith
        · have := hB i (by omega); dsimp [cross2] at this; linarith
    · right
      have hPiy : (P i).2 = 0 := by linarith [hPy i]
      have hCy0 : C.2 = 0 := by linarith [hPy i]
      refine ⟨hCy0, hPiy, ?_, ?_⟩
      · by_contra hlt; push_neg at hlt
        exact hno_neg i hPiy hCy0 ⟨lt_of_le_of_lt (le_max_right _ _) hlt,
          lt_of_le_of_lt (le_max_left _ _) hlt⟩
      · by_contra hgt; push_neg at hgt
        exact hno_gtL i hPiy hCy0 ⟨lt_of_lt_of_le hgt (min_le_right _ _),
          lt_of_lt_of_le hgt (min_le_left _ _)⟩
  have hD1 : ∀ i j : Fin n, i < j → cross2 (P j - P i) (C - P i) ≤ 0 := by
    intro i j hij
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0
      rw [this, hP0]; have := hA j (by omega); dsimp [cross2] at this ⊢; linarith
    · by_cases hjn : j.val = n - 1
      · have : j = ⟨n - 1, by omega⟩ := Fin.ext hjn
        rw [this, hPn]; have := hB i (by omega); dsimp [cross2] at this ⊢; linarith
      · have hseg := hP.2 0 i j ⟨n - 1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) hij (Fin.lt_def.mpr (by dsimp; omega))
        rcases hseg with ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
        rw [hP0, hPn] at heq
        have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
        dsimp at hx hy
        by_cases hs : s = 0
        · rw [hs] at hx hy
          have ht_ne0 : t ≠ 0 := by
            intro ht0'; rw [ht0'] at hx hy
            exact hPinj i 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by rw [hP0]; ext <;> linarith)
          have ht_ne1 : t ≠ 1 := by
            intro ht1'; rw [ht1'] at hx; linarith
          have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_ne0)
          have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht_ne1]
          have hPiy : (P i).2 = 0 := by nlinarith
          have hPix : (P i).1 < 0 := by nlinarith
          have hCy0 : C.2 = 0 := by
            have hcr := hA i (Nat.pos_of_ne_zero hi0)
            dsimp [cross2] at hcr; rw [hPiy] at hcr; nlinarith
          have hCx0 : 0 ≤ C.1 := by
            by_contra hlt; push_neg at hlt
            exact hno_neg i hPiy hCy0 ⟨hPix, hlt⟩
          dsimp [cross2]; rw [hPiy, hCy0]; nlinarith [hPy j]
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
          have hmul : s * cross2 (P j - P i) (C - P i) =
              (1 - s) * cross2 (P i) C + t * cross2 (C - (L, 0)) (P i - (L, 0)) := by
            dsimp [cross2]
            linear_combination (C.2 - (P i).2) * hx - (C.1 - (P i).1) * hy
          have hle : s * cross2 (P j - P i) (C - P i) ≤ 0 := by
            rw [hmul]
            have ha := hA i (Nat.pos_of_ne_zero hi0)
            have hb := hB i (by omega)
            nlinarith
          exact nonpos_of_mul_nonpos_right hle hs_pos
  have hD2 : ∀ i j k : Fin n, i < j → j < k → SegIntersect (P i) (P k) (P j) C := by
    intro i j k hij hjk
    have hd1 : 0 ≤ cross2 (P k - P i) (P j - P i) := by
      have := hP.1 i j k hij hjk; dsimp [cross2] at this ⊢; linarith
    have hd2 : cross2 (P k - P i) (C - P i) ≤ 0 := hD1 i k (lt_trans hij hjk)
    have he1 : cross2 (C - P j) (P i - P j) ≤ 0 := by
      have := hD1 i j hij; dsimp [cross2] at this ⊢; linarith
    have he2 : 0 ≤ cross2 (C - P j) (P k - P j) := by
      have := hD1 j k hjk; dsimp [cross2] at this ⊢; linarith
    have hD_nn : 0 ≤ cross2 (P k - P i) (P j - C) := by
      have : cross2 (P k - P i) (P j - C) =
          cross2 (P k - P i) (P j - P i) - cross2 (P k - P i) (C - P i) := by
        dsimp [cross2]; ring
      linarith
    rcases eq_or_lt_of_le hD_nn with hD0 | hDpos
    · have hd1_0 : cross2 (P k - P i) (P j - P i) = 0 := by
        have : cross2 (P k - P i) (P j - C) =
            cross2 (P k - P i) (P j - P i) - cross2 (P k - P i) (C - P i) := by
          dsimp [cross2]; ring
        linarith
      have he1_0 : cross2 (C - P j) (P i - P j) = 0 := by
        have : cross2 (P k - P i) (P j - C) =
            cross2 (C - P j) (P k - P j) - cross2 (C - P j) (P i - P j) := by
          dsimp [cross2]; ring
        linarith
      have he2_0 : cross2 (C - P j) (P k - P j) = 0 := by
        have : cross2 (P k - P i) (P j - C) =
            cross2 (C - P j) (P k - P j) - cross2 (C - P j) (P i - P j) := by
          dsimp [cross2]; ring
        linarith
      by_cases hdy : (P j).2 = C.2
      · have hPjy : (P j).2 = 0 := by linarith [hPy j]
        have hCy0 : C.2 = 0 := by linarith [hPy j]
        have hPiy_Pky : (P i).2 = 0 ∧ (P k).2 = 0 := by
          by_cases hCj : C = P j
          · have hmin_y : min (P i).2 (P k).2 ≤ (P j).2 := by
              by_cases hi0 : i.val = 0
              · have : i = 0 := Fin.ext hi0; rw [this, hP0]; exact le_trans (min_le_left _ _) (hPy j)
              · rcases hP.2 0 i j k (Fin.lt_def.mpr (by dsimp; omega)) hij hjk with
                  ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
                have hy := congrArg Prod.snd heq; rw [hP0] at hy; dsimp at hy
                have hlo : min (P i).2 (P k).2 ≤ (1 - t) * (P i).2 + t * (P k).2 := by
                  rcases le_total (P i).2 (P k).2 with hle | hle
                  · rw [min_eq_left hle]; nlinarith
                  · rw [min_eq_right hle]; nlinarith
                nlinarith [hPy j]
            rw [hPjy] at hmin_y
            have hPi_or_Pk : (P i).2 = 0 ∨ (P k).2 = 0 := by
              rcases le_total (P i).2 (P k).2 with hle | hle
              · left; rw [min_eq_left hle] at hmin_y; linarith [hPy i]
              · right; rw [min_eq_right hle] at hmin_y; linarith [hPy k]
            have hPiy : (P i).2 = 0 := by
              rcases hPi_or_Pk with h1 | h2
              · exact h1
              · dsimp [cross2] at hd1_0; rw [hPjy, h2] at hd1_0
                by_contra hne
                have hPi_pos : 0 < (P i).2 := lt_of_le_of_ne (hPy i) (Ne.symm hne)
                have hx_eq : (P k).1 = (P j).1 := by nlinarith
                exact hPinj j k (ne_of_lt hjk) (Prod.ext hx_eq.symm (by linarith))
            have hPky : (P k).2 = 0 := by
              dsimp [cross2] at hd1_0; rw [hPjy, hPiy] at hd1_0
              by_contra hne
              have hPk_pos : 0 < (P k).2 := lt_of_le_of_ne (hPy k) (Ne.symm hne)
              have hx_eq : (P j).1 = (P i).1 := by nlinarith
              exact hPinj i j (ne_of_lt hij) (Prod.ext hx_eq.symm (by linarith))
            exact ⟨hPiy, hPky⟩
          · have hCx_ne : C.1 ≠ (P j).1 := fun hx => hCj (Prod.ext hx (by linarith))
            have hPiy : (P i).2 = 0 := by
              dsimp [cross2] at he1_0; rw [hCy0, hPjy] at he1_0
              have : (C.1 - (P j).1) * (P i).2 = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hCx_ne)
            have hPky : (P k).2 = 0 := by
              dsimp [cross2] at he2_0; rw [hCy0, hPjy] at he2_0
              have : (C.1 - (P j).1) * (P k).2 = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hCx_ne)
            exact ⟨hPiy, hPky⟩
        apply segIntersect_horiz hPiy_Pky.1 hPiy_Pky.2 hPjy hCy0
        · by_contra hlt; push_neg at hlt
          have hmax_lt_j : max C.1 (P j).1 < min (P i).1 (P k).1 := by
            rw [max_comm]; exact hlt
          by_cases hi0 : i.val = 0
          · have : i = 0 := Fin.ext hi0; rw [this, hP0] at hmax_lt_j; dsimp at hmax_lt_j
            have hmin_le : min (0 : ℝ) (P k).1 ≤ 0 := min_le_left _ _
            exact hno_neg j hPjy hCy0 ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hmax_lt_j hmin_le),
              lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hmax_lt_j hmin_le)⟩
          · rcases hP.2 0 i j k (Fin.lt_def.mpr (by dsimp; omega)) hij hjk with
              ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
            have hx := congrArg Prod.fst heq; rw [hP0] at hx; dsimp at hx
            have hmin_le : min (P i).1 (P k).1 ≤ (1 - t) * (P i).1 + t * (P k).1 := by
              have h1 := mul_le_mul_of_nonneg_left (min_le_left (P i).1 (P k).1) (show 0 ≤ 1 - t by linarith)
              have h2 := mul_le_mul_of_nonneg_left (min_le_right (P i).1 (P k).1) ht0
              linarith
            have hj_lt : (P j).1 < min (P i).1 (P k).1 := lt_of_le_of_lt (le_max_right _ _) hmax_lt_j
            have h0_ge : min (P i).1 (P k).1 ≤ 0 := by
              by_contra hpos; push Not at hpos
              have h1 : s * (P j).1 ≤ s * min (P i).1 (P k).1 := mul_le_mul_of_nonneg_left (le_of_lt hj_lt) hs0
              have h2 : s * min (P i).1 (P k).1 ≤ 1 * min (P i).1 (P k).1 := mul_le_mul_of_nonneg_right hs1 (le_of_lt hpos)
              have h3 : (1 - s) * 0 + s * (P j).1 = s * (P j).1 := by ring
              rcases eq_or_lt_of_le hs0 with rfl | hs_pos
              · linarith
              · have hlt' : s * (P j).1 < s * min (P i).1 (P k).1 := mul_lt_mul_of_pos_left hj_lt hs_pos
                linarith
            exact hno_neg j hPjy hCy0 ⟨lt_of_lt_of_le hj_lt h0_ge,
              lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hmax_lt_j h0_ge)⟩
        · by_contra hlt; push Not at hlt
          have hmax_lt : max (P i).1 (P k).1 < min (P j).1 C.1 := hlt
          by_cases hkn : k.val = n - 1
          · have : k = ⟨n - 1, by omega⟩ := Fin.ext hkn; rw [this, hPn] at hmax_lt; dsimp at hmax_lt
            exact hno_gtL j hPjy hCy0 ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hmax_lt (min_le_left _ _)),
              lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hmax_lt (min_le_right _ _))⟩
          · rcases hP.2 i j k ⟨n - 1, by omega⟩ hij hjk (Fin.lt_def.mpr (by dsimp; omega)) with
              ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
            have hx := congrArg Prod.fst heq; rw [hPn] at hx; dsimp at hx
            have hmax_ge : (1 - s) * (P i).1 + s * (P k).1 ≤ max (P i).1 (P k).1 := by
              have h1 := mul_le_mul_of_nonneg_left (le_max_left (P i).1 (P k).1) (show 0 ≤ 1 - s by linarith)
              have h2 := mul_le_mul_of_nonneg_left (le_max_right (P i).1 (P k).1) hs0
              linarith
            have hj_gt : max (P i).1 (P k).1 < (P j).1 := lt_of_lt_of_le hmax_lt (min_le_left _ _)
            have hL_le : L ≤ max (P i).1 (P k).1 := by
              by_contra hltL; push Not at hltL
              have h1 : (1 - t) * max (P i).1 (P k).1 ≤ (1 - t) * (P j).1 :=
                mul_le_mul_of_nonneg_left (le_of_lt hj_gt) (by linarith)
              have h2 : t * max (P i).1 (P k).1 ≤ t * L :=
                mul_le_mul_of_nonneg_left (le_of_lt hltL) ht0
              rcases eq_or_lt_of_le ht0 with rfl | ht_pos
              · linarith
              · have h2' : t * max (P i).1 (P k).1 < t * L := mul_lt_mul_of_pos_left hltL ht_pos
                linarith
            exact hno_gtL j hPjy hCy0 ⟨lt_of_le_of_lt hL_le (lt_of_lt_of_le hmax_lt (min_le_left _ _)),
              lt_of_le_of_lt hL_le (lt_of_lt_of_le hmax_lt (min_le_right _ _))⟩
      · have hdy_pos : 0 < (P j).2 - C.2 := lt_of_le_of_ne (by linarith [hPy j]) (Ne.symm (sub_ne_zero.mpr hdy))
        have hmin_y : min (P i).2 (P k).2 ≤ (P j).2 := by
          by_cases hi0 : i.val = 0
          · have : i = 0 := Fin.ext hi0; rw [this, hP0]; exact le_trans (min_le_left _ _) (hPy j)
          · rcases hP.2 0 i j k (Fin.lt_def.mpr (by dsimp; omega)) hij hjk with
              ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
            have hy := congrArg Prod.snd heq; rw [hP0] at hy; dsimp at hy
            have hlo : min (P i).2 (P k).2 ≤ (1 - t) * (P i).2 + t * (P k).2 := by
              rcases le_total (P i).2 (P k).2 with hle | hle
              · rw [min_eq_left hle]; nlinarith
              · rw [min_eq_right hle]; nlinarith
            nlinarith [hPy j]
        rcases le_total (P i).2 (P k).2 with hle | hle
        · rw [min_eq_left hle] at hmin_y
          let t := ((P j).2 - (P i).2) / ((P j).2 - C.2)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdy_pos)
          have ht1 : t ≤ 1 := (div_le_one hdy_pos).mpr (by linarith [hPy i])
          refine ⟨0, t, le_rfl, zero_le_one, ht0, ht1, ?_⟩
          have hne : (P j).2 - C.2 ≠ 0 := ne_of_gt hdy_pos
          ext
          · dsimp [t]; field_simp [hne]; dsimp [cross2] at he1_0; linarith
          · dsimp [t]; field_simp [hne]; ring
        · rw [min_eq_right hle] at hmin_y
          let t := ((P j).2 - (P k).2) / ((P j).2 - C.2)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdy_pos)
          have ht1 : t ≤ 1 := (div_le_one hdy_pos).mpr (by linarith [hPy k])
          refine ⟨1, t, zero_le_one, le_rfl, ht0, ht1, ?_⟩
          have hne : (P j).2 - C.2 ≠ 0 := ne_of_gt hdy_pos
          ext
          · dsimp [t]; field_simp [hne]; dsimp [cross2] at he2_0; linarith
          · dsimp [t]; field_simp [hne]; ring
    · exact segIntersect_of_cross2 hd1 hd2 he1 he2 hDpos
  refine ⟨⟨fun i j k hij hjk => ?_, fun i j k l hij hjk hkl => ?_⟩, hC_dist⟩
  · induction k using Fin.lastCases with
    | last =>
      have hi_lt : i.val < n := lt_trans hij hjk
      have hj_lt : j.val < n := hjk
      have hi' : i = Fin.castSucc ⟨i.val, hi_lt⟩ := Fin.ext rfl
      have hj' : j = Fin.castSucc ⟨j.val, hj_lt⟩ := Fin.ext rfl
      rw [hi', hj', Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      exact hD1 ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ (Fin.lt_def.mpr hij)
    | cast k' =>
      have hi_lt : i.val < n := lt_trans (lt_trans hij hjk) k'.isLt
      have hj_lt : j.val < n := lt_trans hjk k'.isLt
      have hi' : i = Fin.castSucc ⟨i.val, hi_lt⟩ := Fin.ext rfl
      have hj' : j = Fin.castSucc ⟨j.val, hj_lt⟩ := Fin.ext rfl
      rw [hi', hj', Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hP.1 ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ k' (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk)
  · induction l using Fin.lastCases with
    | last =>
      have hi_lt : i.val < n := lt_trans (lt_trans hij hjk) hkl
      have hj_lt : j.val < n := lt_trans hjk hkl
      have hk_lt : k.val < n := hkl
      have hi' : i = Fin.castSucc ⟨i.val, hi_lt⟩ := Fin.ext rfl
      have hj' : j = Fin.castSucc ⟨j.val, hj_lt⟩ := Fin.ext rfl
      have hk' : k = Fin.castSucc ⟨k.val, hk_lt⟩ := Fin.ext rfl
      rw [hi', hj', hk', Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      exact hD2 ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ ⟨k.val, hk_lt⟩ (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk)
    | cast l' =>
      have hi_lt : i.val < n := lt_trans (lt_trans (lt_trans hij hjk) hkl) l'.isLt
      have hj_lt : j.val < n := lt_trans (lt_trans hjk hkl) l'.isLt
      have hk_lt : k.val < n := lt_trans hkl l'.isLt
      have hi' : i = Fin.castSucc ⟨i.val, hi_lt⟩ := Fin.ext rfl
      have hj' : j = Fin.castSucc ⟨j.val, hj_lt⟩ := Fin.ext rfl
      have hk' : k = Fin.castSucc ⟨k.val, hk_lt⟩ := Fin.ext rfl
      rw [hi', hj', hk', Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hP.2 ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ ⟨k.val, hk_lt⟩ l'
        (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk) (Fin.lt_def.mpr hkl)

end CycleConvex
