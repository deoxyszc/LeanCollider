import HelperGeomB
import Mathlib.Tactic

namespace CycleConvex

local instance : Sub (ℝ × ℝ) := ⟨fun a b => (a.1 - b.1, a.2 - b.2)⟩
local instance : Neg (ℝ × ℝ) := ⟨fun a => (-a.1, -a.2)⟩
local instance : Zero (ℝ × ℝ) := ⟨(0, 0)⟩

def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

lemma pdist_nonneg' (u v : ℝ × ℝ) : 0 ≤ pdist u v := Real.sqrt_nonneg _

lemma sq_pdist' (u v : ℝ × ℝ) : pdist u v ^ 2 = (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 := by
  dsimp [pdist, sqdist]
  exact Real.sq_sqrt (by positivity)

lemma pdist_eq_zero_iff {u v : ℝ × ℝ} : pdist u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hsq := sq_pdist' u v
    rw [h, zero_pow (by norm_num)] at hsq
    ext <;> nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  · rintro rfl; exact pdist_self u

lemma pdist_pos_iff {u v : ℝ × ℝ} : 0 < pdist u v ↔ u ≠ v := by
  constructor
  · intro h heq; subst heq; rw [pdist_self] at h; exact lt_irrefl 0 h
  · intro h; exact lt_of_le_of_ne (pdist_nonneg' u v) (fun heq => h (pdist_eq_zero_iff.mp heq.symm))

lemma pdist_rigid {a b : ℝ × ℝ} (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (t : ℝ × ℝ) :
    pdist (c * a.1 - s * a.2 + t.1, s * a.1 + c * a.2 + t.2)
      (c * b.1 - s * b.2 + t.1, s * b.1 + c * b.2 + t.2) = pdist a b := by
  dsimp [pdist, sqdist]
  congr 1
  have hid : (c * a.1 - s * a.2 + t.1 - (c * b.1 - s * b.2 + t.1)) ^ 2 +
      (s * a.1 + c * a.2 + t.2 - (s * b.1 + c * b.2 + t.2)) ^ 2 =
      (c ^ 2 + s ^ 2) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by ring
  rw [hid, hcs, one_mul]

lemma stewart_sq (A B Q : ℝ × ℝ) (t : ℝ) :
    pdist ((1 - t) * A.1 + t * B.1, (1 - t) * A.2 + t * B.2) Q ^ 2 =
      (1 - t) * pdist A Q ^ 2 + t * pdist B Q ^ 2 - t * (1 - t) * pdist A B ^ 2 := by
  rw [sq_pdist', sq_pdist', sq_pdist', sq_pdist']
  ring

lemma pdist_collinear_part {A B : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pdist A ((1 - s) * A.1 + s * B.1, (1 - s) * A.2 + s * B.2) = s * pdist A B ∧
    pdist ((1 - s) * A.1 + s * B.1, (1 - s) * A.2 + s * B.2) B = (1 - s) * pdist A B := by
  constructor
  · dsimp [pdist, sqdist]
    rw [show (A.1 - ((1 - s) * A.1 + s * B.1)) ^ 2 + (A.2 - ((1 - s) * A.2 + s * B.2)) ^ 2 =
        s ^ 2 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0]
  · dsimp [pdist, sqdist]
    rw [show (((1 - s) * A.1 + s * B.1) - B.1) ^ 2 + (((1 - s) * A.2 + s * B.2) - B.2) ^ 2 =
        (1 - s) ^ 2 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg (1 - s)), Real.sqrt_sq (by linarith)]

lemma exists_triangle_upper {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (h1 : L ≤ a + b) (h2 : a ≤ L + b) (h3 : b ≤ L + a) :
    ∃ x y : ℝ, 0 ≤ y ∧ pdist (0, 0) (x, y) = a ∧ pdist (L, 0) (x, y) = b := by
  by_cases hL0 : L = 0
  · subst hL0
    have hab : a = b := by linarith
    subst hab
    refine ⟨0, a, ha, ?_, ?_⟩ <;> simp [pdist, sqdist, Real.sqrt_sq ha]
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
    · simp only [pdist, sqdist, zero_sub, neg_sq]
      rw [show x ^ 2 + y ^ 2 = a ^ 2 by dsimp [y]; rw [Real.sq_sqrt (by linarith)]; ring]
      exact Real.sqrt_sq ha
    · simp only [pdist, sqdist, zero_sub, neg_sq]
      have hsq : (L - x) ^ 2 + y ^ 2 = b ^ 2 := by
        dsimp [y]; rw [Real.sq_sqrt (by linarith)]
        have hxl : x * (2 * L) = a ^ 2 + L ^ 2 - b ^ 2 := by dsimp [x]; field_simp
        nlinarith
      rw [hsq]; exact Real.sqrt_sq hb

/-- Two closed segments `[A, B]` and `[C, D]` in `ℝ × ℝ` intersect. -/
def SegIntersect (A B C D : ℝ × ℝ) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ((1 - s) * A.1 + s * B.1, (1 - s) * A.2 + s * B.2) =
    ((1 - t) * C.1 + t * D.1, (1 - t) * C.2 + t * D.2)

lemma SegIntersect.symm {A B C D : ℝ × ℝ} (h : SegIntersect A B C D) :
    SegIntersect C D A B := by
  rcases h with ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
  exact ⟨t, s, ht0, ht1, hs0, hs1, heq.symm⟩

lemma SegIntersect.swap_left {A B C D : ℝ × ℝ} (h : SegIntersect A B C D) :
    SegIntersect B A C D := by
  rcases h with ⟨s, t, hs0, hs1, ht0, ht1, heq⟩
  refine ⟨1 - s, t, by linarith, by linarith, ht0, ht1, ?_⟩
  rw [← heq]; ext <;> ring

lemma SegIntersect.swap_right {A B C D : ℝ × ℝ} (h : SegIntersect A B C D) :
    SegIntersect A B D C :=
  h.symm.swap_left.symm

lemma SegIntersect.self_left (A B C : ℝ × ℝ) : SegIntersect A B A C :=
  ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by ext <;> ring⟩

lemma SegIntersect.rigid {A B C D : ℝ × ℝ} (h : SegIntersect A B C D)
    (c s : ℝ) (t : ℝ × ℝ) :
    let T : ℝ × ℝ → ℝ × ℝ := fun p => (c * p.1 - s * p.2 + t.1, s * p.1 + c * p.2 + t.2)
    SegIntersect (T A) (T B) (T C) (T D) := by
  rcases h with ⟨u, v, hu0, hu1, hv0, hv1, heq⟩
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp at h1 h2
  refine ⟨u, v, hu0, hu1, hv0, hv1, ?_⟩
  ext <;> dsimp
  · linear_combination c * h1 - s * h2
  · linear_combination s * h1 + c * h2

/-- Pasch / cevian lemma: if `[A, C]` and `[B, C]` both intersect `[P, Q]`, then
for every `R` on `[A, B]`, `[R, C]` also intersects `[P, Q]`. -/
lemma segIntersect_cevian {A B C P Q : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hAC : SegIntersect A C P Q) (hBC : SegIntersect B C P Q) :
    SegIntersect ((1 - s) * A.1 + s * B.1, (1 - s) * A.2 + s * B.2) C P Q := by
  rcases hAC.swap_left with ⟨a1, t1, ha10, ha11, ht10, ht11, heq1⟩
  rcases hBC.swap_left with ⟨a2, t2, ha20, ha21, ht20, ht21, heq2⟩
  have h1x := congrArg Prod.fst heq1; have h1y := congrArg Prod.snd heq1
  have h2x := congrArg Prod.fst heq2; have h2y := congrArg Prod.snd heq2
  dsimp at h1x h1y h2x h2y
  by_cases hd : s * a1 + (1 - s) * a2 = 0
  · have h1 : s * a1 = 0 := by nlinarith
    have h2 : (1 - s) * a2 = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with rfl | ha1_0
    · -- s = 0, so R = A
      refine ⟨1 - a1, t1, by linarith, by linarith, ht10, ht11, ?_⟩
      ext <;> dsimp <;> linarith
    · rcases mul_eq_zero.mp h2 with hs1' | ha2_0
      · -- s = 1, so R = B
        have hs_eq : s = 1 := by linarith
        subst hs_eq
        refine ⟨1 - a2, t2, by linarith, by linarith, ht20, ht21, ?_⟩
        ext <;> dsimp <;> linarith
      · -- a1 = 0 and a2 = 0, so C ∈ [P, Q]
        refine ⟨1, t1, zero_le_one, le_rfl, ht10, ht11, ?_⟩
        rw [ha1_0] at h1x h1y
        ext <;> dsimp <;> linarith
  · have hd_pos : 0 < s * a1 + (1 - s) * a2 :=
      lt_of_le_of_ne (by nlinarith) (Ne.symm hd)
    let d := s * a1 + (1 - s) * a2
    let w := s * a1 / d
    let u := a1 * a2 / d
    have hw0 : 0 ≤ w := div_nonneg (mul_nonneg hs0 ha10) (le_of_lt hd_pos)
    have hw1 : w ≤ 1 := (div_le_one hd_pos).mpr (by nlinarith)
    have hu0 : 0 ≤ u := div_nonneg (mul_nonneg ha10 ha20) (le_of_lt hd_pos)
    have hu1 : u ≤ 1 := (div_le_one hd_pos).mpr (by
      nlinarith [mul_nonneg hs0 (mul_nonneg ha10 (show 0 ≤ 1 - a2 by linarith)),
        mul_nonneg (show 0 ≤ 1 - s by linarith) (mul_nonneg ha20 (show 0 ≤ 1 - a1 by linarith))])
    let t := (1 - w) * t1 + w * t2
    have ht0 : 0 ≤ t := by dsimp [t]; nlinarith
    have ht1 : t ≤ 1 := by dsimp [t]; nlinarith
    refine ⟨1 - u, t, by linarith, by linarith, ht0, ht1, ?_⟩
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    ext <;> dsimp [t, u, w]
    · have hcomb : (1 - s * a1 / d) * ((1 - a1) * C.1 + a1 * A.1) +
          (s * a1 / d) * ((1 - a2) * C.1 + a2 * B.1) =
          (1 - s * a1 / d) * ((1 - t1) * P.1 + t1 * Q.1) +
          (s * a1 / d) * ((1 - t2) * P.1 + t2 * Q.1) := by rw [h1x, h2x]
      have hlhs : (1 - (1 - a1 * a2 / d)) * ((1 - s) * A.1 + s * B.1) + (1 - a1 * a2 / d) * C.1 =
          (1 - s * a1 / d) * ((1 - a1) * C.1 + a1 * A.1) +
          (s * a1 / d) * ((1 - a2) * C.1 + a2 * B.1) := by
        have hd_def : d = s * a1 + (1 - s) * a2 := rfl
        field_simp [hd_ne]; rw [hd_def]; ring
      have hrhs : (1 - ((1 - s * a1 / d) * t1 + s * a1 / d * t2)) * P.1 +
          ((1 - s * a1 / d) * t1 + s * a1 / d * t2) * Q.1 =
          (1 - s * a1 / d) * ((1 - t1) * P.1 + t1 * Q.1) +
          (s * a1 / d) * ((1 - t2) * P.1 + t2 * Q.1) := by ring
      linarith
    · have hcomb : (1 - s * a1 / d) * ((1 - a1) * C.2 + a1 * A.2) +
          (s * a1 / d) * ((1 - a2) * C.2 + a2 * B.2) =
          (1 - s * a1 / d) * ((1 - t1) * P.2 + t1 * Q.2) +
          (s * a1 / d) * ((1 - t2) * P.2 + t2 * Q.2) := by rw [h1y, h2y]
      have hlhs : (1 - (1 - a1 * a2 / d)) * ((1 - s) * A.2 + s * B.2) + (1 - a1 * a2 / d) * C.2 =
          (1 - s * a1 / d) * ((1 - a1) * C.2 + a1 * A.2) +
          (s * a1 / d) * ((1 - a2) * C.2 + a2 * B.2) := by
        have hd_def : d = s * a1 + (1 - s) * a2 := rfl
        field_simp [hd_ne]; rw [hd_def]; ring
      have hrhs : (1 - ((1 - s * a1 / d) * t1 + s * a1 / d * t2)) * P.2 +
          ((1 - s * a1 / d) * t1 + s * a1 / d * t2) * Q.2 =
          (1 - s * a1 / d) * ((1 - t1) * P.2 + t1 * Q.2) +
          (s * a1 / d) * ((1 - t2) * P.2 + t2 * Q.2) := by ring
      linarith

/-- Convex cyclic polygon in `ℝ × ℝ` (clockwise orientation, allowing collinear/1D cases):
every ordered triple turns clockwise (`cross2 ≤ 0`) and every pair of alternating chords intersects. -/
def IsConvexCycle {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  (∀ i j k : Fin n, i < j → j < k → cross2 (P j - P i) (P k - P i) ≤ 0) ∧
  (∀ i j k l : Fin n, i < j → j < k → k < l → SegIntersect (P i) (P k) (P j) (P l))

lemma isConvexCycle_three {P : Fin 3 → ℝ × ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h0 : P 0 = (0, 0)) (h2 : P 2 = (L, 0)) (h1y : 0 ≤ (P 1).2) :
    IsConvexCycle P := by
  refine ⟨fun i j k hij hjk => ?_, fun i j k l hij hjk hkl => ?_⟩
  · have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hk : k = 2 := by omega
    subst hi; subst hj; subst hk
    rw [h0, h2]; dsimp [cross2]; nlinarith
  · omega

lemma isConvexCycle_rigid {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : IsConvexCycle P)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (t : ℝ × ℝ) :
    IsConvexCycle (fun i => (c * (P i).1 - s * (P i).2 + t.1, s * (P i).1 + c * (P i).2 + t.2)) := by
  refine ⟨fun i j k hij hjk => ?_, fun i j k l hij hjk hkl => (hP.2 i j k l hij hjk hkl).rigid c s t⟩
  have h := hP.1 i j k hij hjk
  dsimp [cross2] at h ⊢
  have hid : (c * (P j).1 - s * (P j).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) *
      (s * (P k).1 + c * (P k).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) -
      (s * (P j).1 + c * (P j).2 + t.2 - (s * (P i).1 + c * (P i).2 + t.2)) *
      (c * (P k).1 - s * (P k).2 + t.1 - (c * (P i).1 - s * (P i).2 + t.1)) =
      (c ^ 2 + s ^ 2) * (((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P i).1)) := by ring
  rw [hid, hcs, one_mul]; exact h

lemma normalize_upper_convex {m : ℕ} [NeZero m] (hm : 3 ≤ m) {P : Fin m → ℝ × ℝ}
    (hP : IsConvexCycle P) (hL_pos : 0 < pdist (P 0) (P ⟨m - 1, by omega⟩)) :
    ∃ Q : Fin m → ℝ × ℝ,
      IsConvexCycle Q ∧
      Q 0 = (0, 0) ∧
      Q ⟨m - 1, by omega⟩ = (pdist (P 0) (P ⟨m - 1, by omega⟩), 0) ∧
      (∀ i : Fin m, 0 ≤ (Q i).2) ∧
      (∀ i j : Fin m, pdist (Q i) (Q j) = pdist (P i) (P j)) := by
  let L := pdist (P 0) (P ⟨m - 1, by omega⟩)
  let dx := (P ⟨m - 1, by omega⟩).1 - (P 0).1
  let dy := (P ⟨m - 1, by omega⟩).2 - (P 0).2
  let c := dx / L
  let s := -dy / L
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    have := sq_pdist' (P 0) (P ⟨m - 1, by omega⟩)
    dsimp [L, dx, dy] at *; linarith
  let t : ℝ × ℝ := (-(c * (P 0).1 - s * (P 0).2), -(s * (P 0).1 + c * (P 0).2))
  let Q : Fin m → ℝ × ℝ := fun i =>
    (c * (P i).1 - s * (P i).2 + t.1, s * (P i).1 + c * (P i).2 + t.2)
  have hQ : IsConvexCycle Q := isConvexCycle_rigid hP c s hcs t
  have hQ0 : Q 0 = (0, 0) := by ext <;> simp [Q, t]
  have hQm : Q ⟨m - 1, by omega⟩ = (L, 0) := by
    ext
    · dsimp [Q, t]
      rw [show c * (P ⟨m - 1, by omega⟩).1 - s * (P ⟨m - 1, by omega⟩).2 +
          -(c * (P 0).1 - s * (P 0).2) = c * dx - s * dy by dsimp [dx, dy]; ring]
      dsimp [c, s]; rw [show dx / L * dx - -dy / L * dy = (dx ^ 2 + dy ^ 2) / L by ring]
      rw [div_eq_iff (ne_of_gt hL_pos)]
      have := sq_pdist' (P 0) (P ⟨m - 1, by omega⟩); dsimp [L, dx, dy] at *; linarith
    · dsimp [Q, t]
      rw [show s * (P ⟨m - 1, by omega⟩).1 + c * (P ⟨m - 1, by omega⟩).2 +
          -(s * (P 0).1 + c * (P 0).2) = s * dx + c * dy by dsimp [dx, dy]; ring]
      dsimp [c, s]; ring
  refine ⟨Q, hQ, hQ0, hQm, fun i => ?_, fun i j => pdist_rigid c s hcs t⟩
  by_cases hi0 : i = 0
  · subst hi0; rw [hQ0]
  · by_cases him : i = ⟨m - 1, by omega⟩
    · subst him; rw [hQm]
    · have h1 : (0 : Fin m) < i := Fin.pos_iff_ne_zero.mpr hi0
      have h2 : i < ⟨m - 1, by omega⟩ := lt_of_le_of_ne (Nat.le_pred_of_lt i.isLt) him
      have hcr := hQ.1 0 i ⟨m - 1, by omega⟩ h1 h2
      rw [hQ0, hQm] at hcr
      dsimp [cross2] at hcr
      nlinarith

/-- Reinserting a point `R 0` on the segment `[Q 0, Q (n - 1)]` preserves `IsConvexCycle`. -/
lemma isConvexCycle_insert_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) {Q : Fin n → ℝ × ℝ}
    (hQ : IsConvexCycle Q) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let R0 : ℝ × ℝ := ((1 - s) * (Q 0).1 + s * (Q ⟨n - 1, by omega⟩).1,
                       (1 - s) * (Q 0).2 + s * (Q ⟨n - 1, by omega⟩).2)
    let R : Fin (n + 1) → ℝ × ℝ := Fin.cons R0 Q
    IsConvexCycle R := by
  intro R0 R
  have hR_succ : ∀ i : Fin n, R i.succ = Q i := fun i => rfl
  have hR_zero : R 0 = R0 := rfl
  refine ⟨fun i j k hij hjk => ?_, fun i j k l hij hjk hkl => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt hij)
      obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans hij hjk))
      have hjk' : j' < k' := Fin.succ_lt_succ_iff.mp hjk
      rw [hR_zero, hR_succ, hR_succ]
      have haff : cross2 (Q j' - R0) (Q k' - R0) =
          (1 - s) * cross2 (Q j' - Q 0) (Q k' - Q 0) +
          s * cross2 (Q j' - Q ⟨n - 1, by omega⟩) (Q k' - Q ⟨n - 1, by omega⟩) := by
        dsimp [cross2, R0]; ring
      rw [haff]
      have ht1 : cross2 (Q j' - Q 0) (Q k' - Q 0) ≤ 0 := by
        by_cases hj0 : j' = 0
        · subst hj0; simp [cross2]
        · exact hQ.1 0 j' k' (Fin.pos_iff_ne_zero.mpr hj0) hjk'
      have ht2 : cross2 (Q j' - Q ⟨n - 1, by omega⟩) (Q k' - Q ⟨n - 1, by omega⟩) ≤ 0 := by
        by_cases hkn : k' = ⟨n - 1, by omega⟩
        · rw [hkn]; simp [cross2]
        · have hkn_lt : k' < ⟨n - 1, by omega⟩ := lt_of_le_of_ne (Nat.le_pred_of_lt k'.isLt) hkn
          have h := hQ.1 j' k' ⟨n - 1, by omega⟩ hjk' hkn_lt
          dsimp [cross2] at h ⊢; linarith
      nlinarith
    | succ i' =>
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (Fin.succ_pos i') hij))
      obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (Fin.succ_pos i') (lt_trans hij hjk)))
      rw [hR_succ, hR_succ, hR_succ]
      exact hQ.1 i' j' k' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)
  · induction i using Fin.cases with
    | zero =>
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt hij)
      obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans hij hjk))
      obtain ⟨l', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (lt_trans hij hjk) hkl))
      have hjk' : j' < k' := Fin.succ_lt_succ_iff.mp hjk
      have hkl' : k' < l' := Fin.succ_lt_succ_iff.mp hkl
      rw [hR_zero, hR_succ, hR_succ, hR_succ]
      have hAC : SegIntersect (Q 0) (Q k') (Q j') (Q l') := by
        by_cases hj0 : j' = 0
        · subst hj0; exact SegIntersect.self_left _ _ _
        · exact hQ.2 0 j' k' l' (Fin.pos_iff_ne_zero.mpr hj0) hjk' hkl'
      have hBC : SegIntersect (Q ⟨n - 1, by omega⟩) (Q k') (Q j') (Q l') := by
        by_cases hln : l' = ⟨n - 1, by omega⟩
        · rw [hln]; exact (SegIntersect.self_left _ _ _).swap_right
        · have hln_lt : l' < ⟨n - 1, by omega⟩ := lt_of_le_of_ne (Nat.le_pred_of_lt l'.isLt) hln
          exact (hQ.2 j' k' l' ⟨n - 1, by omega⟩ hjk' hkl' hln_lt).symm.swap_left
      exact segIntersect_cevian hs0 hs1 hAC hBC
    | succ i' =>
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (Fin.succ_pos i') hij))
      obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (Fin.succ_pos i') (lt_trans hij hjk)))
      obtain ⟨l', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (Fin.succ_pos i') (lt_trans (lt_trans hij hjk) hkl)))
      rw [hR_succ, hR_succ, hR_succ, hR_succ]
      exact hQ.2 i' j' k' l' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk) (Fin.succ_lt_succ_iff.mp hkl)

/-- Reinserting a point `R (n - 1)` on the segment `[Q (n - 2), Q (n - 1)]` preserves `IsConvexCycle`. -/
lemma isConvexCycle_insert_penult {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ × ℝ}
    (hQ : IsConvexCycle Q) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let Rn1 : ℝ × ℝ := ((1 - s) * (Q ⟨n - 2, by omega⟩).1 + s * (Q ⟨n - 1, by omega⟩).1,
                        (1 - s) * (Q ⟨n - 2, by omega⟩).2 + s * (Q ⟨n - 1, by omega⟩).2)
    let R : Fin (n + 1) → ℝ × ℝ := fun i =>
      if hi : i.val < n - 1 then Q ⟨i.val, by omega⟩
      else if i.val = n - 1 then Rn1
      else Q ⟨n - 1, by omega⟩
    IsConvexCycle R := by
  intro Rn1 R
  have hR_lt : ∀ i : Fin (n + 1), (hi : i.val < n - 1) → R i = Q ⟨i.val, by omega⟩ := fun i hi => by
    simp [R, hi]
  have hR_eq : ∀ i : Fin (n + 1), i.val = n - 1 → R i = Rn1 := fun i hi => by
    simp [R, hi]
  have hR_last : ∀ i : Fin (n + 1), i.val = n → R i = Q ⟨n - 1, by omega⟩ := fun i hi => by
    have hnot1 : ¬ i.val < n - 1 := by omega
    have hnot2 : ¬ i.val = n - 1 := by omega
    simp [R, hnot1, hnot2]
  refine ⟨fun i j k hij hjk => ?_, fun i j k l hij hjk hkl => ?_⟩
  · have hi_lt : i.val < n - 1 := by have := k.isLt; omega
    by_cases hj : j.val = n - 1
    · have hk : k.val = n := by have := k.isLt; omega
      rw [hR_lt i hi_lt, hR_eq j hj, hR_last k hk]
      have hid : cross2 (Rn1 - Q ⟨i.val, by omega⟩) (Q ⟨n - 1, by omega⟩ - Q ⟨i.val, by omega⟩) =
          (1 - s) * cross2 (Q ⟨n - 2, by omega⟩ - Q ⟨i.val, by omega⟩)
            (Q ⟨n - 1, by omega⟩ - Q ⟨i.val, by omega⟩) := by
        dsimp [cross2, Rn1]; ring
      rw [hid]
      have ht : cross2 (Q ⟨n - 2, by omega⟩ - Q ⟨i.val, by omega⟩)
          (Q ⟨n - 1, by omega⟩ - Q ⟨i.val, by omega⟩) ≤ 0 := by
        by_cases hi2 : i.val = n - 2
        · have : (⟨i.val, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext hi2
          rw [this]; simp [cross2]
        · exact hQ.1 ⟨i.val, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
      nlinarith
    · have hj_lt : j.val < n - 1 := by have := k.isLt; omega
      by_cases hk : k.val = n - 1
      · rw [hR_lt i hi_lt, hR_lt j hj_lt, hR_eq k hk]
        have hid : cross2 (Q ⟨j.val, by omega⟩ - Q ⟨i.val, by omega⟩) (Rn1 - Q ⟨i.val, by omega⟩) =
            (1 - s) * cross2 (Q ⟨j.val, by omega⟩ - Q ⟨i.val, by omega⟩)
              (Q ⟨n - 2, by omega⟩ - Q ⟨i.val, by omega⟩) +
            s * cross2 (Q ⟨j.val, by omega⟩ - Q ⟨i.val, by omega⟩)
              (Q ⟨n - 1, by omega⟩ - Q ⟨i.val, by omega⟩) := by
          dsimp [cross2, Rn1]; ring
        rw [hid]
        have ht1 : cross2 (Q ⟨j.val, by omega⟩ - Q ⟨i.val, by omega⟩)
            (Q ⟨n - 2, by omega⟩ - Q ⟨i.val, by omega⟩) ≤ 0 := by
          by_cases hj2 : j.val = n - 2
          · have : (⟨j.val, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext hj2
            rw [this]; dsimp [cross2]; linarith
          · exact hQ.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨n - 2, by omega⟩
              (Fin.lt_def.mpr hij) (Fin.lt_def.mpr (by dsimp; omega))
        have ht2 : cross2 (Q ⟨j.val, by omega⟩ - Q ⟨i.val, by omega⟩)
            (Q ⟨n - 1, by omega⟩ - Q ⟨i.val, by omega⟩) ≤ 0 :=
          hQ.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨n - 1, by omega⟩
            (Fin.lt_def.mpr hij) (Fin.lt_def.mpr (by dsimp; omega))
        nlinarith
      · by_cases hk_last : k.val = n
        · rw [hR_lt i hi_lt, hR_lt j hj_lt, hR_last k hk_last]
          exact hQ.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨n - 1, by omega⟩
            (Fin.lt_def.mpr hij) (Fin.lt_def.mpr (by dsimp; omega))
        · have hk_lt : k.val < n - 1 := by have := k.isLt; omega
          rw [hR_lt i hi_lt, hR_lt j hj_lt, hR_lt k hk_lt]
          exact hQ.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
            (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk)
  · have hi_lt : i.val < n - 1 := by have := l.isLt; omega
    have hj_lt : j.val < n - 1 := by have := l.isLt; omega
    by_cases hk : k.val = n - 1
    · have hl : l.val = n := by have := l.isLt; omega
      rw [hR_lt i hi_lt, hR_lt j hj_lt, hR_eq k hk, hR_last l hl]
      have hAC : SegIntersect (Q ⟨n - 2, by omega⟩) (Q ⟨i.val, by omega⟩)
          (Q ⟨j.val, by omega⟩) (Q ⟨n - 1, by omega⟩) := by
        by_cases hj2 : j.val = n - 2
        · have : (⟨j.val, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext hj2
          rw [this]; exact SegIntersect.self_left _ _ _
        · exact (hQ.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
            (Fin.lt_def.mpr hij) (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))).swap_left
      have hBC : SegIntersect (Q ⟨n - 1, by omega⟩) (Q ⟨i.val, by omega⟩)
          (Q ⟨j.val, by omega⟩) (Q ⟨n - 1, by omega⟩) :=
        (SegIntersect.self_left _ _ _).swap_right
      exact (segIntersect_cevian hs0 hs1 hAC hBC).swap_left
    · have hk_lt : k.val < n - 1 := by have := l.isLt; omega
      by_cases hl : l.val = n - 1
      · rw [hR_lt i hi_lt, hR_lt j hj_lt, hR_lt k hk_lt, hR_eq l hl]
        have hAC : SegIntersect (Q ⟨n - 2, by omega⟩) (Q ⟨j.val, by omega⟩)
            (Q ⟨i.val, by omega⟩) (Q ⟨k.val, by omega⟩) := by
          by_cases hk2 : k.val = n - 2
          · have : (⟨k.val, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext hk2
            rw [this]; exact (SegIntersect.self_left _ _ _).swap_right
          · exact (hQ.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ ⟨n - 2, by omega⟩
              (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk) (Fin.lt_def.mpr (by dsimp; omega))).symm.swap_left
        have hBC : SegIntersect (Q ⟨n - 1, by omega⟩) (Q ⟨j.val, by omega⟩)
            (Q ⟨i.val, by omega⟩) (Q ⟨k.val, by omega⟩) :=
          (hQ.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩
            (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk) (Fin.lt_def.mpr (by dsimp; omega))).symm.swap_left
        exact (segIntersect_cevian hs0 hs1 hAC hBC).symm.swap_right
      · by_cases hl_last : l.val = n
        · rw [hR_lt i hi_lt, hR_lt j hj_lt, hR_lt k hk_lt, hR_last l hl_last]
          exact hQ.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩
            (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk) (Fin.lt_def.mpr (by dsimp; omega))
        · have hl_lt : l.val < n - 1 := by have := l.isLt; omega
          rw [hR_lt i hi_lt, hR_lt j hj_lt, hR_lt k hk_lt, hR_lt l hl_lt]
          exact hQ.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ ⟨l.val, by omega⟩
            (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk) (Fin.lt_def.mpr hkl)

end CycleConvex
