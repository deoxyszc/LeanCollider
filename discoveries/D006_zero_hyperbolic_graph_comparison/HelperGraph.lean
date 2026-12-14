import HelperBase
import Mathlib.Tactic

/-!
# Graph Theory Part: Monotonicity, Tripod Obstruction, and 5-Class Classification
-/

open scoped BigOperators

section Monotonicity

/-- Helper: if `S` is a connected subset of `G` and `f` is constant on `S`, then any
Euclidean model of `G` with respect to `f` is constant on `S`. -/
lemma model_const_on_connected {V : Type*} {G : SimpleGraph V} {X : Type*} [PseudoMetricSpace X]
    {d : ℕ} {g : V → EuclideanSpace ℝ (Fin d)} {F : V → X}
    (hg : ∀ u v, G.Adj u v → dist (g u) (g v) ≤ dist (F u) (F v))
    {S : Set V} (hconn : (G.induce S).Connected)
    (hF : ∀ u ∈ S, ∀ v ∈ S, F u = F v)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : g u = g v := by
  have aux : ∀ {x y : S} (w : (G.induce S).Walk x y), g x.1 = g y.1 := by
    intro x y w
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have hdist : dist (g a.1) (g b.1) ≤ dist (F a.1) (F b.1) := hg a.1 b.1 hab
      rw [hF a.1 a.2 b.1 b.2, dist_self] at hdist
      have h0 : dist (g a.1) (g b.1) = 0 := le_antisymm hdist dist_nonneg
      exact (dist_eq_zero.mp h0).trans ih
  obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  exact aux w

/-- Monotonicity of `MeetsComparison` under `HasFusionMinor`:
if `H ≺ G` and `G` meets comparison on `X`, then `H` meets comparison on `X`. -/
theorem meetsComparison_of_hasFusionMinor {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {X : Type*} [PseudoMetricSpace X]
    (hminor : HasFusionMinor H G) (hG : MeetsComparison G X) :
    MeetsComparison H X := by
  intro f
  by_cases hU : Nonempty U
  · classical
    obtain ⟨S, hne, hdisj, hconn, hadj, hnonadj⟩ := hminor
    let u₀ : U := Classical.arbitrary U
    let F : V → X := fun v =>
      if h : ∃ u : U, v ∈ S u then f (Classical.choose h) else f u₀
    have hF_mem : ∀ u (v : V), v ∈ S u → F v = f u := by
      intro u v hv
      have hex : ∃ u' : U, v ∈ S u' := ⟨u, hv⟩
      dsimp only [F]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hspec : v ∈ S (Classical.choose hex) := Classical.choose_spec hex
      by_contra hne_u
      have hd : Disjoint (S (Classical.choose hex)) (S u) := hdisj _ _ (fun h => hne_u (congrArg f h))
      exact Set.disjoint_left.mp hd hspec hv
    obtain ⟨d, g, hg_edge, hg_non⟩ := hG F
    let rep : U → V := fun u => Classical.choose (hne u)
    have hrep : ∀ u, rep u ∈ S u := fun u => Classical.choose_spec (hne u)
    refine ⟨d, fun u => g (rep u), ?_, ?_⟩
    · intro u₁ u₂ hu
      obtain ⟨v₁, hv₁, v₂, hv₂, hadjG⟩ := hadj u₁ u₂ hu
      have h1 : g (rep u₁) = g v₁ :=
        model_const_on_connected hg_edge (hconn u₁)
          (fun x hx y hy => by rw [hF_mem u₁ x hx, hF_mem u₁ y hy]) (hrep u₁) hv₁
      have h2 : g (rep u₂) = g v₂ :=
        model_const_on_connected hg_edge (hconn u₂)
          (fun x hx y hy => by rw [hF_mem u₂ x hx, hF_mem u₂ y hy]) (hrep u₂) hv₂
      dsimp only
      rw [h1, h2]
      calc dist (g v₁) (g v₂) ≤ dist (F v₁) (F v₂) := hg_edge v₁ v₂ hadjG
        _ = dist (f u₁) (f u₂) := by rw [hF_mem u₁ v₁ hv₁, hF_mem u₂ v₂ hv₂]
    · intro u₁ u₂ hne_u hnon
      obtain ⟨v₁, hv₁, v₂, hv₂, hnonG⟩ := hnonadj u₁ u₂ hne_u hnon
      have hv_ne : v₁ ≠ v₂ := by
        intro heq
        subst heq
        exact Set.disjoint_left.mp (hdisj u₁ u₂ hne_u) hv₁ hv₂
      have h1 : g (rep u₁) = g v₁ :=
        model_const_on_connected hg_edge (hconn u₁)
          (fun x hx y hy => by rw [hF_mem u₁ x hx, hF_mem u₁ y hy]) (hrep u₁) hv₁
      have h2 : g (rep u₂) = g v₂ :=
        model_const_on_connected hg_edge (hconn u₂)
          (fun x hx y hy => by rw [hF_mem u₂ x hx, hF_mem u₂ y hy]) (hrep u₂) hv₂
      dsimp only
      rw [h1, h2]
      calc dist (f u₁) (f u₂) = dist (F v₁) (F v₂) := by rw [hF_mem u₁ v₁ hv₁, hF_mem u₂ v₂ hv₂]
        _ ≤ dist (g v₁) (g v₂) := hg_non v₁ v₂ hv_ne hnonG
  · refine ⟨0, fun u => (hU ⟨u⟩).elim, fun u => (hU ⟨u⟩).elim, fun u => (hU ⟨u⟩).elim⟩

end Monotonicity

section Obstructions

/-- `UnitTripod` fails `tripodGraph`-comparison (`9 < 12` squared-distance obstruction). -/
theorem tripod_not_meetsComparison : ¬ MeetsComparison tripodGraph UnitTripod := by
  intro h
  obtain ⟨d, g, hg_edge, hg_non⟩ := h UnitTripod.mk
  have he : ∀ i : Fin 4, i ≠ 0 → ‖g i - g 0‖ ^ 2 ≤ 1 := by
    intro i hi
    have hadj : tripodGraph.Adj i 0 := Or.inr ⟨rfl, hi⟩
    have hd : dist (g i) (g 0) ≤ dist (UnitTripod.mk i) (UnitTripod.mk 0) := hg_edge i 0 hadj
    have hdist : dist (UnitTripod.mk i) (UnitTripod.mk 0) = 1 := by
      change tripodDist ⟨i⟩ ⟨0⟩ = 1
      simp [tripodDist, hi]
    rw [hdist, dist_eq_norm] at hd
    have hnn : 0 ≤ ‖g i - g 0‖ := norm_nonneg _
    nlinarith
  have hn : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → 4 ≤ ‖g i - g j‖ ^ 2 := by
    intro i j hi hj hij
    have hnon : ¬ tripodGraph.Adj i j := by
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction
    have hd : dist (UnitTripod.mk i) (UnitTripod.mk j) ≤ dist (g i) (g j) := hg_non i j hij hnon
    have hdist : dist (UnitTripod.mk i) (UnitTripod.mk j) = 2 := by
      change tripodDist ⟨i⟩ ⟨j⟩ = 2
      simp [tripodDist, hi, hj, hij]
    rw [hdist, dist_eq_norm] at hd
    nlinarith
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  have h3 := he 3 (by decide)
  have h12 := hn 1 2 (by decide) (by decide) (by decide)
  have h23 := hn 2 3 (by decide) (by decide) (by decide)
  have h13 := hn 1 3 (by decide) (by decide) (by decide)
  let u₁ := g 1 - g 0
  let u₂ := g 2 - g 0
  let u₃ := g 3 - g 0
  have hid :
      ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₃‖ ^ 2 + ‖u₁ - u₃‖ ^ 2 + ‖u₁ + u₂ + u₃‖ ^ 2 =
        3 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2) := by
    simp only [sq, ← real_inner_self_eq_norm_mul_norm]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm]
    ring
  have hsub12 : g 1 - g 2 = u₁ - u₂ := by simp [u₁, u₂]
  have hsub23 : g 2 - g 3 = u₂ - u₃ := by simp [u₂, u₃]
  have hsub13 : g 1 - g 3 = u₁ - u₃ := by simp [u₁, u₃]
  rw [hsub12] at h12
  rw [hsub23] at h23
  rw [hsub13] at h13
  have hnn : 0 ≤ ‖u₁ + u₂ + u₃‖ ^ 2 := sq_nonneg _
  linarith

/-- `(3) → (4)`: If `UnitTripod` meets `Γ`-comparison, then `Γ` has no `T_3` fusion minor. -/
theorem no_tripod_minor_of_unitTripod_meetsComparison {V : Type*} {Γ : SimpleGraph V}
    (h : MeetsComparison Γ UnitTripod) : ¬ HasFusionMinor tripodGraph Γ :=
  fun hm => tripod_not_meetsComparison (meetsComparison_of_hasFusionMinor hm h)

/-- `UnitTripod` embeds isometrically into `Tripod`. -/
lemma meetsComparison_unitTripod_of_tripod {V : Type*} {Γ : SimpleGraph V}
    (h : MeetsComparison Γ Tripod) : MeetsComparison Γ UnitTripod := by
  intro f
  let ι : UnitTripod → Tripod := fun x => match x.1 with
    | 0 => .inl ()
    | 1 => .inr (0, ⟨1, one_pos⟩)
    | 2 => .inr (1, ⟨1, one_pos⟩)
    | 3 => .inr (2, ⟨1, one_pos⟩)
  have hι : ∀ a b : UnitTripod, dist (ι a) (ι b) = dist a b := by
    intro a b
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    fin_cases a <;> fin_cases b <;>
      simp [ι, dist, fullTripodDist, tripodDist] <;> norm_num
  obtain ⟨d, g, hg_e, hg_n⟩ := h (fun v => ι (f v))
  refine ⟨d, g, ?_, ?_⟩
  · intro u v huv; rw [← hι]; exact hg_e u v huv
  · intro u v hne hnon; rw [← hι]; exact hg_n u v hne hnon

private lemma midpoint_neg {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : 2 ≤ ‖a - b‖) : a = -b := by
  have hsq : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    simp only [sq, ← real_inner_self_eq_norm_mul_norm]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have hab2 : 4 ≤ ‖a - b‖ ^ 2 := by nlinarith
  have h0 : ‖a + b‖ ^ 2 ≤ 0 := by linarith
  have h0' : ‖a + b‖ = 0 := by nlinarith [norm_nonneg (a + b)]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h0')

/-- `Tripod` fails `k1JoinP4`-comparison. -/
theorem k1JoinP4_not_meetsComparison : ¬ MeetsComparison k1JoinP4 Tripod := by
  intro h
  let f : Unit ⊕ Fin 4 → Tripod := fun v => match v with
    | .inl () => .inl ()
    | .inr 0 => .inr (0, ⟨1, one_pos⟩)
    | .inr 1 => .inr (2, ⟨1, one_pos⟩)
    | .inr 2 => .inr (2, ⟨2, by norm_num⟩)
    | .inr 3 => .inr (1, ⟨1, one_pos⟩)
  obtain ⟨d, g, hg_e, hg_n⟩ := h f
  let u := g (.inl ())
  have h0u : ‖g (.inr 0) - u‖ ≤ 1 := by
    have this := hg_e (.inr 0) (.inl ()) trivial
    have hfd : dist (f (.inr 0)) (f (.inl ())) = 1 := by simp [f, dist, fullTripodDist]
    rw [hfd, dist_eq_norm] at this; exact this
  have h1u : ‖g (.inr 1) - u‖ ≤ 1 := by
    have this := hg_e (.inr 1) (.inl ()) trivial
    have hfd : dist (f (.inr 1)) (f (.inl ())) = 1 := by simp [f, dist, fullTripodDist]
    rw [hfd, dist_eq_norm] at this; exact this
  have h3u : ‖g (.inr 3) - u‖ ≤ 1 := by
    have this := hg_e (.inr 3) (.inl ()) trivial
    have hfd : dist (f (.inr 3)) (f (.inl ())) = 1 := by simp [f, dist, fullTripodDist]
    rw [hfd, dist_eq_norm] at this; exact this
  have h03 : 2 ≤ ‖g (.inr 0) - g (.inr 3)‖ := by
    have := hg_n (.inr 0) (.inr 3) (by decide) (by simp [k1JoinP4])
    have hfd : dist (f (.inr 0)) (f (.inr 3)) = 2 := by
      simp [f, dist, fullTripodDist]; norm_num
    rw [hfd, dist_eq_norm] at this; exact this
  have h13 : 2 ≤ ‖g (.inr 1) - g (.inr 3)‖ := by
    have := hg_n (.inr 1) (.inr 3) (by decide) (by simp [k1JoinP4])
    have hfd : dist (f (.inr 1)) (f (.inr 3)) = 2 := by
      simp [f, dist, fullTripodDist]; norm_num
    rw [hfd, dist_eq_norm] at this; exact this
  have heq0 : g (.inr 0) - u = -(g (.inr 3) - u) := by
    refine midpoint_neg h0u h3u ?_
    simpa [sub_sub_sub_cancel_right] using h03
  have heq1 : g (.inr 1) - u = -(g (.inr 3) - u) := by
    refine midpoint_neg h1u h3u ?_
    simpa [sub_sub_sub_cancel_right] using h13
  have h01 : g (.inr 0) = g (.inr 1) := by
    have : g (.inr 0) - u = g (.inr 1) - u := heq0.trans heq1.symm
    exact sub_left_inj.mp this
  have h02 : 3 ≤ dist (g (.inr 0)) (g (.inr 2)) := by
    have := hg_n (.inr 0) (.inr 2) (by decide) (by simp [k1JoinP4])
    have hfd : dist (f (.inr 0)) (f (.inr 2)) = 3 := by
      simp [f, dist, fullTripodDist]; norm_num
    linarith
  have h12 : dist (g (.inr 1)) (g (.inr 2)) ≤ 1 := by
    have := hg_e (.inr 1) (.inr 2) (by simp [k1JoinP4])
    have hfd : dist (f (.inr 1)) (f (.inr 2)) = 1 := by
      simp [f, dist, fullTripodDist]; norm_num
    linarith
  rw [h01] at h02
  linarith

/-- `Tripod` fails `k222`-comparison. -/
theorem k222_not_meetsComparison : ¬ MeetsComparison k222 Tripod := by
  intro h
  let f : Fin 3 × Fin 2 → Tripod := fun p => match p with
    | (0, 0) => .inr (1, ⟨1, one_pos⟩)
    | (0, 1) => .inr (2, ⟨1, one_pos⟩)
    | (1, 0) => .inr (2, ⟨1 / 2, by norm_num⟩)
    | (1, 1) => .inl ()
    | (2, 0) => .inr (0, ⟨1, one_pos⟩)
    | (2, 1) => .inr (2, ⟨1, one_pos⟩)
  obtain ⟨d, g, hg_e, hg_n⟩ := h f
  let u := g (1, 1)
  have he_u : ∀ p : Fin 3 × Fin 2, p ≠ (1, 1) → k222.Adj p (1, 1) →
      dist (f p) (f (1, 1)) = 1 → ‖g p - u‖ ≤ 1 := by
    intro p _ hadj hfd
    have := hg_e p (1, 1) hadj
    rw [hfd, dist_eq_norm] at this; exact this
  have ha0u : ‖g (0, 0) - u‖ ≤ 1 := he_u (0, 0) (by decide) (by simp [k222]) (by simp [f, dist, fullTripodDist])
  have ha1u : ‖g (0, 1) - u‖ ≤ 1 := he_u (0, 1) (by decide) (by simp [k222]) (by simp [f, dist, fullTripodDist])
  have hc0u : ‖g (2, 0) - u‖ ≤ 1 := he_u (2, 0) (by decide) (by simp [k222]) (by simp [f, dist, fullTripodDist])
  have hc1u : ‖g (2, 1) - u‖ ≤ 1 := he_u (2, 1) (by decide) (by simp [k222]) (by simp [f, dist, fullTripodDist])
  have ha0c0 : 2 ≤ ‖g (0, 0) - g (2, 0)‖ := by
    have := hg_n (0, 0) (2, 0) (by decide) (by simp [k222])
    have hfd : dist (f (0, 0)) (f (2, 0)) = 2 := by simp [f, dist, fullTripodDist]; norm_num
    rw [hfd, dist_eq_norm] at this; exact this
  have ha1c0 : 2 ≤ ‖g (0, 1) - g (2, 0)‖ := by
    have := hg_n (0, 1) (2, 0) (by decide) (by simp [k222])
    have hfd : dist (f (0, 1)) (f (2, 0)) = 2 := by simp [f, dist, fullTripodDist]; norm_num
    rw [hfd, dist_eq_norm] at this; exact this
  have hc1a0 : 2 ≤ ‖g (2, 1) - g (0, 0)‖ := by
    have := hg_n (2, 1) (0, 0) (by decide) (by simp [k222])
    have hfd : dist (f (2, 1)) (f (0, 0)) = 2 := by simp [f, dist, fullTripodDist]; norm_num
    rw [hfd, dist_eq_norm] at this; exact this
  have heqa0 : g (0, 0) - u = -(g (2, 0) - u) :=
    midpoint_neg ha0u hc0u (by simpa [sub_sub_sub_cancel_right] using ha0c0)
  have heqa1 : g (0, 1) - u = -(g (2, 0) - u) :=
    midpoint_neg ha1u hc0u (by simpa [sub_sub_sub_cancel_right] using ha1c0)
  have heqc1 : g (2, 1) - u = -(g (0, 0) - u) :=
    midpoint_neg hc1u ha0u (by simpa [sub_sub_sub_cancel_right] using hc1a0)
  have ha1_eq : g (0, 1) = g (0, 0) := sub_left_inj.mp (heqa1.trans heqa0.symm)
  have hc1_eq : g (2, 1) = g (2, 0) := sub_left_inj.mp (by rw [heqc1, heqa0, neg_neg])
  have h2_le : 2 ≤ dist (g (0, 1)) (g (2, 1)) := by
    rw [ha1_eq, hc1_eq, dist_eq_norm]; exact ha0c0
  have ha1b0 : dist (g (0, 1)) (g (1, 0)) ≤ 1 / 2 := by
    have := hg_e (0, 1) (1, 0) (by simp [k222])
    have hfd : dist (f (0, 1)) (f (1, 0)) = 1 / 2 := by
      simp [f, dist, fullTripodDist]; norm_num
    linarith
  have hb0c1 : dist (g (1, 0)) (g (2, 1)) ≤ 1 / 2 := by
    have := hg_e (1, 0) (2, 1) (by simp [k222])
    have hfd : dist (f (1, 0)) (f (2, 1)) = 1 / 2 := by
      simp [f, dist, fullTripodDist]; norm_num
    linarith
  have htri := dist_triangle (g (0, 1)) (g (1, 0)) (g (2, 1))
  linarith

/-- `(2) → (3)`: If `Tripod` meets `Γ`-comparison, then `Γ` forbids `T_3`, `K_1 ∨ P_4`, and `K_{2,2,2}`. -/
theorem no_three_minors_of_tripod_meetsComparison {V : Type*} {Γ : SimpleGraph V}
    (h : MeetsComparison Γ Tripod) :
    ¬ HasFusionMinor tripodGraph Γ ∧ ¬ HasFusionMinor k1JoinP4 Γ ∧ ¬ HasFusionMinor k222 Γ :=
  ⟨no_tripod_minor_of_unitTripod_meetsComparison (meetsComparison_unitTripod_of_tripod h),
   fun hm => k1JoinP4_not_meetsComparison (meetsComparison_of_hasFusionMinor hm h),
   fun hm => k222_not_meetsComparison (meetsComparison_of_hasFusionMinor hm h)⟩

/-- Helper to construct `HasFusionMinor tripodGraph Γ` from 4 explicit `Finset V` blocks. -/
lemma hasFusionMinor_tripod_of_finsets {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (C L₁ L₂ L₃ : Finset V)
    (hneC : C.Nonempty) (hne1 : L₁.Nonempty) (hne2 : L₂.Nonempty) (hne3 : L₃.Nonempty)
    (hC1 : Disjoint C L₁) (hC2 : Disjoint C L₂) (hC3 : Disjoint C L₃)
    (h12 : Disjoint L₁ L₂) (h13 : Disjoint L₁ L₃) (h23 : Disjoint L₂ L₃)
    (hcC : (Γ.induce (C : Set V)).Connected)
    (hc1 : (Γ.induce (L₁ : Set V)).Connected)
    (hc2 : (Γ.induce (L₂ : Set V)).Connected)
    (hc3 : (Γ.induce (L₃ : Set V)).Connected)
    (ha1 : ∃ c ∈ C, ∃ l ∈ L₁, Γ.Adj c l)
    (ha2 : ∃ c ∈ C, ∃ l ∈ L₂, Γ.Adj c l)
    (ha3 : ∃ c ∈ C, ∃ l ∈ L₃, Γ.Adj c l)
    (hn12 : ∃ l₁ ∈ L₁, ∃ l₂ ∈ L₂, ¬ Γ.Adj l₁ l₂)
    (hn13 : ∃ l₁ ∈ L₁, ∃ l₃ ∈ L₃, ¬ Γ.Adj l₁ l₃)
    (hn23 : ∃ l₂ ∈ L₂, ∃ l₃ ∈ L₃, ¬ Γ.Adj l₂ l₃) :
    HasFusionMinor tripodGraph Γ := by
  let S : Fin 4 → Set V := fun i => match i with
    | 0 => C
    | 1 => L₁
    | 2 => L₂
    | 3 => L₃
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simpa [S] using ‹_›
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals simp only [S, Finset.disjoint_coe]
    · exact hC1
    · exact hC2
    · exact hC3
    · exact hC1.symm
    · exact h12
    · exact h13
    · exact hC2.symm
    · exact h12.symm
    · exact h23
    · exact hC3.symm
    · exact h13.symm
    · exact h23.symm
  · intro i; fin_cases i <;> simpa [S] using ‹_›
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [tripodGraph] at hij
    · exact ha1
    · exact ha2
    · exact ha3
    · obtain ⟨c, hc, l, hl, h⟩ := ha1; exact ⟨l, hl, c, hc, h.symm⟩
    · obtain ⟨c, hc, l, hl, h⟩ := ha2; exact ⟨l, hl, c, hc, h.symm⟩
    · obtain ⟨c, hc, l, hl, h⟩ := ha3; exact ⟨l, hl, c, hc, h.symm⟩
  · intro i j hij hnon
    fin_cases i <;> fin_cases j <;> simp [tripodGraph] at hnon <;> try exact (hij rfl).elim
    · exact hn12
    · exact hn13
    · obtain ⟨l₁, h₁, l₂, h₂, h⟩ := hn12; exact ⟨l₂, h₂, l₁, h₁, fun ha => h ha.symm⟩
    · exact hn23
    · obtain ⟨l₁, h₁, l₃, h₃, h⟩ := hn13; exact ⟨l₃, h₃, l₁, h₁, fun ha => h ha.symm⟩
    · obtain ⟨l₂, h₂, l₃, h₃, h⟩ := hn23; exact ⟨l₃, h₃, l₂, h₂, fun ha => h ha.symm⟩

/-- `HasFusionMinor tripodGraph k1JoinO3` (7-vertex witness). -/
theorem k1JoinO3_has_tripod_minor : HasFusionMinor tripodGraph k1JoinO3 := by
  let c₀ : Unit ⊕ (Fin 3 × Fin 2) := .inl ()
  let a₀ : Unit ⊕ (Fin 3 × Fin 2) := .inr (0, 0)
  let a₁ : Unit ⊕ (Fin 3 × Fin 2) := .inr (0, 1)
  let b₀ : Unit ⊕ (Fin 3 × Fin 2) := .inr (1, 0)
  let b₁ : Unit ⊕ (Fin 3 × Fin 2) := .inr (1, 1)
  let d₀ : Unit ⊕ (Fin 3 × Fin 2) := .inr (2, 0)
  let d₁ : Unit ⊕ (Fin 3 × Fin 2) := .inr (2, 1)
  refine hasFusionMinor_tripod_of_finsets {c₀} {a₀, b₀} {a₁, d₀} {b₁, d₁}
    (by simp) (by simp) (by simp) (by simp)
    (by simp [c₀, a₀, b₀]) (by simp [c₀, a₁, d₀]) (by simp [c₀, b₁, d₁])
    (by simp [a₀, b₀, a₁, d₀]) (by simp [a₀, b₀, b₁, d₁]) (by simp [a₁, d₀, b₁, d₁])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine { nonempty := ⟨⟨c₀, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨a₀, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    have hadj : k1JoinO3.Adj a₀ b₀ := by simp [k1JoinO3, octahedron, a₀, b₀]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj)
    · exact SimpleGraph.Adj.reachable (by exact hadj.symm)
    · exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨a₁, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    have hadj : k1JoinO3.Adj a₁ d₀ := by simp [k1JoinO3, octahedron, a₁, d₀]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj)
    · exact SimpleGraph.Adj.reachable (by exact hadj.symm)
    · exact SimpleGraph.Reachable.refl _
  · refine { nonempty := ⟨⟨b₁, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    have hadj : k1JoinO3.Adj b₁ d₁ := by simp [k1JoinO3, octahedron, b₁, d₁]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj)
    · exact SimpleGraph.Adj.reachable (by exact hadj.symm)
    · exact SimpleGraph.Reachable.refl _
  · exact ⟨c₀, by simp, a₀, by simp, by simp [k1JoinO3, c₀, a₀]⟩
  · exact ⟨c₀, by simp, a₁, by simp, by simp [k1JoinO3, c₀, a₁]⟩
  · exact ⟨c₀, by simp, b₁, by simp, by simp [k1JoinO3, c₀, b₁]⟩
  · exact ⟨a₀, by simp, a₁, by simp, by simp [k1JoinO3, octahedron, a₀, a₁]⟩
  · exact ⟨b₀, by simp, b₁, by simp, by simp [k1JoinO3, octahedron, b₀, b₁]⟩
  · exact ⟨d₀, by simp, d₁, by simp, by simp [k1JoinO3, octahedron, d₀, d₁]⟩

/-- For all `k ≥ 4`, `HasFusionMinor tripodGraph (octahedron k)`. -/
theorem octahedron_ge4_has_tripod_minor (k : ℕ) (hk : 4 ≤ k) :
    HasFusionMinor tripodGraph (octahedron k) := by
  let f0 : Fin k := ⟨0, by omega⟩
  let f1 : Fin k := ⟨1, by omega⟩
  let f2 : Fin k := ⟨2, by omega⟩
  let f3 : Fin k := ⟨3, by omega⟩
  let c₀ : Fin k × Fin 2 := (f3, 0)
  let a₀ : Fin k × Fin 2 := (f0, 0)
  let a₁ : Fin k × Fin 2 := (f0, 1)
  let b₀ : Fin k × Fin 2 := (f1, 0)
  let b₁ : Fin k × Fin 2 := (f1, 1)
  let d₀ : Fin k × Fin 2 := (f2, 0)
  let d₁ : Fin k × Fin 2 := (f2, 1)
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have h03 : f0 ≠ f3 := by simp [f0, f3, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  have h13 : f1 ≠ f3 := by simp [f1, f3, Fin.ext_iff]
  have h23 : f2 ≠ f3 := by simp [f2, f3, Fin.ext_iff]
  refine hasFusionMinor_tripod_of_finsets {c₀} {a₀, b₀} {a₁, d₀} {b₁, d₁}
    (by simp) (by simp) (by simp) (by simp)
    (by simp [c₀, a₀, b₀, h03.symm, h13.symm])
    (by simp [c₀, a₁, d₀, h03.symm, h23.symm])
    (by simp [c₀, b₁, d₁, h13.symm, h23.symm])
    (by simp [a₀, b₀, a₁, d₀, h01, h02.symm, h12.symm])
    (by simp [a₀, b₀, b₁, d₁, h12.symm])
    (by simp [a₁, d₀, b₁, d₁, h01.symm, h02.symm])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine { nonempty := ⟨⟨c₀, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _
  · refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    have hadj : (octahedron k).Adj a₀ b₀ := h01
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj)
    · exact SimpleGraph.Adj.reachable (by exact hadj.symm)
    · exact SimpleGraph.Reachable.refl _
  · refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    have hadj : (octahedron k).Adj a₁ d₀ := h02
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj)
    · exact SimpleGraph.Adj.reachable (by exact hadj.symm)
    · exact SimpleGraph.Reachable.refl _
  · refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    have hadj : (octahedron k).Adj b₁ d₁ := h12
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by exact hadj)
    · exact SimpleGraph.Adj.reachable (by exact hadj.symm)
    · exact SimpleGraph.Reachable.refl _
  · exact ⟨c₀, by simp, a₀, by simp, h03.symm⟩
  · exact ⟨c₀, by simp, a₁, by simp, h03.symm⟩
  · exact ⟨c₀, by simp, b₁, by simp, h13.symm⟩
  · exact ⟨a₀, by simp, a₁, by simp, by simp [octahedron, a₀, a₁]⟩
  · exact ⟨b₀, by simp, b₁, by simp, by simp [octahedron, b₀, b₁]⟩
  · exact ⟨d₀, by simp, d₁, by simp, by simp [octahedron, d₀, d₁]⟩

/-- For all `k ≥ 2` (in particular `k ≥ 4`), `HasFusionMinor (cycleGraph 4) (octahedron k)`. -/
theorem octahedron_ge2_has_c4_minor (k : ℕ) (hk : 2 ≤ k) :
    HasFusionMinor (cycleGraph 4) (octahedron k) := by
  let f0 : Fin k := ⟨0, by omega⟩
  let f1 : Fin k := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  let S : Fin 4 → Set (Fin k × Fin 2) := fun i => match i with
    | 0 => {(f0, 0)}
    | 1 => {(f1, 0)}
    | 2 => {(f0, 1)}
    | 3 => {(f1, 1)}
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [S]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals simp [S, h01, h01.symm]
  · intro i
    fin_cases i <;>
      · refine { nonempty := ⟨⟨_, rfl⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
        simp only [S, Set.mem_singleton_iff] at hx hy; subst hx; subst hy
        exact SimpleGraph.Reachable.refl _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleGraph] at hij
    all_goals first | (exfalso; revert hij; decide) | simp [S, octahedron, h01, h01.symm]
  · intro i j hij hnon
    fin_cases i <;> fin_cases j <;> simp [cycleGraph] at hnon <;> try exact (hij rfl).elim
    all_goals first | (exfalso; revert hnon; decide) | simp [S, octahedron]

end Obstructions
