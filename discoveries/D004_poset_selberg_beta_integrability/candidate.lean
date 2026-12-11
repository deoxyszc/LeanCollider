import Helper
import PaperLib.NumberTheory.MultipleZeta.PosetIntegral
import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.Cluster
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exact Integrability Criterion for Inhomogeneous Signed Selberg–Beta Integrals on Order Polytopes

For an arbitrary finite poset `P`, arbitrary real endpoint weights `a b : P → ℝ`, and arbitrary
real pairwise coupling exponents `c : P → P → ℝ` (with no symmetry, comparability, or sign
assumptions), we establish a complete necessary and sufficient criterion for the Lebesgue
integrability of
`(∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) * ∏ pq ∈ univ.offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2)`
over `MultipleZeta.orderPolytope P`.

Integrability holds if and only if:
1. for every nonempty upper set `U`, `0 < (∑ u ∈ U, a u) + ∑ pq ∈ U.offDiag, c pq.1 pq.2`;
2. for every nonempty lower set `D`, `0 < (∑ d ∈ D, b d) + ∑ pq ∈ D.offDiag, c pq.1 pq.2`;
3. for every order-convex subset `K` (`Set.OrdConnected`) with `2 ≤ K.card`,
   `0 < ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, c pq.1 pq.2`.

As a direct specialization to the discrete poset (antichain), we upgrade
`Real.integrableOn_selbergAbsKernel` from `PaperLib.Analysis.SpecialFunctions.SelbergIntegral.Cluster`
to a sharp `↔` characterization on `(0, 1)^n`.
-/

open MeasureTheory Set BigOperators PosetSelbergHelper
open scoped Classical

namespace PosetSelbergIntegral

section ExponentFunctional

private def J_u {n : ℕ} (i : Fin n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun k : Fin (n + 1) ↦ k.1 ≤ i.1

private def J_d {n : ℕ} (i : Fin n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun k : Fin (n + 1) ↦ i.1 < k.1

private def J_e {P : Type*} [Fintype P] (e : Fin (Fintype.card P) ≃ P) (pq : P × P) :
    Finset (Fin (Fintype.card P + 1)) :=
  Finset.univ.filter fun k : Fin (Fintype.card P + 1) ↦
    min (e.symm pq.1).1 (e.symm pq.2).1 < k.1 ∧ k.1 ≤ max (e.symm pq.1).1 (e.symm pq.2).1

private lemma J_u_nonempty {n : ℕ} (i : Fin n) : (J_u i).Nonempty :=
  ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩

private lemma J_d_nonempty {n : ℕ} (i : Fin n) : (J_d i).Nonempty :=
  ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩

private lemma J_e_nonempty {P : Type*} [Fintype P] (e : Fin (Fintype.card P) ≃ P)
    {pq : P × P} (hne : pq.1 ≠ pq.2) : (J_e e pq).Nonempty := by
  have hne' : (e.symm pq.1).1 ≠ (e.symm pq.2).1 := fun h ↦
    hne (e.symm.injective (Fin.ext h))
  have hlt : min (e.symm pq.1).1 (e.symm pq.2).1 < max (e.symm pq.1).1 (e.symm pq.2).1 := by
    omega
  have hmax_lt : max (e.symm pq.1).1 (e.symm pq.2).1 < Fintype.card P + 1 :=
    (max_lt (e.symm pq.1).2 (e.symm pq.2).2).trans (Nat.lt_succ_self _)
  exact ⟨⟨max (e.symm pq.1).1 (e.symm pq.2).1, hmax_lt⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, le_rfl⟩⟩

private noncomputable def expSum {P : Type*} [Fintype P]
    (a b : P → ℝ) (c : P → P → ℝ) (e : Fin (Fintype.card P) ≃ P)
    (S : Finset (Fin (Fintype.card P + 1))) : ℝ :=
  (S.card : ℝ) +
    (∑ i : Fin (Fintype.card P), if J_u i ⊆ S then a (e i) - 1 else 0) +
    (∑ i : Fin (Fintype.card P), if J_d i ⊆ S then b (e i) - 1 else 0) +
    (∑ pq ∈ (Finset.univ : Finset P).offDiag, if J_e e pq ⊆ S then c pq.1 pq.2 else 0)

private lemma expSum_empty {P : Type*} [Fintype P]
    (a b : P → ℝ) (c : P → P → ℝ) (e : Fin (Fintype.card P) ≃ P) :
    expSum a b c e ∅ = 0 := by
  unfold expSum
  have h1 : ∀ i : Fin (Fintype.card P), ¬ J_u i ⊆ ∅ := fun i h ↦
    (J_u_nonempty i).ne_empty (Finset.subset_empty.mp h)
  have h2 : ∀ i : Fin (Fintype.card P), ¬ J_d i ⊆ ∅ := fun i h ↦
    (J_d_nonempty i).ne_empty (Finset.subset_empty.mp h)
  have h3 : ∀ pq ∈ (Finset.univ : Finset P).offDiag, J_e e pq ≠ ∅ := fun pq hpq ↦
    (J_e_nonempty e (Finset.mem_offDiag.mp hpq).2.2).ne_empty
  simp [h1, h2]
  exact Finset.sum_eq_zero fun pq hpq ↦ ite_eq_right (fun h ↦ absurd h (h3 pq hpq))

private lemma interval_subset_split {n l r a b : ℕ}
    {S I S' : Finset (Fin (n + 1))}
    (hI : I = Finset.univ.filter fun k : Fin (n + 1) ↦ l ≤ k.1 ∧ k.1 ≤ r)
    (hS_eq : S = I ∪ S') (hdisj : Disjoint I S')
    (hS_min : ∀ k ∈ S, l ≤ k.1)
    (hS'_gt : ∀ k ∈ S', r + 1 < k.1)
    (J : Finset (Fin (n + 1)))
    (hJ : J = Finset.univ.filter fun k : Fin (n + 1) ↦ a ≤ k.1 ∧ k.1 ≤ b)
    (hJne : J.Nonempty) (hab : a ≤ b) (hb : b ≤ n) :
    (J ⊆ S ↔ J ⊆ I ∨ J ⊆ S') ∧ ¬ (J ⊆ I ∧ J ⊆ S') := by
  have hnotboth : ¬ (J ⊆ I ∧ J ⊆ S') := fun ⟨h1, h2⟩ ↦ by
    obtain ⟨k, hk⟩ := hJne
    exact Finset.disjoint_left.mp hdisj (h1 hk) (h2 hk)
  refine ⟨⟨fun hJS ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.trans (hS_eq ▸ Finset.subset_union_left))
    (fun h2 ↦ h2.trans (hS_eq ▸ Finset.subset_union_right))⟩, hnotboth⟩
  have ha_mem : (⟨a, by omega⟩ : Fin (n + 1)) ∈ J := by
    rw [hJ]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩
  have hla : l ≤ a := hS_min _ (hJS ha_mem)
  by_cases har : a ≤ r
  · left
    intro k hk
    rw [hJ] at hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [hI]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
    by_contra hgt
    push Not at hgt
    have hr1_mem : (⟨r + 1, by omega⟩ : Fin (n + 1)) ∈ J := by
      rw [hJ]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hr1_S : (⟨r + 1, by omega⟩ : Fin (n + 1)) ∈ S := hJS hr1_mem
    rw [hS_eq, Finset.mem_union] at hr1_S
    rcases hr1_S with hr1_I | hr1_S'
    · rw [hI] at hr1_I; simp at hr1_I
    · have := hS'_gt _ hr1_S'; simp at this
  · right
    intro k hk
    have hkS : k ∈ S := hJS hk
    rw [hS_eq, Finset.mem_union] at hkS
    rcases hkS with hkI | hkS'
    · rw [hJ] at hk; rw [hI] at hkI
      have h1 := (Finset.mem_filter.mp hk).2
      have h2 := (Finset.mem_filter.mp hkI).2
      omega
    · exact hkS'

private lemma ite_add_ite_of_iff {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (v : ℝ)
    (hiff : P ↔ Q ∨ R) (hdisj : ¬ (Q ∧ R)) :
    (if P then v else 0) = (if Q then v else 0) + (if R then v else 0) := by
  by_cases hQ : Q <;> by_cases hR : R
  · exact absurd ⟨hQ, hR⟩ hdisj
  · have hP : P := hiff.mpr (Or.inl hQ); simp [hP, hQ, hR]
  · have hP : P := hiff.mpr (Or.inr hR); simp [hP, hQ, hR]
  · have hP : ¬ P := fun hp ↦ (hiff.mp hp).elim hQ hR; simp [hP, hQ, hR]

private lemma expSum_split_of_gap {P : Type*} [Fintype P]
    (a b : P → ℝ) (c : P → P → ℝ) (e : Fin (Fintype.card P) ≃ P)
    {l r : ℕ} {S I S' : Finset (Fin (Fintype.card P + 1))}
    (hI : I = Finset.univ.filter fun k : Fin (Fintype.card P + 1) ↦ l ≤ k.1 ∧ k.1 ≤ r)
    (hS_eq : S = I ∪ S') (hdisj : Disjoint I S')
    (hS_min : ∀ k ∈ S, l ≤ k.1)
    (hS'_gt : ∀ k ∈ S', r + 1 < k.1) :
    expSum a b c e S = expSum a b c e I + expSum a b c e S' := by
  unfold expSum
  have hcard : (S.card : ℝ) = (I.card : ℝ) + (S'.card : ℝ) := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have h1 : ∀ i : Fin (Fintype.card P),
      (if J_u i ⊆ S then a (e i) - 1 else 0) =
        (if J_u i ⊆ I then a (e i) - 1 else 0) + (if J_u i ⊆ S' then a (e i) - 1 else 0) := fun i ↦ by
    have hsp := interval_subset_split hI hS_eq hdisj hS_min hS'_gt (J_u i)
      (by ext k; simp [J_u]) (J_u_nonempty i) (Nat.zero_le _) (Nat.le_of_lt i.2)
    exact ite_add_ite_of_iff _ hsp.1 hsp.2
  have h2 : ∀ i : Fin (Fintype.card P),
      (if J_d i ⊆ S then b (e i) - 1 else 0) =
        (if J_d i ⊆ I then b (e i) - 1 else 0) + (if J_d i ⊆ S' then b (e i) - 1 else 0) := fun i ↦ by
    have hsp := interval_subset_split hI hS_eq hdisj hS_min hS'_gt (J_d i)
      (by ext k; simp only [J_d, Finset.mem_filter, Finset.mem_univ, true_and]; have := k.2; omega)
      (J_d_nonempty i) i.2 le_rfl
    exact ite_add_ite_of_iff _ hsp.1 hsp.2
  have h3 : ∀ pq ∈ (Finset.univ : Finset P).offDiag,
      (if J_e e pq ⊆ S then c pq.1 pq.2 else 0) =
        (if J_e e pq ⊆ I then c pq.1 pq.2 else 0) + (if J_e e pq ⊆ S' then c pq.1 pq.2 else 0) :=
    fun pq hpq ↦ by
      have hne := (Finset.mem_offDiag.mp hpq).2.2
      have hne' : (e.symm pq.1).1 ≠ (e.symm pq.2).1 := fun h ↦ hne (e.symm.injective (Fin.ext h))
      have hmin_lt : min (e.symm pq.1).1 (e.symm pq.2).1 < max (e.symm pq.1).1 (e.symm pq.2).1 := by omega
      have hmax_le : max (e.symm pq.1).1 (e.symm pq.2).1 ≤ Fintype.card P :=
        Nat.le_of_lt (max_lt (e.symm pq.1).2 (e.symm pq.2).2)
      have hsp := interval_subset_split hI hS_eq hdisj hS_min hS'_gt (J_e e pq)
        (by ext k; simp only [J_e, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (J_e_nonempty e hne) hmin_lt hmax_le
      exact ite_add_ite_of_iff _ hsp.1 hsp.2
  rw [hcard, Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_add_distrib,
    Finset.sum_congr rfl h3, Finset.sum_add_distrib]
  ring

private lemma card_filter_Icc_fin {m l r : ℕ} (hlr : l ≤ r) (hr : r < m) :
    (Finset.univ.filter fun k : Fin m ↦ l ≤ k.1 ∧ k.1 ≤ r).card = r - l + 1 := by
  have heq : (Finset.univ.filter fun k : Fin m ↦ l ≤ k.1 ∧ k.1 ≤ r).image Fin.val =
      Finset.Icc l r := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Icc]
  omega

private lemma expSum_block_upper {P : Type*} [Fintype P] [PartialOrder P]
    (a b : P → ℝ) (c : P → P → ℝ)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j)
    {r : ℕ} (hr : r < Fintype.card P) :
    let I : Finset (Fin (Fintype.card P + 1)) := Finset.univ.filter fun k ↦ k.1 ≤ r
    let U : Finset P := Finset.univ.filter fun x ↦ (e.symm x).1 ≤ r
    U.Nonempty ∧ IsUpperSet (U : Set P) ∧
      expSum a b c e I = (∑ u ∈ U, a u) + ∑ pq ∈ U.offDiag, c pq.1 pq.2 := by
  intro I U
  have hUne : U.Nonempty := ⟨e ⟨0, by omega⟩, by simp [U]⟩
  have hUup : IsUpperSet (U : Set P) := by
    intro x y hxy hx
    simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hx
    · have hlt' := he (e.symm y) (e.symm x) (by simpa using hlt)
      exact (Nat.le_of_lt hlt').trans hx
  refine ⟨hUne, hUup, ?_⟩
  unfold expSum
  have hIcard : I.card = r + 1 := by
    have hI' : I = Finset.univ.filter fun k : Fin (Fintype.card P + 1) ↦ 0 ≤ k.1 ∧ k.1 ≤ r := by
      ext k; simp [I]
    rw [hI', card_filter_Icc_fin (Nat.zero_le r) (by omega)]; omega
  have hUcard : U.card = r + 1 := by
    have hbij : U = (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ 0 ≤ i.1 ∧ i.1 ≤ r).map
        e.toEmbedding := by
      ext x; simp [U]
    rw [hbij, Finset.card_map, card_filter_Icc_fin (Nat.zero_le r) hr]; omega
  have h1 : (∑ i : Fin (Fintype.card P), if J_u i ⊆ I then a (e i) - 1 else 0) =
      (∑ u ∈ U, a u) - (U.card : ℝ) := by
    have hcond : ∀ i : Fin (Fintype.card P), J_u i ⊆ I ↔ i.1 ≤ r := fun i ↦ by
      constructor
      · intro h
        have hi : (⟨i.1, by omega⟩ : Fin (Fintype.card P + 1)) ∈ J_u i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        exact (Finset.mem_filter.mp (h hi)).2
      · intro hi k hk
        simp only [J_u, I, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        omega
    simp_rw [hcond, ← Finset.sum_filter]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsumU : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P) ↦ i.1 ≤ r), a (e i) =
        ∑ u ∈ U, a u := by
      refine Finset.sum_bij (fun i _ ↦ e i) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro i hi; simp [U] at hi ⊢; exact hi
      · intro _ _ _ _ h; exact e.injective h
      · intro u hu; simp [U] at hu; exact ⟨e.symm u, by simp [hu], by simp⟩
    have hcard' : (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ i.1 ≤ r).card = U.card := by
      have hI' : (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ i.1 ≤ r) =
          Finset.univ.filter fun i : Fin (Fintype.card P) ↦ 0 ≤ i.1 ∧ i.1 ≤ r := by ext i; simp
      rw [hI', card_filter_Icc_fin (Nat.zero_le r) hr, hUcard]; omega
    rw [hsumU, hcard']
  have h2 : (∑ i : Fin (Fintype.card P), if J_d i ⊆ I then b (e i) - 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ if_neg fun h ↦ ?_
    have hlast : Fin.last (Fintype.card P) ∈ J_d i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    have := (Finset.mem_filter.mp (h hlast)).2
    simp only [Fin.val_last] at this; omega
  have h3 : (∑ pq ∈ (Finset.univ : Finset P).offDiag, if J_e e pq ⊆ I then c pq.1 pq.2 else 0) =
      ∑ pq ∈ U.offDiag, c pq.1 pq.2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, U]
    constructor
    · rintro ⟨hpq, hsub⟩
      have hne' : (e.symm p).1 ≠ (e.symm q).1 := fun h ↦ hpq (e.symm.injective (Fin.ext h))
      have hmax_mem : (⟨max (e.symm p).1 (e.symm q).1,
          (max_lt (e.symm p).2 (e.symm q).2).trans (Nat.lt_succ_self _)⟩ :
          Fin (Fintype.card P + 1)) ∈ J_e e (p, q) := by
        simp only [J_e, Finset.mem_filter, Finset.mem_univ, true_and, le_rfl, and_true]; omega
      have hmax_le : max (e.symm p).1 (e.symm q).1 ≤ r := (Finset.mem_filter.mp (hsub hmax_mem)).2
      exact ⟨(le_max_left _ _).trans hmax_le, (le_max_right _ _).trans hmax_le, hpq⟩
    · rintro ⟨hp, hq, hpq⟩
      refine ⟨hpq, fun k hk ↦ ?_⟩
      simp only [J_e, I, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.2.trans (max_le hp hq)
  rw [h1, h2, h3, hIcard, hUcard]
  ring

private lemma expSum_block_lower {P : Type*} [Fintype P] [PartialOrder P]
    (a b : P → ℝ) (c : P → P → ℝ)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j)
    {l : ℕ} (hl0 : 0 < l) (hln : l ≤ Fintype.card P) :
    let I : Finset (Fin (Fintype.card P + 1)) := Finset.univ.filter fun k ↦ l ≤ k.1
    let D : Finset P := Finset.univ.filter fun x ↦ l - 1 ≤ (e.symm x).1
    D.Nonempty ∧ IsLowerSet (D : Set P) ∧
      expSum a b c e I = (∑ d ∈ D, b d) + ∑ pq ∈ D.offDiag, c pq.1 pq.2 := by
  intro I D
  have hDne : D.Nonempty := ⟨e ⟨l - 1, by omega⟩, by simp [D]; omega⟩
  have hDlo : IsLowerSet (D : Set P) := by
    intro x y hyx hx
    simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · exact hx
    · have hlt' := he (e.symm x) (e.symm y) (by simpa using hlt)
      exact hx.trans (Nat.le_of_lt hlt')
  refine ⟨hDne, hDlo, ?_⟩
  unfold expSum
  have hIcard : I.card = Fintype.card P - l + 1 := by
    have hI' : I = Finset.univ.filter fun k : Fin (Fintype.card P + 1) ↦
        l ≤ k.1 ∧ k.1 ≤ Fintype.card P := by
      ext k; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; have := k.2; omega
    rw [hI', card_filter_Icc_fin hln (Nat.lt_succ_self _)]
  have hDcard : D.card = Fintype.card P - l + 1 := by
    have hbij : D = (Finset.univ.filter fun i : Fin (Fintype.card P) ↦
        l - 1 ≤ i.1 ∧ i.1 ≤ Fintype.card P - 1).map e.toEmbedding := by
      ext x; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro h; exact ⟨e.symm x, ⟨h, by have := (e.symm x).2; omega⟩, by simp⟩
      · rintro ⟨i, hi, rfl⟩; simpa using hi.1
    rw [hbij, Finset.card_map, card_filter_Icc_fin (by omega) (by omega)]; omega
  have h1 : (∑ i : Fin (Fintype.card P), if J_u i ⊆ I then a (e i) - 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ if_neg fun h ↦ ?_
    have h0 : (⟨0, Nat.succ_pos _⟩ : Fin (Fintype.card P + 1)) ∈ J_u i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
    have := (Finset.mem_filter.mp (h h0)).2
    simp at this; omega
  have h2 : (∑ i : Fin (Fintype.card P), if J_d i ⊆ I then b (e i) - 1 else 0) =
      (∑ d ∈ D, b d) - (D.card : ℝ) := by
    have hcond : ∀ i : Fin (Fintype.card P), J_d i ⊆ I ↔ l - 1 ≤ i.1 := fun i ↦ by
      constructor
      · intro h
        have hi : (⟨i.1 + 1, by omega⟩ : Fin (Fintype.card P + 1)) ∈ J_d i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
        have := (Finset.mem_filter.mp (h hi)).2
        simp at this; omega
      · intro hi k hk
        simp only [J_d, I, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        omega
    simp_rw [hcond, ← Finset.sum_filter]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsumD : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card P) ↦ l - 1 ≤ i.1), b (e i) =
        ∑ d ∈ D, b d := by
      refine Finset.sum_bij (fun i _ ↦ e i) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro i hi; simp [D] at hi ⊢; exact hi
      · intro _ _ _ _ h; exact e.injective h
      · intro d hd; simp [D] at hd; exact ⟨e.symm d, by simp [hd], by simp⟩
    have hcard' : (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ l - 1 ≤ i.1).card = D.card := by
      have hI' : (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ l - 1 ≤ i.1) =
          Finset.univ.filter fun i : Fin (Fintype.card P) ↦
            l - 1 ≤ i.1 ∧ i.1 ≤ Fintype.card P - 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega
      rw [hI', card_filter_Icc_fin (by omega) (by omega), hDcard]; omega
    rw [hsumD, hcard']
  have h3 : (∑ pq ∈ (Finset.univ : Finset P).offDiag, if J_e e pq ⊆ I then c pq.1 pq.2 else 0) =
      ∑ pq ∈ D.offDiag, c pq.1 pq.2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, D]
    constructor
    · rintro ⟨hpq, hsub⟩
      have hne' : (e.symm p).1 ≠ (e.symm q).1 := fun h ↦ hpq (e.symm.injective (Fin.ext h))
      have hmin_lt : min (e.symm p).1 (e.symm q).1 < max (e.symm p).1 (e.symm q).1 := by omega
      have hmin1_mem : (⟨min (e.symm p).1 (e.symm q).1 + 1, by
          have := (e.symm p).2; have := (e.symm q).2; omega⟩ :
          Fin (Fintype.card P + 1)) ∈ J_e e (p, q) := by
        simp only [J_e, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hmin_ge : l ≤ min (e.symm p).1 (e.symm q).1 + 1 :=
        (Finset.mem_filter.mp (hsub hmin1_mem)).2
      exact ⟨by omega, by omega, hpq⟩
    · rintro ⟨hp, hq, hpq⟩
      refine ⟨hpq, fun k hk ↦ ?_⟩
      simp only [J_e, I, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
  rw [h1, h2, h3, hIcard, hDcard]
  ring

private lemma expSum_block_ordConnected {P : Type*} [Fintype P] [PartialOrder P]
    (a b : P → ℝ) (c : P → P → ℝ)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j)
    {l r : ℕ} (hl0 : 0 < l) (hlr : l ≤ r) (hrn : r < Fintype.card P) :
    let I : Finset (Fin (Fintype.card P + 1)) := Finset.univ.filter fun k ↦ l ≤ k.1 ∧ k.1 ≤ r
    let K : Finset P := Finset.univ.filter fun x ↦ l - 1 ≤ (e.symm x).1 ∧ (e.symm x).1 ≤ r
    2 ≤ K.card ∧ Set.OrdConnected (K : Set P) ∧
      expSum a b c e I = ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, c pq.1 pq.2 := by
  intro I K
  have hIcard : I.card = r - l + 1 := card_filter_Icc_fin hlr (by omega)
  have hKcard : K.card = r - l + 2 := by
    have hbij : K = (Finset.univ.filter fun i : Fin (Fintype.card P) ↦
        l - 1 ≤ i.1 ∧ i.1 ≤ r).map e.toEmbedding := by
      ext x; simp [K]
    rw [hbij, Finset.card_map, card_filter_Icc_fin (by omega) hrn]; omega
  have hKord : Set.OrdConnected (K : Set P) := by
    rw [Set.ordConnected_iff]
    intro x hx y hy hxy z hz
    simp only [Finset.mem_coe, K, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    have hzx : (e.symm z).1 ≤ (e.symm x).1 := by
      rcases eq_or_lt_of_le hz.1 with rfl | hlt
      · exact le_rfl
      · exact Nat.le_of_lt (he (e.symm z) (e.symm x) (by simpa using hlt))
    have hyz : (e.symm y).1 ≤ (e.symm z).1 := by
      rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · exact le_rfl
      · exact Nat.le_of_lt (he (e.symm y) (e.symm z) (by simpa using hlt))
    exact ⟨hy.1.trans hyz, hzx.trans hx.2⟩
  refine ⟨by omega, hKord, ?_⟩
  unfold expSum
  have h1 : (∑ i : Fin (Fintype.card P), if J_u i ⊆ I then a (e i) - 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ if_neg fun h ↦ ?_
    have h0 : (⟨0, Nat.succ_pos _⟩ : Fin (Fintype.card P + 1)) ∈ J_u i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
    have := (Finset.mem_filter.mp (h h0)).2
    simp at this; omega
  have h2 : (∑ i : Fin (Fintype.card P), if J_d i ⊆ I then b (e i) - 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ if_neg fun h ↦ ?_
    have hlast : Fin.last (Fintype.card P) ∈ J_d i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    have := (Finset.mem_filter.mp (h hlast)).2
    simp only [Fin.val_last] at this; omega
  have h3 : (∑ pq ∈ (Finset.univ : Finset P).offDiag, if J_e e pq ⊆ I then c pq.1 pq.2 else 0) =
      ∑ pq ∈ K.offDiag, c pq.1 pq.2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, K]
    constructor
    · rintro ⟨hpq, hsub⟩
      have hne' : (e.symm p).1 ≠ (e.symm q).1 := fun h ↦ hpq (e.symm.injective (Fin.ext h))
      have hmin_lt : min (e.symm p).1 (e.symm q).1 < max (e.symm p).1 (e.symm q).1 := by omega
      have hmin1_mem : (⟨min (e.symm p).1 (e.symm q).1 + 1, by
          have := (e.symm p).2; have := (e.symm q).2; omega⟩ :
          Fin (Fintype.card P + 1)) ∈ J_e e (p, q) := by
        simp only [J_e, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hmax_mem : (⟨max (e.symm p).1 (e.symm q).1,
          (max_lt (e.symm p).2 (e.symm q).2).trans (Nat.lt_succ_self _)⟩ :
          Fin (Fintype.card P + 1)) ∈ J_e e (p, q) := by
        simp only [J_e, Finset.mem_filter, Finset.mem_univ, true_and, le_rfl, and_true]; omega
      have hmin_ge := (Finset.mem_filter.mp (hsub hmin1_mem)).2.1
      have hmax_le := (Finset.mem_filter.mp (hsub hmax_mem)).2.2
      dsimp only at hmin_ge hmax_le
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hpq⟩
    · rintro ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hpq⟩
      refine ⟨hpq, fun k hk ↦ ?_⟩
      simp only [J_e, I, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
  rw [h1, h2, h3, hIcard, hKcard]
  have hcast : ((r - l + 2 : ℕ) : ℝ) - 1 = ((r - l + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]; ring

private lemma expSum_pos_of_ssubset {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ} {c : P → P → ℝ}
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
      0 < (∑ u ∈ U, a u) + ∑ pq ∈ U.offDiag, c pq.1 pq.2)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
      0 < (∑ d ∈ D, b d) + ∑ pq ∈ D.offDiag, c pq.1 pq.2)
    (hc : ∀ K : Finset P, 2 ≤ K.card → Set.OrdConnected (K : Set P) →
      0 < ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, c pq.1 pq.2)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j)
    (S : Finset (Fin (Fintype.card P + 1))) (hSne : S.Nonempty) (hSss : S ≠ Finset.univ) :
    0 < expSum a b c e S := by
  let n := Fintype.card P
  suffices h : ∀ m : ℕ, ∀ S : Finset (Fin (n + 1)),
      S.card = m → S.Nonempty → S ≠ Finset.univ → 0 < expSum a b c e S from
    h S.card S rfl hSne hSss
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hcard hSne hSss
    let l : ℕ := (S.min' hSne).1
    have hl_le : l ≤ n := Nat.le_of_lt_succ (S.min' hSne).2
    have hS_min : ∀ k ∈ S, l ≤ k.1 := fun k hk ↦ Finset.min'_le S k hk
    let R : Finset ℕ := (Finset.Icc l n).filter fun t ↦
      ∀ k : Fin (n + 1), l ≤ k.1 → k.1 ≤ t → k ∈ S
    have hRne : R.Nonempty := by
      refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hl_le⟩, fun k h1 h2 ↦ ?_⟩⟩
      have heq : k = S.min' hSne := Fin.ext (by omega)
      rw [heq]; exact Finset.min'_mem S hSne
    let r : ℕ := R.max' hRne
    have hr_mem : r ∈ R := Finset.max'_mem R hRne
    have hlr : l ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1).1
    have hrn : r ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1).2
    have hrun : ∀ k : Fin (n + 1), l ≤ k.1 → k.1 ≤ r → k ∈ S :=
      (Finset.mem_filter.mp hr_mem).2
    let I : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ l ≤ k.1 ∧ k.1 ≤ r
    have hIS : I ⊆ S := fun k hk ↦ by
      have := (Finset.mem_filter.mp hk).2; exact hrun k this.1 this.2
    have hIne : I.Nonempty := ⟨S.min' hSne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlr⟩⟩
    let S' : Finset (Fin (n + 1)) := S \ I
    have hS_eq : S = I ∪ S' := (Finset.union_sdiff_of_subset hIS).symm
    have hdisj : Disjoint I S' := Finset.disjoint_sdiff
    have hr1_not_S : ∀ hlt : r < n, (⟨r + 1, by omega⟩ : Fin (n + 1)) ∉ S := by
      intro hlt hr1
      have hmemR : r + 1 ∈ R := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun k h1 h2 ↦ ?_⟩
        by_cases hk : k.1 ≤ r
        · exact hrun k h1 hk
        · have heq : k = ⟨r + 1, by omega⟩ := Fin.ext (show k.1 = r + 1 by omega)
          rwa [heq]
      have := Finset.le_max' R (r + 1) hmemR
      omega
    have hS'_gt : ∀ k ∈ S', r + 1 < k.1 := fun k hk ↦ by
      rw [Finset.mem_sdiff] at hk
      have hk_ge : l ≤ k.1 := hS_min k hk.1
      have hk_gt : r < k.1 := by
        by_contra hle; push Not at hle
        exact hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_ge, hle⟩)
      have hr_lt_n : r < n := by have := k.2; omega
      by_contra hle; push Not at hle
      have heq : k = ⟨r + 1, by omega⟩ := Fin.ext (show k.1 = r + 1 by omega)
      exact hr1_not_S hr_lt_n (heq ▸ hk.1)
    have hsplit : expSum a b c e S = expSum a b c e I + expSum a b c e S' :=
      expSum_split_of_gap a b c e rfl hS_eq hdisj hS_min hS'_gt
    have hI_pos : 0 < expSum a b c e I := by
      have hnotfull : ¬ (l = 0 ∧ r = n) := by
        rintro ⟨hl0, hrn'⟩
        apply hSss
        rw [Finset.eq_univ_iff_forall]
        intro k
        exact hIS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by have := k.2; omega⟩)
      by_cases hl0 : l = 0
      · have hr_lt : r < n := by omega
        have hIeq : I = Finset.univ.filter fun k : Fin (n + 1) ↦ k.1 ≤ r := by
          ext k; simp [I, hl0]
        rw [hIeq]
        obtain ⟨hUne, hUup, hE⟩ := expSum_block_upper a b c e he hr_lt
        rw [hE]; exact ha _ hUne hUup
      · have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
        by_cases hr_eq : r = n
        · have hIeq : I = Finset.univ.filter fun k : Fin (n + 1) ↦ l ≤ k.1 := by
            ext k; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; have := k.2; omega
          rw [hIeq]
          obtain ⟨hDne, hDlo, hE⟩ := expSum_block_lower a b c e he hl_pos hl_le
          rw [hE]; exact hb _ hDne hDlo
        · have hr_lt : r < n := by omega
          obtain ⟨hKcard, hKord, hE⟩ := expSum_block_ordConnected a b c e he hl_pos hlr hr_lt
          rw [hE]; exact hc _ hKcard hKord
    rw [hsplit]
    by_cases hS'ne : S'.Nonempty
    · have hS'_lt : S'.card < m := by
        rw [← hcard, hS_eq, Finset.card_union_of_disjoint hdisj]
        have := hIne.card_pos; omega
      have hS'_ss : S' ≠ Finset.univ := fun h ↦ by
        apply hSss; rw [hS_eq, h]; simp
      have hS'_pos : 0 < expSum a b c e S' := ih S'.card hS'_lt S' rfl hS'ne hS'_ss
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS'ne, expSum_empty, add_zero]
      exact hI_pos

end ExponentFunctional

section Sufficiency

private lemma toU_abs_sub_eq_sum_Δ_full {P : Type*} [Fintype P]
    (e : Fin (Fintype.card P) ≃ P) {Δ : Fin (Fintype.card P) → ℝ}
    (hΔ : Δ ∈ gapSimplex (Fintype.card P)) {pq : P × P} (hne : pq.1 ≠ pq.2) :
    |toU (Fintype.card P) Δ (e.symm pq.1) - toU (Fintype.card P) Δ (e.symm pq.2)| =
      ∑ k ∈ J_e e pq, Δ_full Δ k := by
  have hmono : StrictMono (toU (Fintype.card P) Δ) := (toU_mem_simplex_iff.mpr hΔ).2
  have hne' : e.symm pq.1 ≠ e.symm pq.2 := fun h ↦ hne (e.symm.injective h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr (hmono hlt)), neg_sub, toU_sub_toU_eq_sum_Δ_full Δ hlt]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [J_e, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (e.symm pq.1).1 < (e.symm pq.2).1 := hlt
    rw [min_eq_left this.le, max_eq_right this.le]
  · rw [abs_of_pos (sub_pos.mpr (hmono hgt)), toU_sub_toU_eq_sum_Δ_full Δ hgt]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [J_e, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (e.symm pq.2).1 < (e.symm pq.1).1 := hgt
    rw [min_eq_right this.le, max_eq_left this.le]

private lemma chamber_integrable {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ} {c : P → P → ℝ}
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
      0 < (∑ u ∈ U, a u) + ∑ pq ∈ U.offDiag, c pq.1 pq.2)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
      0 < (∑ d ∈ D, b d) + ∑ pq ∈ D.offDiag, c pq.1 pq.2)
    (hc : ∀ K : Finset P, 2 ≤ K.card → Set.OrdConnected (K : Set P) →
      0 < ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, c pq.1 pq.2)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j)
    (π : Equiv.Perm (Fin (Fintype.card P + 1))) :
    IntegrableOn
      (fun Δ : Fin (Fintype.card P) → ℝ ↦
        (∏ i : Fin (Fintype.card P),
          (toU (Fintype.card P) Δ i) ^ (a (e i) - 1) *
          (1 - toU (Fintype.card P) Δ i) ^ (b (e i) - 1)) *
        ∏ pq ∈ (Finset.univ : Finset P).offDiag,
          |toU (Fintype.card P) Δ (e.symm pq.1) - toU (Fintype.card P) Δ (e.symm pq.2)| ^ (c pq.1 pq.2))
      (chamber (Fintype.card P) π) := by
  classical
  let n := Fintype.card P
  let m := π ⟨n, Nat.lt_succ_self n⟩
  let w : Fin n → ℝ := fun k ↦
    (∑ i : Fin n, if h : m ∉ J_u i then
      if maxIdx π (J_u i) (J_u_nonempty i) h = k then a (e i) - 1 else 0 else 0) +
    (∑ i : Fin n, if h : m ∉ J_d i then
      if maxIdx π (J_d i) (J_d_nonempty i) h = k then b (e i) - 1 else 0 else 0) +
    (∑ pq ∈ (Finset.univ : Finset P).offDiag,
      if hne : pq.1 ≠ pq.2 then
        if h : m ∉ J_e e pq then
          if maxIdx π (J_e e pq) (J_e_nonempty e hne) h = k then c pq.1 pq.2 else 0
        else 0
      else 0)
  have hw_pos : ∀ k₀ : Fin n, 0 < ∑ k ∈ Finset.univ.filter (· ≤ k₀), (w k + 1) := fun k₀ ↦ by
    let S : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun j : Fin (n + 1) ↦ (π.symm j).1 ≤ k₀.1
    have hSne : S.Nonempty := ⟨π ⟨0, Nat.succ_pos n⟩, by simp [S]⟩
    have hSss : S ≠ Finset.univ := fun h ↦ by
      have hm_in : m ∈ S := h ▸ Finset.mem_univ m
      simp only [S, m, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hm_in
      have := k₀.2; omega
    have hScard : (Finset.univ.filter (· ≤ k₀)).card = S.card := by
      refine Finset.card_bij (fun (k : Fin n) _ ↦ π ⟨k.1, by omega⟩) ?_ ?_ ?_
      · intro k hk; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, Fin.le_def] at hk ⊢; exact hk
      · intro k₁ _ k₂ _ h; exact Fin.ext (by have := congrArg Fin.val (π.injective h); simpa using this)
      · intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : (π.symm j).1 < n := lt_of_le_of_lt hj k₀.2
        refine ⟨⟨(π.symm j).1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
        have heq : (⟨(π.symm j).1, by omega⟩ : Fin (n + 1)) = π.symm j := Fin.ext rfl
        rw [heq, Equiv.apply_symm_apply]
    have hsum_eq : ∑ k ∈ Finset.univ.filter (· ≤ k₀), (w k + 1) = expSum a b c e S := by
      simp_rw [w, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hScard]
      rw [Finset.sum_comm (s := Finset.univ.filter (· ≤ k₀)) (t := Finset.univ),
        Finset.sum_comm (s := Finset.univ.filter (· ≤ k₀)) (t := Finset.univ),
        Finset.sum_comm (s := Finset.univ.filter (· ≤ k₀)) (t := (Finset.univ : Finset P).offDiag)]
      have h1 : ∀ i : Fin n,
          (∑ k ∈ Finset.univ.filter (· ≤ k₀),
            if h : m ∉ J_u i then if maxIdx π (J_u i) (J_u_nonempty i) h = k then a (e i) - 1 else 0 else 0) =
          if J_u i ⊆ S then a (e i) - 1 else 0 := fun i ↦
        sum_maxIdx_ite π (J_u i) (J_u_nonempty i) k₀ (a (e i) - 1)
      have h2 : ∀ i : Fin n,
          (∑ k ∈ Finset.univ.filter (· ≤ k₀),
            if h : m ∉ J_d i then if maxIdx π (J_d i) (J_d_nonempty i) h = k then b (e i) - 1 else 0 else 0) =
          if J_d i ⊆ S then b (e i) - 1 else 0 := fun i ↦
        sum_maxIdx_ite π (J_d i) (J_d_nonempty i) k₀ (b (e i) - 1)
      have h3 : ∀ pq ∈ (Finset.univ : Finset P).offDiag,
          (∑ k ∈ Finset.univ.filter (· ≤ k₀),
            if hne : pq.1 ≠ pq.2 then
              if h : m ∉ J_e e pq then
                if maxIdx π (J_e e pq) (J_e_nonempty e hne) h = k then c pq.1 pq.2 else 0
              else 0
            else 0) =
          if J_e e pq ⊆ S then c pq.1 pq.2 else 0 := fun pq hpq ↦ by
        have hne := (Finset.mem_offDiag.mp hpq).2.2
        simp_rw [dif_pos hne]
        exact sum_maxIdx_ite π (J_e e pq) (J_e_nonempty e hne) k₀ (c pq.1 pq.2)
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_congr rfl fun i _ ↦ h2 i,
        Finset.sum_congr rfl h3]
      unfold expSum; ring
    rw [hsum_eq]
    exact expSum_pos_of_ssubset ha hb hc e he S hSne hSss
  have hdom_simp : IntegrableOn (fun u : Fin n → ℝ ↦ ∏ k : Fin n, (u k) ^ (w k)) (simplex n) := by
    have h := integrableOn_simplex (c := fun k ↦ w k + 1) hw_pos
    simpa only [add_sub_cancel_right] using h
  have hdom_pre : IntegrableOn (fun Δ : Fin n → ℝ ↦ ∏ k : Fin n, (Φ_π n π Δ k) ^ (w k))
      ((Φ_π n π) ⁻¹' simplex n) :=
    ((Φ_π_measurePreserving n π).integrableOn_comp_preimage (Φ_π n π).measurableEmbedding).mpr hdom_simp
  have hdom_ch : IntegrableOn (fun Δ : Fin n → ℝ ↦ ∏ k : Fin n, (Φ_π n π Δ k) ^ (w k))
      (chamber n π) :=
    hdom_pre.mono_set fun Δ hΔ ↦ Φ_π_mem_simplex π hΔ
  let C_u : Fin n → ℝ := fun i ↦
    if m ∉ J_u i then max 1 ((n + 1 : ℝ) ^ (a (e i) - 1))
    else max ((1 / (n + 1 : ℝ)) ^ (a (e i) - 1)) (1 : ℝ)
  let C_d : Fin n → ℝ := fun i ↦
    if m ∉ J_d i then max 1 ((n + 1 : ℝ) ^ (b (e i) - 1))
    else max ((1 / (n + 1 : ℝ)) ^ (b (e i) - 1)) (1 : ℝ)
  let C_e : P × P → ℝ := fun pq ↦
    if m ∉ J_e e pq then max 1 ((n + 1 : ℝ) ^ (c pq.1 pq.2))
    else max ((1 / (n + 1 : ℝ)) ^ (c pq.1 pq.2)) (1 : ℝ)
  let C : ℝ := (∏ i : Fin n, C_u i * C_d i) * ∏ pq ∈ (Finset.univ : Finset P).offDiag, C_e pq
  have hdom : IntegrableOn (fun Δ : Fin n → ℝ ↦ C * ∏ k : Fin n, (Φ_π n π Δ k) ^ (w k))
      (chamber n π) := hdom_ch.const_mul C
  have hmeas : AEStronglyMeasurable
      (fun Δ : Fin n → ℝ ↦
        (∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1)) *
        ∏ pq ∈ (Finset.univ : Finset P).offDiag,
          |toU n Δ (e.symm pq.1) - toU n Δ (e.symm pq.2)| ^ (c pq.1 pq.2))
      (volume.restrict (chamber n π)) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_).mul
      (Finset.measurable_prod _ fun pq _ ↦ ?_)
    · exact (((measurable_pi_apply i).comp (toU n).measurable).pow_const _).mul
        ((measurable_const.sub ((measurable_pi_apply i).comp (toU n).measurable)).pow_const _)
    · exact (continuous_abs.measurable.comp
        (((measurable_pi_apply (e.symm pq.1)).comp (toU n).measurable).sub
          ((measurable_pi_apply (e.symm pq.2)).comp (toU n).measurable))).pow_const _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_chamber n π)] with Δ hΔ
  have hΦ_pos : ∀ k : Fin n, 0 < Φ_π n π Δ k := fun k ↦ (Φ_π_mem_simplex π hΔ).1 k |>.1
  have hfactor : ∀ (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) (α : ℝ),
      (∑ k ∈ J, Δ_full Δ k) ^ α ≤
        (if m ∉ J then max 1 ((n + 1 : ℝ) ^ α) else max ((1 / (n + 1 : ℝ)) ^ α) (1 : ℝ)) *
        (if h : m ∉ J then (Φ_π n π Δ (maxIdx π J hJ h)) ^ α else 1) := by
    intro J hJ α
    have hsum_pos : 0 < ∑ k ∈ J, Δ_full Δ k :=
      Finset.sum_pos (fun k _ ↦ Δ_full_pos hΔ.1 k) hJ
    by_cases hmJ : m ∉ J
    · simp only [hmJ, ↓reduceIte, ↓reduceDIte]
      have hbnd := sum_Δ_full_bounds π hΔ J hJ hmJ
      exact rpow_le_const_mul_base hsum_pos (hΦ_pos _) hbnd.1 hbnd.2
    · simp only [hmJ, ↓reduceIte, ↓reduceDIte, mul_one]
      have hm_in : m ∈ J := not_not.mp hmJ
      have hlow : 1 / (n + 1 : ℝ) ≤ ∑ k ∈ J, Δ_full Δ k :=
        (chamber_largest_ge π hΔ).1.trans
          (Finset.single_le_sum (fun k _ ↦ (Δ_full_pos hΔ.1 k).le) hm_in)
      have hhigh : ∑ k ∈ J, Δ_full Δ k ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ (Δ_full_pos hΔ.1 k).le).trans
          (Δ_full_sum Δ).le
      by_cases hα : 0 ≤ α
      · exact (Real.rpow_le_one hsum_pos.le hhigh hα).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (le_of_not_ge hα)).trans
          (le_max_left _ _)
  have hnonneg : 0 ≤ (∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1)) *
      ∏ pq ∈ (Finset.univ : Finset P).offDiag,
        |toU n Δ (e.symm pq.1) - toU n Δ (e.symm pq.2)| ^ (c pq.1 pq.2) := by
    refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Finset.prod_nonneg fun pq _ ↦ ?_)
    · have hmem := (toU_mem_simplex_iff.mpr hΔ.1).1 i
      exact mul_nonneg (Real.rpow_nonneg hmem.1.le _) (Real.rpow_nonneg (sub_pos.mpr hmem.2).le _)
    · exact Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.norm_of_nonneg hnonneg]
  have hprod1 : ∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1) ≤
      (∏ i : Fin n, C_u i * C_d i) *
      (∏ i : Fin n, if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (J_u_nonempty i) h)) ^ (a (e i) - 1) else 1) *
      (∏ i : Fin n, if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (J_d_nonempty i) h)) ^ (b (e i) - 1) else 1) := by
    have h1 : ∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1) ≤
        ∏ i : Fin n,
          (C_u i * (if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (J_u_nonempty i) h)) ^ (a (e i) - 1) else 1)) *
          (C_d i * (if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (J_d_nonempty i) h)) ^ (b (e i) - 1) else 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      · have hmem := (toU_mem_simplex_iff.mpr hΔ.1).1 i
        exact mul_nonneg (Real.rpow_nonneg hmem.1.le _) (Real.rpow_nonneg (sub_pos.mpr hmem.2).le _)
      · rw [one_sub_toU_eq_sum_Δ_full, toU_eq_sum_Δ_full]
        have hu := hfactor (J_u i) (J_u_nonempty i) (a (e i) - 1)
        have hd := hfactor (J_d i) (J_d_nonempty i) (b (e i) - 1)
        exact mul_le_mul hu hd
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ (Δ_full_pos hΔ.1 _).le) _)
          (mul_nonneg (by dsimp [C_u]; split_ifs <;> positivity)
            (by split_ifs <;> [exact zero_le_one; exact Real.rpow_nonneg (hΦ_pos _).le _]))
    refine h1.trans_eq ?_
    simp_rw [Finset.prod_mul_distrib]
    ring
  have hprod2 : ∏ pq ∈ (Finset.univ : Finset P).offDiag,
        |toU n Δ (e.symm pq.1) - toU n Δ (e.symm pq.2)| ^ (c pq.1 pq.2) ≤
      (∏ pq ∈ (Finset.univ : Finset P).offDiag, C_e pq) *
      ∏ pq ∈ (Finset.univ : Finset P).offDiag,
        if hne : pq.1 ≠ pq.2 then
          if h : m ∉ J_e e pq then (Φ_π n π Δ (maxIdx π (J_e e pq) (J_e_nonempty e hne) h)) ^ (c pq.1 pq.2) else 1
        else 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun pq hpq ↦ ?_)
    have hne := (Finset.mem_offDiag.mp hpq).2.2
    rw [dif_pos hne, toU_abs_sub_eq_sum_Δ_full e hΔ.1 hne]
    exact hfactor (J_e e pq) (J_e_nonempty e hne) (c pq.1 pq.2)
  have hcomb :
      (∏ i : Fin n, if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (J_u_nonempty i) h)) ^ (a (e i) - 1) else 1) *
      (∏ i : Fin n, if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (J_d_nonempty i) h)) ^ (b (e i) - 1) else 1) *
      (∏ pq ∈ (Finset.univ : Finset P).offDiag,
        if hne : pq.1 ≠ pq.2 then
          if h : m ∉ J_e e pq then (Φ_π n π Δ (maxIdx π (J_e e pq) (J_e_nonempty e hne) h)) ^ (c pq.1 pq.2) else 1
        else 1) =
      ∏ k : Fin n, (Φ_π n π Δ k) ^ (w k) := by
    have hcollapse_fin : ∀ (s : Finset (Fin n)) (idx : Fin n → Option (Fin n)) (val : Fin n → ℝ),
        (∏ x ∈ s, (idx x).elim (1 : ℝ) (fun k ↦ (Φ_π n π Δ k) ^ (val x))) =
        ∏ k : Fin n, (Φ_π n π Δ k) ^ (∑ x ∈ s, (idx x).elim (0 : ℝ) (fun k' ↦ if k' = k then val x else 0)) := by
      intro s idx val
      have hrpow : ∀ k : Fin n,
          (Φ_π n π Δ k) ^ (∑ x ∈ s, (idx x).elim (0 : ℝ) (fun k' ↦ if k' = k then val x else 0)) =
          ∏ x ∈ s, (Φ_π n π Δ k) ^ ((idx x).elim (0 : ℝ) (fun k' ↦ if k' = k then val x else 0)) :=
        fun k ↦ Real.rpow_sum_of_pos (hΦ_pos k) _ _
      simp_rw [hrpow]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      cases h : idx x with
      | none => simp
      | some k' =>
        simp only [Option.elim_some]
        have : ∀ k : Fin n, (Φ_π n π Δ k) ^ (if k' = k then val x else 0) =
            if k = k' then (Φ_π n π Δ k') ^ (val x) else 1 := fun k ↦ by
          by_cases hk : k = k'
          · subst hk; simp
          · simp [hk, Ne.symm hk]
        simp only [this, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcollapse_prod : ∀ (s : Finset (P × P)) (idx : P × P → Option (Fin n)) (val : P × P → ℝ),
        (∏ x ∈ s, (idx x).elim (1 : ℝ) (fun k ↦ (Φ_π n π Δ k) ^ (val x))) =
        ∏ k : Fin n, (Φ_π n π Δ k) ^ (∑ x ∈ s, (idx x).elim (0 : ℝ) (fun k' ↦ if k' = k then val x else 0)) := by
      intro s idx val
      have hrpow : ∀ k : Fin n,
          (Φ_π n π Δ k) ^ (∑ x ∈ s, (idx x).elim (0 : ℝ) (fun k' ↦ if k' = k then val x else 0)) =
          ∏ x ∈ s, (Φ_π n π Δ k) ^ ((idx x).elim (0 : ℝ) (fun k' ↦ if k' = k then val x else 0)) :=
        fun k ↦ Real.rpow_sum_of_pos (hΦ_pos k) _ _
      simp_rw [hrpow]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      cases h : idx x with
      | none => simp
      | some k' =>
        simp only [Option.elim_some]
        have : ∀ k : Fin n, (Φ_π n π Δ k) ^ (if k' = k then val x else 0) =
            if k = k' then (Φ_π n π Δ k') ^ (val x) else 1 := fun k ↦ by
          by_cases hk : k = k'
          · subst hk; simp
          · simp [hk, Ne.symm hk]
        simp only [this, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hu_eq := hcollapse_fin Finset.univ
      (fun i ↦ if h : m ∉ J_u i then some (maxIdx π (J_u i) (J_u_nonempty i) h) else none)
      (fun i ↦ a (e i) - 1)
    have hd_eq := hcollapse_fin Finset.univ
      (fun i ↦ if h : m ∉ J_d i then some (maxIdx π (J_d i) (J_d_nonempty i) h) else none)
      (fun i ↦ b (e i) - 1)
    have he_eq := hcollapse_prod ((Finset.univ : Finset P).offDiag)
      (fun pq ↦ if hne : pq.1 ≠ pq.2 then
        if h : m ∉ J_e e pq then some (maxIdx π (J_e e pq) (J_e_nonempty e hne) h) else none else none)
      (fun pq ↦ c pq.1 pq.2)
    have hu_l : (∏ i : Fin n, if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (J_u_nonempty i) h)) ^ (a (e i) - 1) else 1) =
        ∏ i : Fin n, (if h : m ∉ J_u i then some (maxIdx π (J_u i) (J_u_nonempty i) h) else none).elim (1 : ℝ)
          (fun k ↦ (Φ_π n π Δ k) ^ (a (e i) - 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by by_cases h : m ∉ J_u i <;> simp [h]
    have hd_l : (∏ i : Fin n, if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (J_d_nonempty i) h)) ^ (b (e i) - 1) else 1) =
        ∏ i : Fin n, (if h : m ∉ J_d i then some (maxIdx π (J_d i) (J_d_nonempty i) h) else none).elim (1 : ℝ)
          (fun k ↦ (Φ_π n π Δ k) ^ (b (e i) - 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by by_cases h : m ∉ J_d i <;> simp [h]
    have he_l : (∏ pq ∈ (Finset.univ : Finset P).offDiag,
        if hne : pq.1 ≠ pq.2 then
          if h : m ∉ J_e e pq then (Φ_π n π Δ (maxIdx π (J_e e pq) (J_e_nonempty e hne) h)) ^ (c pq.1 pq.2) else 1
        else 1) =
        ∏ pq ∈ (Finset.univ : Finset P).offDiag,
          (if hne : pq.1 ≠ pq.2 then
            if h : m ∉ J_e e pq then some (maxIdx π (J_e e pq) (J_e_nonempty e hne) h) else none else none).elim (1 : ℝ)
            (fun k ↦ (Φ_π n π Δ k) ^ (c pq.1 pq.2)) :=
      Finset.prod_congr rfl fun pq _ ↦ by
        by_cases hne : pq.1 ≠ pq.2
        · by_cases h : m ∉ J_e e pq <;> simp [hne, h]
        · simp [hne]
    rw [hu_l.trans hu_eq, hd_l.trans hd_eq, he_l.trans he_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_add (hΦ_pos k), ← Real.rpow_add (hΦ_pos k)]
    congr 1
    dsimp [w]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by by_cases h : m ∉ J_u i <;> simp [h]
      · refine Finset.sum_congr rfl fun i _ ↦ by by_cases h : m ∉ J_d i <;> simp [h]
    · refine Finset.sum_congr rfl fun pq _ ↦ by
        by_cases hne : pq.1 ≠ pq.2
        · by_cases h : m ∉ J_e e pq <;> simp [hne, h]
        · simp [hne]
  have hC1 : 0 ≤ (∏ i : Fin n, C_u i * C_d i) *
      (∏ i : Fin n, if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (J_u_nonempty i) h)) ^ (a (e i) - 1) else 1) *
      (∏ i : Fin n, if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (J_d_nonempty i) h)) ^ (b (e i) - 1) else 1) := by
    refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg (by dsimp [C_u]; split_ifs <;> positivity)
      (by dsimp [C_d]; split_ifs <;> positivity))
      (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> [exact zero_le_one; exact Real.rpow_nonneg (hΦ_pos _).le _]))
      (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> [exact zero_le_one; exact Real.rpow_nonneg (hΦ_pos _).le _])
  calc (∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1)) *
        ∏ pq ∈ (Finset.univ : Finset P).offDiag,
          |toU n Δ (e.symm pq.1) - toU n Δ (e.symm pq.2)| ^ (c pq.1 pq.2)
      ≤ ((∏ i : Fin n, C_u i * C_d i) *
          (∏ i : Fin n, if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (J_u_nonempty i) h)) ^ (a (e i) - 1) else 1) *
          (∏ i : Fin n, if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (J_d_nonempty i) h)) ^ (b (e i) - 1) else 1)) *
        ((∏ pq ∈ (Finset.univ : Finset P).offDiag, C_e pq) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag,
            if hne : pq.1 ≠ pq.2 then
              if h : m ∉ J_e e pq then (Φ_π n π Δ (maxIdx π (J_e e pq) (J_e_nonempty e hne) h)) ^ (c pq.1 pq.2) else 1
            else 1) :=
        mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hC1
    _ = C * ((∏ i : Fin n, if h : m ∉ J_u i then (Φ_π n π Δ (maxIdx π (J_u i) (J_u_nonempty i) h)) ^ (a (e i) - 1) else 1) *
          (∏ i : Fin n, if h : m ∉ J_d i then (Φ_π n π Δ (maxIdx π (J_d i) (J_d_nonempty i) h)) ^ (b (e i) - 1) else 1) *
          (∏ pq ∈ (Finset.univ : Finset P).offDiag,
            if hne : pq.1 ≠ pq.2 then
              if h : m ∉ J_e e pq then (Φ_π n π Δ (maxIdx π (J_e e pq) (J_e_nonempty e hne) h)) ^ (c pq.1 pq.2) else 1
            else 1)) := by dsimp [C]; ring
    _ = C * ∏ k : Fin n, (Φ_π n π Δ k) ^ (w k) := by rw [hcomb]

private lemma gapSimplex_integrable {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ} {c : P → P → ℝ}
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
      0 < (∑ u ∈ U, a u) + ∑ pq ∈ U.offDiag, c pq.1 pq.2)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
      0 < (∑ d ∈ D, b d) + ∑ pq ∈ D.offDiag, c pq.1 pq.2)
    (hc : ∀ K : Finset P, 2 ≤ K.card → Set.OrdConnected (K : Set P) →
      0 < ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, c pq.1 pq.2)
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j) :
    IntegrableOn
      (fun Δ : Fin (Fintype.card P) → ℝ ↦
        (∏ i : Fin (Fintype.card P),
          (toU (Fintype.card P) Δ i) ^ (a (e i) - 1) *
          (1 - toU (Fintype.card P) Δ i) ^ (b (e i) - 1)) *
        ∏ pq ∈ (Finset.univ : Finset P).offDiag,
          |toU (Fintype.card P) Δ (e.symm pq.1) - toU (Fintype.card P) Δ (e.symm pq.2)| ^ (c pq.1 pq.2))
      (gapSimplex (Fintype.card P)) := by
  classical
  let n := Fintype.card P
  let Diag : Set (Fin n → ℝ) :=
    ⋃ (k₁ : Fin (n + 1)), ⋃ (k₂ : Fin (n + 1)), ⋃ (_ : k₁ ≠ k₂),
      {Δ : Fin n → ℝ | Δ_full Δ k₁ = Δ_full Δ k₂}
  have hDiag_zero : volume Diag = 0 :=
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hne ↦
      measure_Δ_full_eq_zero hne
  have hsub : gapSimplex n ⊆ (⋃ π : Equiv.Perm (Fin (n + 1)), chamber n π) ∪ Diag := by
    intro Δ hΔ
    by_cases hdiag : ∃ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ ∧ Δ_full Δ k₁ = Δ_full Δ k₂
    · rcases hdiag with ⟨k₁, k₂, hne, heq⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr ⟨k₂, Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩)
    · push Not at hdiag
      left
      let π₀ := Tuple.sort (Δ_full Δ)
      refine Set.mem_iUnion.mpr ⟨π₀, hΔ, fun k₁ k₂ hk ↦ ?_⟩
      exact lt_of_le_of_ne (Tuple.monotone_sort (Δ_full Δ) hk.le)
        (hdiag (π₀ k₁) (π₀ k₂) (π₀.injective.ne hk.ne))
  refine (IntegrableOn.union ?_
    (by rw [IntegrableOn, Measure.restrict_eq_zero.mpr hDiag_zero]; exact integrable_zero_measure)).mono_set hsub
  rw [show (⋃ π : Equiv.Perm (Fin (n + 1)), chamber n π) =
      ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))), chamber n π by simp]
  exact integrableOn_finset_iUnion.mpr fun π _ ↦ chamber_integrable ha hb hc e he π

private lemma sufficiency {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ} {c : P → P → ℝ}
    (ha : ∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
      0 < (∑ u ∈ U, a u) + ∑ pq ∈ U.offDiag, c pq.1 pq.2)
    (hb : ∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
      0 < (∑ d ∈ D, b d) + ∑ pq ∈ D.offDiag, c pq.1 pq.2)
    (hc : ∀ K : Finset P, 2 ≤ K.card → Set.OrdConnected (K : Set P) →
      0 < ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, c pq.1 pq.2) :
    IntegrableOn
      (fun t : P → ℝ ↦
        (∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2))
      (MultipleZeta.orderPolytope P) := by
  classical
  let n := Fintype.card P
  let GoodPerm := {e : Fin n ≃ P // ∀ i j : Fin n, e j < e i → i < j}
  let DiagP : Set (P → ℝ) :=
    ⋃ x : P, ⋃ y : P, ⋃ (_ : x ≠ y), {t : P → ℝ | t x = t y}
  have hDiagP_zero : volume DiagP = 0 :=
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hxy ↦
      MultipleZeta.measure_diag_eq_zero hxy
  let chamberP : GoodPerm → Set (P → ℝ) := fun ⟨e, _⟩ ↦
    {t : P → ℝ | (∀ x, t x ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ i j : Fin n, i < j → t (e i) < t (e j)}
  have hsub : MultipleZeta.orderPolytope P ⊆ (⋃ e : GoodPerm, chamberP e) ∪ DiagP := by
    intro t ht
    by_cases hdiag : ∃ x y : P, x ≠ y ∧ t x = t y
    · rcases hdiag with ⟨x, y, hxy, heq⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hxy, heq⟩⟩⟩)
    · push Not at hdiag
      left
      let e₀ := Fintype.equivFin P
      let π := Tuple.sort (t ∘ e₀.symm)
      let e' : Fin n ≃ P := π.trans e₀.symm
      have he' : ∀ i j : Fin n, e' j < e' i → i < j := fun i j hij ↦ by
        have ht_lt : t (e' i) < t (e' j) := ht.2 (e' i) (e' j) hij
        have ht_mono : Monotone (t ∘ e₀.symm ∘ π) := Tuple.monotone_sort (t ∘ e₀.symm)
        by_contra hji; push Not at hji
        exact absurd (ht_mono hji) (not_le.mpr ht_lt)
      refine Set.mem_iUnion.mpr ⟨⟨e', he'⟩, ht.1, fun i j hij ↦ ?_⟩
      have ht_mono : Monotone (t ∘ e₀.symm ∘ π) := Tuple.monotone_sort (t ∘ e₀.symm)
      exact lt_of_le_of_ne (ht_mono hij.le) (hdiag (e' i) (e' j) (e'.injective.ne hij.ne))
  have hchamberP : ∀ e : GoodPerm,
      IntegrableOn
        (fun t : P → ℝ ↦
          (∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) *
            ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2))
        (chamberP e) := by
    rintro ⟨e, he⟩
    let Φ : (Fin n → ℝ) ≃ᵐ (P → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
    have hΦ_mp : MeasurePreserving Φ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
    rw [← hΦ_mp.integrableOn_comp_preimage Φ.measurableEmbedding]
    have hpre : Φ ⁻¹' chamberP ⟨e, he⟩ = simplex n := by
      ext u
      simp only [Set.mem_preimage, chamberP, simplex, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · have := h1 (e i)
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) ∈ _ at this
          rwa [Equiv.piCongrLeft_apply_apply] at this
        · have := h2 i j hij
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) <
            Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e j) at this
          rwa [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at this
      · rintro ⟨h1, h2⟩
        refine ⟨fun x ↦ ?_, fun i j hij ↦ ?_⟩
        · rw [← e.apply_symm_apply x]
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e (e.symm x)) ∈ _
          rw [Equiv.piCongrLeft_apply_apply]
          exact h1 (e.symm x)
        · change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) <
            Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e j)
          rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
          exact h2 hij
    rw [hpre]
    have hrew : (fun u : Fin n → ℝ ↦
        (∏ x : P, (Φ u x) ^ (a x - 1) * (1 - Φ u x) ^ (b x - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag, |Φ u pq.1 - Φ u pq.2| ^ (c pq.1 pq.2)) =
        fun u : Fin n → ℝ ↦
          (∏ i : Fin n, (u i) ^ (a (e i) - 1) * (1 - u i) ^ (b (e i) - 1)) *
            ∏ pq ∈ (Finset.univ : Finset P).offDiag,
              |u (e.symm pq.1) - u (e.symm pq.2)| ^ (c pq.1 pq.2) := by
      ext u
      have hΦ_apply : ∀ x : P, Φ u x = u (e.symm x) := fun x ↦ by
        conv_lhs => rw [← e.apply_symm_apply x]
        change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e (e.symm x)) = _
        rw [Equiv.piCongrLeft_apply_apply]
      congr 1
      · rw [← e.prod_comp]
        refine Finset.prod_congr rfl fun i _ ↦ by rw [hΦ_apply, e.symm_apply_apply]
      · refine Finset.prod_congr rfl fun pq _ ↦ by rw [hΦ_apply, hΦ_apply]
    simp_rw [Function.comp_def]
    rw [hrew]
    have hgap := gapSimplex_integrable ha hb hc e he
    have htoU := (toU_measurePreserving n).integrableOn_comp_preimage (toU n).measurableEmbedding
      (f := fun u : Fin n → ℝ ↦
        (∏ i : Fin n, (u i) ^ (a (e i) - 1) * (1 - u i) ^ (b (e i) - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag,
            |u (e.symm pq.1) - u (e.symm pq.2)| ^ (c pq.1 pq.2))
      (s := simplex n)
    have hpre2 : toU n ⁻¹' simplex n = gapSimplex n := by ext Δ; exact toU_mem_simplex_iff
    rw [hpre2] at htoU
    exact htoU.mp hgap
  refine (IntegrableOn.union ?_
    (by rw [IntegrableOn, Measure.restrict_eq_zero.mpr hDiagP_zero]; exact integrable_zero_measure)).mono_set hsub
  rw [show (⋃ e : GoodPerm, chamberP e) =
      ⋃ e ∈ (Finset.univ : Finset GoodPerm), chamberP e by simp]
  exact integrableOn_finset_iUnion.mpr fun e _ ↦ hchamberP e

end Sufficiency

section Necessity

private lemma rpow_ge_min_on_Icc {c d p u : ℝ} (hc : 0 < c) (h1 : c ≤ u) (h2 : u ≤ d) :
    min (c ^ p) (d ^ p) ≤ u ^ p := by
  by_cases hp : 0 ≤ p
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc.le h1 hp)
  · exact (min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos (hc.trans_le h1) h2 (le_of_not_ge hp))

private lemma rpow_pos_min_on_Icc {c d p : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < min (c ^ p) (d ^ p) :=
  lt_min (Real.rpow_pos_of_pos hc p) (Real.rpow_pos_of_pos hd p)

private def coordOf {n : ℕ} (m : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if m.1 < n then (if i.1 = m.1 then Fin.last n else i.castSucc) else i.castSucc

private lemma coordOf_ne {n : ℕ} (m : Fin (n + 1)) (i : Fin n) : coordOf m i ≠ m := by
  unfold coordOf
  split_ifs with h1 h2
  · intro heq; have := congrArg Fin.val heq; simp at this; omega
  · intro heq; have := congrArg Fin.val heq; simp at this; omega
  · intro heq; have := congrArg Fin.val heq; simp at this; have := i.2; omega

private lemma coordOf_injective {n : ℕ} (m : Fin (n + 1)) : Function.Injective (coordOf m) := by
  intro i j hij
  unfold coordOf at hij
  split_ifs at hij with h1 h2 h3 h4
  · exact Fin.ext (by omega)
  · have := congrArg Fin.val hij; simp at this; have := j.2; omega
  · have := congrArg Fin.val hij; simp at this; have := i.2; omega
  · exact Fin.castSucc_injective _ hij
  · exact Fin.castSucc_injective _ hij

private lemma coordOf_surj {n : ℕ} (m : Fin (n + 1)) {k : Fin (n + 1)} (hk : k ≠ m) :
    ∃ i : Fin n, coordOf m i = k := by
  by_cases hm : m.1 < n
  · by_cases hk_lt : k.1 < n
    · refine ⟨⟨k.1, hk_lt⟩, ?_⟩
      unfold coordOf; simp only [hm, ↓reduceIte]
      have hne : k.1 ≠ m.1 := fun h ↦ hk (Fin.ext h)
      simp only [hne, ↓reduceIte]; exact Fin.ext rfl
    · refine ⟨⟨m.1, hm⟩, ?_⟩
      unfold coordOf; simp only [hm, ↓reduceIte]
      exact Fin.ext (by have := k.2; simp; omega)
  · have hk_lt : k.1 < n := by
      have hm_n : m.1 = n := by have := m.2; omega
      have hne : k.1 ≠ n := fun h ↦ hk (Fin.ext (h.trans hm_n.symm))
      have := k.2; omega
    refine ⟨⟨k.1, hk_lt⟩, ?_⟩
    unfold coordOf; simp only [hm, ↓reduceIte]; exact Fin.ext rfl

private lemma Δ_full_shear_m_coordOf {n : ℕ} (m : Fin (n + 1)) (y : Fin n → ℝ) (i : Fin n) :
    Δ_full (shear_m n m y) (coordOf m i) = y i := by
  unfold coordOf shear_m
  by_cases hm : m.1 < n
  · simp only [hm, ↓reduceIte, ↓reduceDIte]
    by_cases him : i.1 = m.1
    · simp only [him, ↓reduceIte]
      dsimp [Δ_full]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      let m₀ : Fin n := ⟨m.1, hm⟩
      have hi_eq : i = m₀ := Fin.ext him
      rw [hi_eq]
      have hsum : ∑ j : Fin n, shear_m_aux n m₀ y j =
          (1 - ∑ k : Fin n, y k) + ∑ j ∈ Finset.univ.erase m₀, y j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
        simp only [shear_m_aux, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      have hsum2 : ∑ k : Fin n, y k = y m₀ + ∑ j ∈ Finset.univ.erase m₀, y j :=
        (Finset.add_sum_erase Finset.univ y (Finset.mem_univ m₀)).symm
      rw [hsum]; linarith
    · simp only [him, ↓reduceIte]
      dsimp [Δ_full]
      simp only [Fin.coe_castSucc, i.2, ↓reduceDIte]
      have hne : i ≠ ⟨m.1, hm⟩ := fun h ↦ him (congrArg Fin.val h)
      simp [shear_m_aux, hne]
  · simp only [hm, ↓reduceIte, ↓reduceDIte, MeasurableEquiv.refl_apply]
    dsimp [Δ_full]
    simp [i.2]

private lemma Δ_full_shear_m_self {n : ℕ} (m : Fin (n + 1)) (y : Fin n → ℝ) :
    Δ_full (shear_m n m y) m = 1 - ∑ i : Fin n, y i := by
  unfold shear_m
  by_cases hm : m.1 < n
  · simp only [hm, ↓reduceDIte]
    dsimp [Δ_full]
    simp [hm, shear_m_aux]
  · simp only [hm, ↓reduceDIte, MeasurableEquiv.refl_apply]
    dsimp [Δ_full]
    simp [hm]

private lemma shear_m_mem_gapSimplex_iff {n : ℕ} (m : Fin (n + 1)) {y : Fin n → ℝ} :
    shear_m n m y ∈ gapSimplex n ↔ y ∈ gapSimplex n := by
  have hiff : ∀ Δ : Fin n → ℝ, Δ ∈ gapSimplex n ↔ ∀ k : Fin (n + 1), 0 < Δ_full Δ k := fun Δ ↦ by
    constructor
    · exact Δ_full_pos
    · intro h
      refine ⟨fun i ↦ ?_, ?_⟩
      · have := h i.castSucc; dsimp [Δ_full] at this; simpa [i.2] using this
      · have := h (Fin.last n); dsimp [Δ_full] at this; simp at this; linarith
  rw [hiff, hiff]
  constructor
  · intro h k
    by_cases hk : k.1 < n
    · have := h (coordOf m ⟨k.1, hk⟩)
      rw [Δ_full_shear_m_coordOf] at this
      dsimp [Δ_full]; simpa [hk] using this
    · have := h m
      rw [Δ_full_shear_m_self] at this
      dsimp [Δ_full]; simpa [hk] using this
  · intro h k
    by_cases hkm : k = m
    · subst hkm; rw [Δ_full_shear_m_self]
      have := h (Fin.last n); dsimp [Δ_full] at this; simpa using this
    · obtain ⟨i, rfl⟩ := coordOf_surj m hkm
      rw [Δ_full_shear_m_coordOf]
      have := h i.castSucc; dsimp [Δ_full] at this; simpa [i.2] using this

private lemma necessity_of_subset {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ} {c : P → P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦
        (∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2))
      (MultipleZeta.orderPolytope P))
    (e : Fin (Fintype.card P) ≃ P) (he : ∀ i j : Fin (Fintype.card P), e j < e i → i < j)
    (S : Finset (Fin (Fintype.card P + 1))) (hSne : S.Nonempty) (hSss : S ≠ Finset.univ) :
    0 < expSum a b c e S := by
  classical
  by_contra hle
  push Not at hle
  let n := Fintype.card P
  have hm_ex : ∃ m : Fin (n + 1), m ∉ S := by
    by_contra h; push Not at h
    exact hSss (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨m, hmS⟩ := hm_ex
  -- Pull back integrability from orderPolytope P to chamberP e, then simplex n, gapSimplex n, and shear_m
  let chamberP_e : Set (P → ℝ) :=
    {t : P → ℝ | (∀ x, t x ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ i j : Fin n, i < j → t (e i) < t (e j)}
  have hch_sub : chamberP_e ⊆ MultipleZeta.orderPolytope P := fun t ht ↦
    ⟨ht.1, fun x y hyx ↦ by
      have hlt := he (e.symm x) (e.symm y) (by simpa using hyx)
      have := ht.2 _ _ hlt; simpa using this⟩
  have hint_ch := hint.mono_set hch_sub
  let Φ : (Fin n → ℝ) ≃ᵐ (P → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
  have hint_simp : IntegrableOn
      (fun u : Fin n → ℝ ↦
        (∏ i : Fin n, (u i) ^ (a (e i) - 1) * (1 - u i) ^ (b (e i) - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag,
            |u (e.symm pq.1) - u (e.symm pq.2)| ^ (c pq.1 pq.2))
      (simplex n) := by
    have hpre : Φ ⁻¹' chamberP_e = simplex n := by
      ext u; simp only [Set.mem_preimage, chamberP_e, simplex, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · have := h1 (e i); change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) ∈ _ at this
          rwa [Equiv.piCongrLeft_apply_apply] at this
        · have := h2 i j hij
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) <
            Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e j) at this
          rwa [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at this
      · rintro ⟨h1, h2⟩
        refine ⟨fun x ↦ ?_, fun i j hij ↦ ?_⟩
        · rw [← e.apply_symm_apply x]
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e (e.symm x)) ∈ _
          rw [Equiv.piCongrLeft_apply_apply]; exact h1 (e.symm x)
        · change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e i) <
            Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e j)
          rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]; exact h2 hij
    have hcomp := (hΦ_mp.integrableOn_comp_preimage Φ.measurableEmbedding).mpr hint_ch
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun u _ ↦ ?_) (measurableSet_simplex n)
    have hΦ_apply : ∀ x : P, Φ u x = u (e.symm x) := fun x ↦ by
      conv_lhs => rw [← e.apply_symm_apply x]
      change Equiv.piCongrLeft (fun _ ↦ ℝ) e u (e (e.symm x)) = _
      rw [Equiv.piCongrLeft_apply_apply]
    simp only [Function.comp_def]
    congr 1
    · rw [← e.prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ by rw [hΦ_apply, e.symm_apply_apply]
    · refine Finset.prod_congr rfl fun pq _ ↦ by rw [hΦ_apply, hΦ_apply]
  let F_Δ : (Fin n → ℝ) → ℝ := fun Δ ↦
    (∏ i : Fin n, (toU n Δ i) ^ (a (e i) - 1) * (1 - toU n Δ i) ^ (b (e i) - 1)) *
      ∏ pq ∈ (Finset.univ : Finset P).offDiag,
        |toU n Δ (e.symm pq.1) - toU n Δ (e.symm pq.2)| ^ (c pq.1 pq.2)
  have hint_gap : IntegrableOn F_Δ (gapSimplex n) := by
    have htoU := ((toU_measurePreserving n).integrableOn_comp_preimage (toU n).measurableEmbedding).mpr hint_simp
    have hpre : toU n ⁻¹' simplex n = gapSimplex n := by ext Δ; exact toU_mem_simplex_iff
    rwa [hpre] at htoU
  let G : (Fin n → ℝ) → ℝ := fun y ↦ F_Δ (shear_m n m y)
  have hint_G : IntegrableOn G (gapSimplex n) := by
    have hsh := ((shear_m_measurePreserving n m).integrableOn_comp_preimage
      (shear_m n m).measurableEmbedding).mpr hint_gap
    have hpre : shear_m n m ⁻¹' gapSimplex n = gapSimplex n := by
      ext y; exact shear_m_mem_gapSimplex_iff m
    rwa [hpre] at hsh
  -- Construct dyadic boxes B r in gapSimplex n
  let ε : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  let S_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ coordOf m i ∈ S
  have hS_idx_card : S_idx.card = S.card := by
    refine Finset.card_bij (fun i _ ↦ coordOf m i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact coordOf_injective m h
    · intro k hk
      have hkm : k ≠ m := fun h ↦ hmS (h ▸ hk)
      obtain ⟨i, rfl⟩ := coordOf_surj m hkm
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have hS_idx_ne : S_idx.Nonempty := Finset.card_pos.mp (hS_idx_card.symm ▸ hSne.card_pos)
  let B : ℕ → Set (Fin n → ℝ) := fun r ↦
    Set.univ.pi fun i : Fin n ↦
      if i ∈ S_idx then Set.Ioo ((1 / 2 : ℝ) ^ (r + 1) * ε) ((1 / 2 : ℝ) ^ r * ε)
      else Set.Ioo ε (2 * ε)
  have hB_meas : ∀ r, MeasurableSet (B r) := fun r ↦
    MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Ioo
  have hB_sub : ∀ r, B r ⊆ gapSimplex n := fun r y hy ↦ by
    have hpow_le : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hy_pos : ∀ i : Fin n, 0 < y i := fun i ↦ by
      have hi := hy i (Set.mem_univ i)
      by_cases h : i ∈ S_idx
      · simp only [h, ↓reduceIte] at hi
        exact (mul_pos (by positivity) hε_pos).trans hi.1
      · simp only [h, ↓reduceIte] at hi
        exact hε_pos.trans hi.1
    have hy_lt : ∀ i : Fin n, y i < 2 * ε := fun i ↦ by
      have hi := hy i (Set.mem_univ i)
      by_cases h : i ∈ S_idx
      · simp only [h, ↓reduceIte] at hi
        exact hi.2.trans_le (by nlinarith)
      · simp only [h, ↓reduceIte] at hi; exact hi.2
    refine ⟨hy_pos, ?_⟩
    calc ∑ i : Fin n, y i
        ≤ ∑ _i : Fin n, (2 * ε) := Finset.sum_le_sum fun i _ ↦ (hy_lt i).le
      _ = (n : ℝ) * (2 * ε) := by simp
      _ = (n : ℝ) / ((n : ℝ) + 1) := by dsimp [ε]; field_simp
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨i₀, hi₀⟩ := hS_idx_ne
  have hB_disj : Pairwise fun r₁ r₂ ↦ Disjoint (B r₁) (B r₂) := fun r₁ r₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 := hy1 i₀ (Set.mem_univ i₀)
    have h2 := hy2 i₀ (Set.mem_univ i₀)
    simp only [hi₀, ↓reduceIte] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (1 / 2 : ℝ) ^ r₂ ≤ (1 / 2 : ℝ) ^ (r₁ + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right hpow hε_pos.le
      linarith [h1.1, h2.2]
    · have hpow : (1 / 2 : ℝ) ^ r₁ ≤ (1 / 2 : ℝ) ^ (r₂ + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right hpow hε_pos.le
      linarith [h2.1, h1.2]
  -- Volume of B r
  let c₀ : ℝ := ∏ i : Fin n, if i ∈ S_idx then (1 / 2 : ℝ) * ε else ε
  have hc₀_pos : 0 < c₀ := Finset.prod_pos fun i _ ↦ by split_ifs <;> positivity
  have hB_vol : ∀ r : ℕ, (volume (B r)).toReal = c₀ * ((1 / 2 : ℝ) ^ r) ^ (S.card : ℝ) := fun r ↦ by
    rw [volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
    have hterm : ∀ i : Fin n,
        (volume (if i ∈ S_idx then Set.Ioo ((1 / 2 : ℝ) ^ (r + 1) * ε) ((1 / 2 : ℝ) ^ r * ε)
          else Set.Ioo ε (2 * ε))).toReal =
        (if i ∈ S_idx then (1 / 2 : ℝ) * ε else ε) *
          (if i ∈ S_idx then (1 / 2 : ℝ) ^ r else 1) := fun i ↦ by
      by_cases hi : i ∈ S_idx
      · have hle_pow : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ r :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ r)
        have hsub_nn : 0 ≤ (1 / 2 : ℝ) ^ r * ε - (1 / 2 : ℝ) ^ (r + 1) * ε := by nlinarith
        simp only [hi, ↓reduceIte, Real.volume_Ioo, ENNReal.toReal_ofReal hsub_nn]
        ring
      · simp only [hi, ↓reduceIte, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * ε - ε)]
        ring
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hS_idx_card, Real.rpow_natCast]
  -- Pointwise lower bound on G y for y ∈ B r
  let c_J : Finset (Fin (n + 1)) → ℝ → ℝ := fun J α ↦
    if J ⊆ S then min (((1 / 2 : ℝ) * ε) ^ α) ((((n : ℝ) + 1) * ε) ^ α)
    else min (ε ^ α) ((1 : ℝ) ^ α)
  have hc_J_pos : ∀ J α, 0 < c_J J α := fun J α ↦ by
    dsimp [c_J]; split_ifs
    · exact rpow_pos_min_on_Icc (by positivity) (by positivity)
    · exact rpow_pos_min_on_Icc hε_pos zero_lt_one
  have hJ_lower : ∀ (r : ℕ) (y : Fin n → ℝ) (hy : y ∈ B r)
      (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) (α : ℝ),
      c_J J α * (if J ⊆ S then ((1 / 2 : ℝ) ^ r) ^ α else 1) ≤
        (∑ k ∈ J, Δ_full (shear_m n m y) k) ^ α := by
    intro r y hy J hJ α
    have hΔ_mem : shear_m n m y ∈ gapSimplex n :=
      (shear_m_mem_gapSimplex_iff m).mpr (hB_sub r hy)
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
    by_cases hJS : J ⊆ S
    · simp only [c_J, hJS, ↓reduceIte]
      have hk_bnd : ∀ k ∈ J, (1 / 2 : ℝ) ^ (r + 1) * ε < Δ_full (shear_m n m y) k ∧
          Δ_full (shear_m n m y) k < (1 / 2 : ℝ) ^ r * ε := fun k hk ↦ by
        have hkS : k ∈ S := hJS hk
        have hkm : k ≠ m := fun h ↦ hmS (h ▸ hkS)
        obtain ⟨i, rfl⟩ := coordOf_surj m hkm
        rw [Δ_full_shear_m_coordOf]
        have hi_idx : i ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkS⟩
        have hyi := hy i (Set.mem_univ i)
        simpa only [hi_idx, ↓reduceIte, Set.mem_Ioo] using hyi
      obtain ⟨k₀, hk₀⟩ := hJ
      have hlow : (1 / 2 : ℝ) * ε * (1 / 2 : ℝ) ^ r ≤ ∑ k ∈ J, Δ_full (shear_m n m y) k := by
        calc (1 / 2 : ℝ) * ε * (1 / 2 : ℝ) ^ r
            = (1 / 2 : ℝ) ^ (r + 1) * ε := by ring
          _ ≤ Δ_full (shear_m n m y) k₀ := (hk_bnd k₀ hk₀).1.le
          _ ≤ ∑ k ∈ J, Δ_full (shear_m n m y) k :=
              Finset.single_le_sum (fun k _ ↦ (Δ_full_pos hΔ_mem k).le) hk₀
      have hhigh : ∑ k ∈ J, Δ_full (shear_m n m y) k ≤ ((n : ℝ) + 1) * ε * (1 / 2 : ℝ) ^ r := by
        have hcard : (J.card : ℝ) ≤ (n : ℝ) + 1 := by
          have hle : J.card ≤ n + 1 := by simpa using Finset.card_le_univ J
          exact_mod_cast hle
        calc ∑ k ∈ J, Δ_full (shear_m n m y) k
            ≤ ∑ _k ∈ J, ((1 / 2 : ℝ) ^ r * ε) := Finset.sum_le_sum fun k hk ↦ (hk_bnd k hk).2.le
          _ = (J.card : ℝ) * ((1 / 2 : ℝ) ^ r * ε) := by simp
          _ ≤ ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ r * ε) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ((n : ℝ) + 1) * ε * (1 / 2 : ℝ) ^ r := by ring
      have hsum_pos : 0 < ∑ k ∈ J, Δ_full (shear_m n m y) k :=
        lt_of_lt_of_le (by positivity) hlow
      have hdiv1 : (1 / 2 : ℝ) * ε ≤ (∑ k ∈ J, Δ_full (shear_m n m y) k) / (1 / 2 : ℝ) ^ r :=
        (le_div_iff₀ hpow_pos).mpr hlow
      have hdiv2 : (∑ k ∈ J, Δ_full (shear_m n m y) k) / (1 / 2 : ℝ) ^ r ≤ ((n : ℝ) + 1) * ε :=
        (div_le_iff₀ hpow_pos).mpr hhigh
      have hmin := rpow_ge_min_on_Icc (p := α) (by positivity) hdiv1 hdiv2
      have hmul : (∑ k ∈ J, Δ_full (shear_m n m y) k) ^ α =
          ((∑ k ∈ J, Δ_full (shear_m n m y) k) / (1 / 2 : ℝ) ^ r) ^ α * ((1 / 2 : ℝ) ^ r) ^ α := by
        rw [← Real.mul_rpow (div_nonneg hsum_pos.le hpow_pos.le) hpow_pos.le,
          div_mul_cancel₀ _ hpow_pos.ne']
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hpow_pos.le _)
    · simp only [c_J, hJS, ↓reduceIte, mul_one]
      have hex : ∃ k₀ ∈ J, k₀ ∉ S := by
        by_contra h; push Not at h; exact hJS h
      obtain ⟨k₀, hk₀J, hk₀S⟩ := hex
      have hk₀_ge : ε ≤ Δ_full (shear_m n m y) k₀ := by
        by_cases hkm : k₀ = m
        · subst hkm; rw [Δ_full_shear_m_self]
          have hsum_lt : ∑ i : Fin n, y i ≤ (n : ℝ) * (2 * ε) := by
            calc ∑ i : Fin n, y i
                ≤ ∑ _i : Fin n, (2 * ε) := Finset.sum_le_sum fun i _ ↦ by
                  have hi := hy i (Set.mem_univ i)
                  by_cases h : i ∈ S_idx
                  · simp only [h, ↓reduceIte] at hi
                    have hpow_le : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
                    nlinarith [hi.2, hε_pos]
                  · simp only [h, ↓reduceIte] at hi; exact hi.2.le
              _ = (n : ℝ) * (2 * ε) := by simp
          have h2ε : 1 - (n : ℝ) * (2 * ε) = 2 * ε := by dsimp [ε]; field_simp; ring
          calc ε ≤ 2 * ε := by linarith [hε_pos]
            _ = 1 - (n : ℝ) * (2 * ε) := h2ε.symm
            _ ≤ 1 - ∑ i : Fin n, y i := by linarith [hsum_lt]
        · obtain ⟨i₀, rfl⟩ := coordOf_surj m hkm
          rw [Δ_full_shear_m_coordOf]
          have hi₀_not : i₀ ∉ S_idx := fun h ↦ hk₀S (Finset.mem_filter.mp h).2
          have hyi₀ := hy i₀ (Set.mem_univ i₀)
          simp only [hi₀_not, ↓reduceIte] at hyi₀
          exact hyi₀.1.le
      have hlow : ε ≤ ∑ k ∈ J, Δ_full (shear_m n m y) k :=
        hk₀_ge.trans (Finset.single_le_sum (fun k _ ↦ (Δ_full_pos hΔ_mem k).le) hk₀J)
      have hhigh : ∑ k ∈ J, Δ_full (shear_m n m y) k ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ (Δ_full_pos hΔ_mem k).le).trans
          (Δ_full_sum _).le
      exact rpow_ge_min_on_Icc hε_pos hlow hhigh
  let C : ℝ :=
    (∏ i : Fin n, c_J (J_u i) (a (e i) - 1) * c_J (J_d i) (b (e i) - 1)) *
    ∏ pq ∈ (Finset.univ : Finset P).offDiag, c_J (J_e e pq) (c pq.1 pq.2)
  have hC_pos : 0 < C :=
    mul_pos (Finset.prod_pos fun i _ ↦ mul_pos (hc_J_pos _ _) (hc_J_pos _ _))
      (Finset.prod_pos fun pq _ ↦ hc_J_pos _ _)
  have hG_ge : ∀ r : ℕ, ∀ y ∈ B r,
      C * ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S - (S.card : ℝ)) ≤ ‖G y‖ := fun r y hy ↦ by
    have hΔ_mem : shear_m n m y ∈ gapSimplex n :=
      (shear_m_mem_gapSimplex_iff m).mpr (hB_sub r hy)
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
    have hG_nonneg : 0 ≤ G y := by
      dsimp [G, F_Δ]
      refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Finset.prod_nonneg fun _ _ ↦ ?_)
      · have hmem := (toU_mem_simplex_iff.mpr hΔ_mem).1 i
        exact mul_nonneg (Real.rpow_nonneg hmem.1.le _) (Real.rpow_nonneg (sub_pos.mpr hmem.2).le _)
      · exact Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_of_nonneg hG_nonneg]
    dsimp [G, F_Δ]
    have h1 : (∏ i : Fin n, (c_J (J_u i) (a (e i) - 1) * c_J (J_d i) (b (e i) - 1)) *
          (((1 / 2 : ℝ) ^ r) ^ (if J_u i ⊆ S then a (e i) - 1 else 0) *
           ((1 / 2 : ℝ) ^ r) ^ (if J_d i ⊆ S then b (e i) - 1 else 0))) ≤
        ∏ i : Fin n,
          (toU n (shear_m n m y) i) ^ (a (e i) - 1) *
          (1 - toU n (shear_m n m y) i) ^ (b (e i) - 1) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ ?_)
      rw [one_sub_toU_eq_sum_Δ_full, toU_eq_sum_Δ_full]
      have hu := hJ_lower r y hy (J_u i) (J_u_nonempty i) (a (e i) - 1)
      have hd := hJ_lower r y hy (J_d i) (J_d_nonempty i) (b (e i) - 1)
      have hu' : (if J_u i ⊆ S then ((1 / 2 : ℝ) ^ r) ^ (a (e i) - 1) else 1) =
          ((1 / 2 : ℝ) ^ r) ^ (if J_u i ⊆ S then a (e i) - 1 else 0) := by
        split_ifs <;> simp
      have hd' : (if J_d i ⊆ S then ((1 / 2 : ℝ) ^ r) ^ (b (e i) - 1) else 1) =
          ((1 / 2 : ℝ) ^ r) ^ (if J_d i ⊆ S then b (e i) - 1 else 0) := by
        split_ifs <;> simp
      rw [hu'] at hu; rw [hd'] at hd
      calc (c_J (J_u i) (a (e i) - 1) * c_J (J_d i) (b (e i) - 1)) *
            (((1 / 2 : ℝ) ^ r) ^ (if J_u i ⊆ S then a (e i) - 1 else 0) *
             ((1 / 2 : ℝ) ^ r) ^ (if J_d i ⊆ S then b (e i) - 1 else 0))
          = (c_J (J_u i) (a (e i) - 1) * ((1 / 2 : ℝ) ^ r) ^ (if J_u i ⊆ S then a (e i) - 1 else 0)) *
            (c_J (J_d i) (b (e i) - 1) * ((1 / 2 : ℝ) ^ r) ^ (if J_d i ⊆ S then b (e i) - 1 else 0)) := by ring
        _ ≤ _ := mul_le_mul hu hd (by positivity)
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ (Δ_full_pos hΔ_mem _).le) _)
    have h2 : (∏ pq ∈ (Finset.univ : Finset P).offDiag,
          c_J (J_e e pq) (c pq.1 pq.2) *
            ((1 / 2 : ℝ) ^ r) ^ (if J_e e pq ⊆ S then c pq.1 pq.2 else 0)) ≤
        ∏ pq ∈ (Finset.univ : Finset P).offDiag,
          |toU n (shear_m n m y) (e.symm pq.1) - toU n (shear_m n m y) (e.symm pq.2)| ^ (c pq.1 pq.2) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun pq hpq ↦ ?_)
      have hne := (Finset.mem_offDiag.mp hpq).2.2
      rw [toU_abs_sub_eq_sum_Δ_full e hΔ_mem hne]
      have he' := hJ_lower r y hy (J_e e pq) (J_e_nonempty e hne) (c pq.1 pq.2)
      have hrew : (if J_e e pq ⊆ S then ((1 / 2 : ℝ) ^ r) ^ (c pq.1 pq.2) else 1) =
          ((1 / 2 : ℝ) ^ r) ^ (if J_e e pq ⊆ S then c pq.1 pq.2 else 0) := by
        split_ifs <;> simp
      rwa [hrew] at he'
    have hmul := mul_le_mul h1 h2
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.prod_nonneg fun i _ ↦ by
        have hmem := (toU_mem_simplex_iff.mpr hΔ_mem).1 i
        exact mul_nonneg (Real.rpow_nonneg hmem.1.le _) (Real.rpow_nonneg (sub_pos.mpr hmem.2).le _))
    refine le_trans (le_of_eq ?_) hmul
    dsimp [C]
    simp_rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hpow_pos]
    have hpow_comb :
        ((1 / 2 : ℝ) ^ r) ^ (∑ i : Fin n, if J_u i ⊆ S then a (e i) - 1 else 0) *
        ((1 / 2 : ℝ) ^ r) ^ (∑ i : Fin n, if J_d i ⊆ S then b (e i) - 1 else 0) *
        ((1 / 2 : ℝ) ^ r) ^ (∑ pq ∈ (Finset.univ : Finset P).offDiag, if J_e e pq ⊆ S then c pq.1 pq.2 else 0) =
        ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S - (S.card : ℝ)) := by
      rw [← Real.rpow_add hpow_pos, ← Real.rpow_add hpow_pos]
      congr 1; unfold expSum; ring
    rw [← hpow_comb]; ring
  -- Integrate over B r and sum over r < N for contradiction
  have hint_norm : IntegrableOn (fun y ↦ ‖G y‖) (gapSimplex n) := hint_G.norm
  have hpiece : ∀ r : ℕ, c₀ * C ≤ ∫ y in B r, ‖G y‖ := fun r ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hge1 : 1 ≤ ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpow_pos hpow_le hle
    have hconst : IntegrableOn (fun _ : Fin n → ℝ ↦ C * ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S - (S.card : ℝ))) (B r) := by
      refine integrableOn_const (hs := ?_)
      have hfin : volume (B r) < ⊤ := by
        rw [volume_pi, Measure.pi_pi]
        exact ENNReal.prod_lt_top fun i _ ↦ by
          by_cases hi : i ∈ S_idx <;> simp [hi, Real.volume_Ioo]
      exact hfin.ne
    have hmono : ∫ y in B r, C * ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S - (S.card : ℝ)) ≤
        ∫ y in B r, ‖G y‖ :=
      setIntegral_mono_on hconst (hint_norm.mono_set (hB_sub r)) (hB_meas r) (hG_ge r)
    rw [setIntegral_const, smul_eq_mul, Measure.real, hB_vol r] at hmono
    calc c₀ * C
        ≤ c₀ * C * ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S) :=
          le_mul_of_one_le_right (mul_pos hc₀_pos hC_pos).le hge1
      _ = (c₀ * ((1 / 2 : ℝ) ^ r) ^ (S.card : ℝ)) *
            (C * ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S - (S.card : ℝ))) := by
          have : ((1 / 2 : ℝ) ^ r) ^ (S.card : ℝ) *
              ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S - (S.card : ℝ)) =
              ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S) := by
            rw [← Real.rpow_add hpow_pos]; ring_nf
          rw [show (c₀ * ((1 / 2 : ℝ) ^ r) ^ (S.card : ℝ)) *
              (C * ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S - (S.card : ℝ))) =
              c₀ * C * (((1 / 2 : ℝ) ^ r) ^ (S.card : ℝ) *
                ((1 / 2 : ℝ) ^ r) ^ (expSum a b c e S - (S.card : ℝ))) by ring, this]
      _ ≤ ∫ y in B r, ‖G y‖ := hmono
  have hsum_le : ∀ N : ℕ, (N : ℝ) * (c₀ * C) ≤ ∫ y in gapSimplex n, ‖G y‖ := fun N ↦ by
    have h1 : (N : ℝ) * (c₀ * C) ≤ ∑ r ∈ Finset.range N, ∫ y in B r, ‖G y‖ := by
      calc (N : ℝ) * (c₀ * C) = ∑ _r ∈ Finset.range N, (c₀ * C) := by simp
        _ ≤ ∑ r ∈ Finset.range N, ∫ y in B r, ‖G y‖ := Finset.sum_le_sum fun r _ ↦ hpiece r
    have h2 : ∑ r ∈ Finset.range N, ∫ y in B r, ‖G y‖ =
        ∫ y in ⋃ r ∈ Finset.range N, B r, ‖G y‖ :=
      (integral_biUnion_finset (Finset.range N) (fun r _ ↦ hB_meas r)
        (fun r₁ _ r₂ _ hne ↦ hB_disj hne) (fun r _ ↦ hint_norm.mono_set (hB_sub r))).symm
    have h3 : ∫ y in ⋃ r ∈ Finset.range N, B r, ‖G y‖ ≤ ∫ y in gapSimplex n, ‖G y‖ :=
      setIntegral_mono_set hint_norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        (ae_of_all _ fun _ hx ↦ Set.iUnion₂_subset (fun r _ ↦ hB_sub r) hx)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ y in gapSimplex n, ‖G y‖) / (c₀ * C))
  have hmul : ∫ y in gapSimplex n, ‖G y‖ < (N : ℝ) * (c₀ * C) :=
    (div_lt_iff₀ (mul_pos hc₀_pos hC_pos)).mp hN
  linarith [hsum_le N]

private lemma exists_linearExtension_of_block {P : Type*} [Fintype P] [PartialOrder P]
    (block : P → ℕ) (hblock : ∀ x y : P, x < y → block y ≤ block x) :
    ∃ e : Fin (Fintype.card P) ≃ P,
      (∀ i j : Fin (Fintype.card P), e j < e i → i < j) ∧
      Monotone (block ∘ e) := by
  classical
  let e₀ := Fintype.equivFin P
  let key : P → ℕ := fun x ↦ block x * (Fintype.card P + 1) + (Fintype.card P - posetRank x)
  have hkey_lt : ∀ x y : P, y < x → key x < key y := fun x y hyx ↦ by
    have h1 : block x ≤ block y := hblock y x hyx
    have h2 : posetRank y < posetRank x := posetRank_strictMono hyx
    have h3 : posetRank x < Fintype.card P := posetRank_lt_card x
    have h4 : posetRank y < Fintype.card P := posetRank_lt_card y
    have hmul : block x * (Fintype.card P + 1) ≤ block y * (Fintype.card P + 1) :=
      Nat.mul_le_mul_right _ h1
    dsimp [key]; omega
  let π := Tuple.sort (key ∘ e₀.symm)
  let e : Fin (Fintype.card P) ≃ P := π.trans e₀.symm
  have hkey_mono : Monotone (key ∘ e) := Tuple.monotone_sort (key ∘ e₀.symm)
  refine ⟨e, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · by_contra hji; push Not at hji
    exact absurd (hkey_mono hji) (not_le.mpr (hkey_lt (e i) (e j) hij))
  · have hle := hkey_mono hij
    dsimp [Function.comp_def, key] at hle ⊢
    have h1 : Fintype.card P - posetRank (e i) < Fintype.card P + 1 := by omega
    have h2 : Fintype.card P - posetRank (e j) < Fintype.card P + 1 := by omega
    by_contra hgt; push Not at hgt
    have : (block (e j) + 1) * (Fintype.card P + 1) ≤ block (e i) * (Fintype.card P + 1) :=
      Nat.mul_le_mul_right _ hgt
    nlinarith

private lemma necessity_upper {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ} {c : P → P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦
        (∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2))
      (MultipleZeta.orderPolytope P))
    (U : Finset P) (hUne : U.Nonempty) (hU : IsUpperSet (U : Set P)) :
    0 < (∑ u ∈ U, a u) + ∑ pq ∈ U.offDiag, c pq.1 pq.2 := by
  classical
  let block : P → ℕ := fun z ↦ if z ∈ U then 0 else 1
  have hblock : ∀ x y : P, x < y → block y ≤ block x := fun x y hxy ↦ by
    dsimp [block]
    by_cases hy : y ∈ U <;> by_cases hx : x ∈ U <;> simp [hy, hx]
    exact absurd (hU hxy.le hx) hy
  obtain ⟨e, he, hmono⟩ := exists_linearExtension_of_block block hblock
  have hU_lt : U.card - 1 < Fintype.card P := by
    have := hUne.card_pos; have := Finset.card_le_univ U; omega
  have hU_eq : U = Finset.univ.filter fun x : P ↦ (e.symm x).1 ≤ U.card - 1 := by
    have hdown : ∀ i j : Fin (Fintype.card P), i ≤ j → e j ∈ U → e i ∈ U := fun i j hij hj ↦ by
      have hm := hmono hij
      dsimp [Function.comp_def, block] at hm
      simp only [hj, ↓reduceIte] at hm
      by_contra hi; simp [hi] at hm
    have hcard_eq : (Finset.univ.filter fun x : P ↦ (e.symm x).1 ≤ U.card - 1).card = U.card := by
      have hbij : (Finset.univ.filter fun x : P ↦ (e.symm x).1 ≤ U.card - 1) =
          (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ 0 ≤ i.1 ∧ i.1 ≤ U.card - 1).map e.toEmbedding := by
        ext x; simp
      rw [hbij, Finset.card_map, card_filter_Icc_fin (Nat.zero_le _) hU_lt]
      have := hUne.card_pos; omega
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) hcard_eq.le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hgt; push Not at hgt
    have hsub : (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ i.1 ≤ (e.symm x).1).map e.toEmbedding ⊆ U := by
      intro y hy
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact hdown i (e.symm x) hi (by simpa using hx)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map] at hle
    have hc : (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ i.1 ≤ (e.symm x).1).card =
        (e.symm x).1 + 1 := by
      have h' : (Finset.univ.filter fun i : Fin (Fintype.card P) ↦ i.1 ≤ (e.symm x).1) =
          Finset.univ.filter fun i : Fin (Fintype.card P) ↦ 0 ≤ i.1 ∧ i.1 ≤ (e.symm x).1 := by
        ext i; simp
      rw [h', card_filter_Icc_fin (Nat.zero_le _) (e.symm x).2]; omega
    omega
  obtain ⟨_, _, hE⟩ := expSum_block_upper a b c e he hU_lt
  rw [← hU_eq] at hE
  rw [← hE]
  refine necessity_of_subset hint e he _ ?_ ?_
  · exact ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
  · intro h
    have hlast : Fin.last (Fintype.card P) ∈ Finset.univ.filter
        (fun k : Fin (Fintype.card P + 1) ↦ k.1 ≤ U.card - 1) := by rw [h]; exact Finset.mem_univ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hlast
    omega

private lemma necessity_lower {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ} {c : P → P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦
        (∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2))
      (MultipleZeta.orderPolytope P))
    (D : Finset P) (hDne : D.Nonempty) (hD : IsLowerSet (D : Set P)) :
    0 < (∑ d ∈ D, b d) + ∑ pq ∈ D.offDiag, c pq.1 pq.2 := by
  classical
  let block : P → ℕ := fun z ↦ if z ∈ D then 1 else 0
  have hblock : ∀ x y : P, x < y → block y ≤ block x := fun x y hxy ↦ by
    dsimp [block]; split_ifs with hy hx
    · exact le_rfl
    · exfalso; exact hx (hD hxy.le hy)
    · exact Nat.zero_le 1
    · exact le_rfl
  obtain ⟨e, he, hmono⟩ := exists_linearExtension_of_block block hblock
  let n := Fintype.card P
  have hDle : D.card ≤ n := by simpa [n] using Finset.card_le_univ D
  let l : ℕ := n + 1 - D.card
  have hl0 : 0 < l := by omega
  have hln : l ≤ n := by have := hDne.card_pos; omega
  have hD_eq : D = Finset.univ.filter fun x : P ↦ l - 1 ≤ (e.symm x).1 := by
    have hup : ∀ i j : Fin n, i ≤ j → e i ∈ D → e j ∈ D := fun i j hij hi ↦ by
      have hm := hmono hij
      dsimp [Function.comp_def, block] at hm
      simp only [hi, ↓reduceIte] at hm
      by_contra hj; simp [hj] at hm
    have hcard_eq : (Finset.univ.filter fun x : P ↦ l - 1 ≤ (e.symm x).1).card = D.card := by
      have hbij : (Finset.univ.filter fun x : P ↦ l - 1 ≤ (e.symm x).1) =
          (Finset.univ.filter fun i : Fin n ↦ l - 1 ≤ i.1 ∧ i.1 ≤ n - 1).map e.toEmbedding := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.toEmbedding_apply]
        constructor
        · intro h; exact ⟨e.symm x, ⟨h, by have := (e.symm x).2; omega⟩, by simp⟩
        · rintro ⟨i, hi, rfl⟩; simpa using hi.1
      rw [hbij, Finset.card_map, card_filter_Icc_fin (by omega) (by omega)]; omega
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) hcard_eq.le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun i : Fin n ↦ (e.symm x).1 ≤ i.1).map e.toEmbedding ⊆ D := by
      intro y hy
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact hup (e.symm x) i hi (by simpa using hx)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map] at hle
    have hc : (Finset.univ.filter fun i : Fin n ↦ (e.symm x).1 ≤ i.1).card = n - (e.symm x).1 := by
      have h' : (Finset.univ.filter fun i : Fin n ↦ (e.symm x).1 ≤ i.1) =
          Finset.univ.filter fun i : Fin n ↦ (e.symm x).1 ≤ i.1 ∧ i.1 ≤ n - 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega
      rw [h', card_filter_Icc_fin (by have := (e.symm x).2; omega) (by have := (e.symm x).2; omega)]
      have := (e.symm x).2; omega
    omega
  obtain ⟨_, _, hE⟩ := expSum_block_lower a b c e he hl0 hln
  rw [← hD_eq] at hE
  rw [← hE]
  refine necessity_of_subset hint e he _ ?_ ?_
  · exact ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hln⟩⟩
  · intro h
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ Finset.univ.filter
        (fun k : Fin (n + 1) ↦ l ≤ k.1) := by rw [h]; exact Finset.mem_univ _
    simp at h0; omega

private lemma necessity_ordConnected {P : Type*} [Fintype P] [PartialOrder P]
    {a b : P → ℝ} {c : P → P → ℝ}
    (hint : IntegrableOn
      (fun t : P → ℝ ↦
        (∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2))
      (MultipleZeta.orderPolytope P))
    (K : Finset P) (hKcard : 2 ≤ K.card) (hKord : Set.OrdConnected (K : Set P)) :
    0 < ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, c pq.1 pq.2 := by
  classical
  let n := Fintype.card P
  let A : Finset P := Finset.univ.filter fun y ↦ y ∉ K ∧ ∃ x ∈ K, x < y
  let block : P → ℕ := fun z ↦ if z ∈ A then 0 else if z ∈ K then 1 else 2
  have hblock : ∀ x y : P, x < y → block y ≤ block x := fun x y hxy ↦ by
    dsimp [block]
    by_cases hyA : y ∈ A
    · simp [hyA]
    · by_cases hyK : y ∈ K
      · simp only [hyA, hyK, ↓reduceIte]
        by_cases hxA : x ∈ A
        · exfalso
          obtain ⟨hxK, w, hwK, hwx⟩ := (Finset.mem_filter.mp hxA).2
          exact hxK (hKord.out hwK hyK ⟨hwx.le, hxy.le⟩)
        · simp only [hxA, ↓reduceIte]; split_ifs <;> omega
      · have hxA : x ∉ A := fun h ↦ by
          obtain ⟨_, w, hwK, hwx⟩ := (Finset.mem_filter.mp h).2
          exact hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK, w, hwK, hwx.trans hxy⟩)
        have hxK : x ∉ K := fun h ↦
          hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK, x, h, hxy⟩)
        simp [hyA, hyK, hxA, hxK]
  obtain ⟨e, he, hmono⟩ := exists_linearExtension_of_block block hblock
  have hdisjAK : Disjoint A K := Finset.disjoint_left.mpr fun x hxA hxK ↦
    (Finset.mem_filter.mp hxA).2.1 hxK
  have hAK_le : A.card + K.card ≤ n := by
    have := Finset.card_le_univ (A ∪ K)
    rw [Finset.card_union_of_disjoint hdisjAK] at this
    exact this
  let l : ℕ := A.card + 1
  let r : ℕ := A.card + K.card - 1
  have hl0 : 0 < l := by omega
  have hlr : l ≤ r := by omega
  have hrn : r < n := by omega
  -- Show A occupies indices [0, A.card - 1] and K occupies [A.card, A.card + K.card - 1]
  have hA_eq : ∀ x : P, x ∈ A ↔ (e.symm x).1 < A.card := by
    have hA_pre : A = Finset.univ.filter fun x : P ↦ (e.symm x).1 < A.card := by
      have hcard_eq : (Finset.univ.filter fun x : P ↦ (e.symm x).1 < A.card).card = A.card := by
        cases hAc : A.card with
        | zero => simp
        | succ m =>
          have hbij : (Finset.univ.filter fun x : P ↦ (e.symm x).1 < m + 1) =
              (Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.1 ∧ i.1 ≤ m).map e.toEmbedding := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.toEmbedding_apply]
            constructor
            · intro h; exact ⟨e.symm x, ⟨Nat.zero_le _, by omega⟩, by simp⟩
            · rintro ⟨i, hi, rfl⟩; simp; omega
          rw [hbij, Finset.card_map, card_filter_Icc_fin (Nat.zero_le _) (by omega)]; omega
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) hcard_eq.le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge; push Not at hge
      have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ (e.symm x).1).map e.toEmbedding ⊆ A := by
        intro y hy
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply] at hy
        obtain ⟨i, hi, rfl⟩ := hy
        have hm := hmono hi
        dsimp [Function.comp_def, block] at hm
        have hx' : e (e.symm x) ∈ A := by simpa using hx
        simp only [hx', ↓reduceIte] at hm
        by_contra hiA; simp only [hiA, ↓reduceIte] at hm; split_ifs at hm <;> omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map] at hle
      have hc : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ (e.symm x).1).card = (e.symm x).1 + 1 := by
        have h' : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ (e.symm x).1) =
            Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.1 ∧ i.1 ≤ (e.symm x).1 := by ext i; simp
        rw [h', card_filter_Icc_fin (Nat.zero_le _) (e.symm x).2]; omega
      omega
    intro x
    constructor
    · intro h; have := Finset.mem_filter.mp (hA_pre ▸ h); exact this.2
    · intro h; rw [hA_pre]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hAK_eq : ∀ x : P, x ∈ A ∪ K ↔ (e.symm x).1 ≤ r := by
    have hAK_pre : A ∪ K = Finset.univ.filter fun x : P ↦ (e.symm x).1 ≤ r := by
      have hcard_eq : (Finset.univ.filter fun x : P ↦ (e.symm x).1 ≤ r).card = (A ∪ K).card := by
        rw [Finset.card_union_of_disjoint hdisjAK]
        have hbij : (Finset.univ.filter fun x : P ↦ (e.symm x).1 ≤ r) =
            (Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.1 ∧ i.1 ≤ r).map e.toEmbedding := by
          ext x; simp
        rw [hbij, Finset.card_map, card_filter_Icc_fin (Nat.zero_le _) hrn]; omega
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) hcard_eq.le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hgt; push Not at hgt
      have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ (e.symm x).1).map e.toEmbedding ⊆ A ∪ K := by
        intro y hy
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply] at hy
        obtain ⟨i, hi, rfl⟩ := hy
        have hm := hmono hi
        dsimp [Function.comp_def, block] at hm
        simp only [Equiv.apply_symm_apply] at hm
        have hbx : (if x ∈ A then 0 else if x ∈ K then 1 else 2) ≤ 1 := by
          rw [Finset.mem_union] at hx
          rcases hx with hA | hK
          · simp [hA]
          · split_ifs <;> omega
        by_contra hiAK
        rw [Finset.mem_union, not_or] at hiAK
        simp only [hiAK.1, hiAK.2, ↓reduceIte] at hm
        omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_union_of_disjoint hdisjAK] at hle
      have hc : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ (e.symm x).1).card = (e.symm x).1 + 1 := by
        have h' : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ (e.symm x).1) =
            Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.1 ∧ i.1 ≤ (e.symm x).1 := by ext i; simp
        rw [h', card_filter_Icc_fin (Nat.zero_le _) (e.symm x).2]; omega
      omega
    intro x; rw [hAK_pre]; simp
  have hK_eq : K = Finset.univ.filter fun x : P ↦ l - 1 ≤ (e.symm x).1 ∧ (e.symm x).1 ≤ r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hA_eq x
    have h2 := hAK_eq x
    rw [Finset.mem_union] at h2
    have hnotAK : x ∈ K → x ∉ A := fun hxK hxA ↦ Finset.disjoint_left.mp hdisjAK hxA hxK
    constructor
    · intro hxK
      have hxA : ¬ (e.symm x).1 < A.card := mt h1.mpr (hnotAK hxK)
      have hle : (e.symm x).1 ≤ r := h2.mp (Or.inr hxK)
      exact ⟨by omega, hle⟩
    · rintro ⟨hge, hle⟩
      have hxA : x ∉ A := fun h ↦ by have := h1.mp h; omega
      exact (h2.mpr hle).resolve_left hxA
  obtain ⟨_, _, hE⟩ := expSum_block_ordConnected a b c e he hl0 hlr hrn
  rw [← hK_eq] at hE
  rw [← hE]
  refine necessity_of_subset hint e he _ ?_ ?_
  · exact ⟨⟨l, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlr⟩⟩
  · intro h
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ Finset.univ.filter
        (fun k : Fin (n + 1) ↦ l ≤ k.1 ∧ k.1 ≤ r) := by rw [h]; exact Finset.mem_univ _
    simp at h0

end Necessity

section MainTheorem

/-- Exact necessary and sufficient criterion for the Lebesgue integrability of inhomogeneous
signed Selberg–Beta kernels over the open order polytope `MultipleZeta.orderPolytope P` of an
arbitrary finite partially ordered set `P`. -/
theorem integrableOn_orderPolytope_selberg_iff
    {P : Type*} [Fintype P] [PartialOrder P]
    (a b : P → ℝ) (c : P → P → ℝ) :
    IntegrableOn
      (fun t : P → ℝ ↦
        (∏ x : P, (t x) ^ (a x - 1) * (1 - t x) ^ (b x - 1)) *
          ∏ pq ∈ (Finset.univ : Finset P).offDiag, |t pq.1 - t pq.2| ^ (c pq.1 pq.2))
      (MultipleZeta.orderPolytope P) ↔
      (∀ U : Finset P, U.Nonempty → IsUpperSet (U : Set P) →
        0 < (∑ u ∈ U, a u) + ∑ pq ∈ U.offDiag, c pq.1 pq.2) ∧
      (∀ D : Finset P, D.Nonempty → IsLowerSet (D : Set P) →
        0 < (∑ d ∈ D, b d) + ∑ pq ∈ D.offDiag, c pq.1 pq.2) ∧
      (∀ K : Finset P, 2 ≤ K.card → Set.OrdConnected (K : Set P) →
        0 < ((K.card : ℝ) - 1) + ∑ pq ∈ K.offDiag, c pq.1 pq.2) :=
  ⟨fun hint ↦ ⟨necessity_upper hint, necessity_lower hint, necessity_ordConnected hint⟩,
   fun ⟨ha, hb, hc⟩ ↦ sufficiency ha hb hc⟩

end MainTheorem

section SelbergCorollary

private structure Antichain (n : ℕ) where
  val : Fin n
deriving DecidableEq

private instance (n : ℕ) : Fintype (Antichain n) :=
  Fintype.ofEquiv (Fin n) ⟨Antichain.mk, Antichain.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance (n : ℕ) : PartialOrder (Antichain n) where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge _ _ := by simp [eq_comm]

private lemma prod_offDiag_abs_rpow_eq_prod_Ioi {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    (∏ pq ∈ (Finset.univ : Finset (Fin n)).offDiag, |x pq.1 - x pq.2| ^ θ) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ) := by
  let S₁ : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag.filter fun pq ↦ pq.1 < pq.2
  let S₂ : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag.filter fun pq ↦ pq.2 < pq.1
  have hunion : (Finset.univ : Finset (Fin n)).offDiag = S₁ ∪ S₂ := by
    ext ⟨i, j⟩
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ (lt_or_gt_of_ne h).elim (fun h' ↦ Or.inl ⟨h, h'⟩) (fun h' ↦ Or.inr ⟨h, h'⟩),
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun pq h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hS₂_eq : ∏ pq ∈ S₂, |x pq.1 - x pq.2| ^ θ = ∏ pq ∈ S₁, |x pq.1 - x pq.2| ^ θ := by
    refine Finset.prod_bij (fun pq _ ↦ (pq.2, pq.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ h; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and] at h ⊢; exact ⟨h.1.symm, h.2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; simp at h; exact Prod.ext h.2 h.1
    · intro ⟨i, j⟩ h; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and] at h
      exact ⟨(j, i), by simp [S₂, h.1.symm, h.2], rfl⟩
    · intro ⟨i, j⟩ _; rw [abs_sub_comm]
  have hS₁_eq : ∏ pq ∈ S₁, |x pq.1 - x pq.2| ^ θ =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ θ := by
    rw [← Finset.prod_sigma (Finset.univ : Finset (Fin n)) Finset.Ioi (fun p ↦ |x p.1 - x p.2| ^ θ)]
    refine Finset.prod_bij (fun pq _ ↦ ⟨pq.1, pq.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro ⟨i, j⟩ h; simp only [S₁, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        Finset.mem_sigma, Finset.mem_Ioi, true_and] at h ⊢; exact h.2
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
    · intro ⟨i, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at h
      exact ⟨(i, j), by simp [S₁, ne_of_lt h, h], rfl⟩
  rw [hunion, Finset.prod_union hdisj, hS₂_eq, hS₁_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h0 : |x i - x j| = 0
  · rw [h0]
    by_cases hθ : θ = 0 <;> simp [hθ, Real.zero_rpow]
  · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)), two_mul]

/-- Exact necessary and sufficient integrability characterization for the classical real Selberg
kernel `Real.selbergAbsKernel σ τ θ n` on `(0, 1)^n`, upgrading the one-way sufficiency theorem
`Real.integrableOn_selbergAbsKernel` from `PaperLib` and removing the superfluous `-1 < θ`
assumption at `n = 1`. -/
theorem integrableOn_selbergAbsKernel_iff
    {n : ℕ} (hn : 0 < n) (σ τ θ : ℝ) :
    IntegrableOn (Real.selbergAbsKernel σ τ θ n)
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ↔
      0 < σ ∧ 0 < τ ∧
        (2 ≤ n → -(1 : ℝ) / n < θ ∧ 0 < σ + (n - 1 : ℝ) * θ ∧ 0 < τ + (n - 1 : ℝ) * θ) := by
  classical
  let e : Fin n ≃ Antichain n := ⟨Antichain.mk, Antichain.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let Φ : (Fin n → ℝ) ≃ᵐ (Antichain n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
  have hpre : Φ ⁻¹' MultipleZeta.orderPolytope (Antichain n) =
      Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, MultipleZeta.mem_orderPolytope_iff, Set.mem_pi, Set.mem_univ,
      forall_const]
    constructor
    · intro ⟨h1, _⟩ i
      have := h1 (e i); change Equiv.piCongrLeft (fun _ ↦ ℝ) e x (e i) ∈ _ at this
      rwa [Equiv.piCongrLeft_apply_apply] at this
    · intro h1
      refine ⟨fun y ↦ ?_, fun _ _ hlt ↦ False.elim hlt⟩
      rw [← e.apply_symm_apply y]
      change Equiv.piCongrLeft (fun _ ↦ ℝ) e x (e (e.symm y)) ∈ _
      rw [Equiv.piCongrLeft_apply_apply]; exact h1 (e.symm y)
  have hiff_poly :
      IntegrableOn (Real.selbergAbsKernel σ τ θ n)
        (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ↔
      IntegrableOn
        (fun t : Antichain n → ℝ ↦
          (∏ x : Antichain n, (t x) ^ (σ - 1) * (1 - t x) ^ (τ - 1)) *
            ∏ pq ∈ (Finset.univ : Finset (Antichain n)).offDiag, |t pq.1 - t pq.2| ^ θ)
        (MultipleZeta.orderPolytope (Antichain n)) := by
    rw [← hΦ_mp.integrableOn_comp_preimage Φ.measurableEmbedding, hpre]
    refine integrableOn_congr_fun (fun x hx ↦ ?_)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    have hΦ_apply : ∀ y : Antichain n, Φ x y = x (e.symm y) := fun y ↦ by
      conv_lhs => rw [← e.apply_symm_apply y]
      change Equiv.piCongrLeft (fun _ ↦ ℝ) e x (e (e.symm y)) = _
      rw [Equiv.piCongrLeft_apply_apply]
    simp only [Real.selbergAbsKernel_def, Function.comp_def]
    congr 1
    · rw [← e.prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi := hx i (Set.mem_univ i)
      rw [hΦ_apply, e.symm_apply_apply, abs_of_pos hi.1, abs_of_pos (sub_pos.mpr hi.2)]
    · rw [← prod_offDiag_abs_rpow_eq_prod_Ioi x θ]
      refine Finset.prod_bij (fun pq _ ↦ (e pq.1, e pq.2)) ?_ ?_ ?_ ?_
      · intro pq hpq; simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hpq ⊢
        exact e.injective.ne hpq
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; simp at h; exact Prod.ext h.1 h.2
      · intro ⟨a, b⟩ hab; simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hab
        exact ⟨(e.symm a, e.symm b), by simp [e.symm.injective.ne hab], by simp⟩
      · intro pq _; simp only [hΦ_apply, e.symm_apply_apply]
  rw [hiff_poly, integrableOn_orderPolytope_selberg_iff (a := fun _ ↦ σ) (b := fun _ ↦ τ) (c := fun _ _ ↦ θ)]
  have hsum_card : ∀ (S : Finset (Antichain n)) (w : ℝ),
      (∑ _u ∈ S, w) + (∑ _pq ∈ S.offDiag, θ) =
        (S.card : ℝ) * (w + ((S.card : ℝ) - 1) * θ) := fun S w ↦ by
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.offDiag_card]
    have hle : S.card ≤ S.card * S.card := Nat.le_mul_self S.card
    rw [Nat.cast_sub hle, Nat.cast_mul]; ring
  have hsum_K : ∀ (K : Finset (Antichain n)),
      ((K.card : ℝ) - 1) + (∑ _pq ∈ K.offDiag, θ) =
        ((K.card : ℝ) - 1) * (1 + (K.card : ℝ) * θ) := fun K ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
    have hle : K.card ≤ K.card * K.card := Nat.le_mul_self K.card
    rw [Nat.cast_sub hle, Nat.cast_mul]; ring
  have hcard_univ : (Finset.univ : Finset (Antichain n)).card = n := by
    rw [Finset.card_univ, Fintype.card_congr e.symm, Fintype.card_fin]
  constructor
  · rintro ⟨hU, hD, hK⟩
    let x₀ : Antichain n := e ⟨0, hn⟩
    have hσ : 0 < σ := by
      have h := hU {x₀} (Finset.singleton_nonempty x₀) (fun _ _ hxy hx ↦ hxy ▸ hx)
      rw [hsum_card] at h; simpa using h
    have hτ : 0 < τ := by
      have h := hD {x₀} (Finset.singleton_nonempty x₀) (fun _ _ hxy hx ↦ hxy ▸ hx)
      rw [hsum_card] at h; simpa using h
    refine ⟨hσ, hτ, fun hn2 ↦ ?_⟩
    have huniv_ne : (Finset.univ : Finset (Antichain n)).Nonempty := ⟨x₀, Finset.mem_univ _⟩
    have h1 := hU Finset.univ huniv_ne (fun _ _ _ _ ↦ by simp)
    have h2 := hD Finset.univ huniv_ne (fun _ _ _ _ ↦ by simp)
    have h3 := hK Finset.univ (hcard_univ.symm ▸ hn2) (by rw [Finset.coe_univ]; exact Set.ordConnected_univ)
    rw [hsum_card, hcard_univ] at h1 h2
    rw [hsum_K, hcard_univ] at h3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith
    refine ⟨?_, (mul_pos_iff_of_pos_left hn_pos).mp h1, (mul_pos_iff_of_pos_left hn_pos).mp h2⟩
    have h1n : 0 < 1 + (n : ℝ) * θ := (mul_pos_iff_of_pos_left hn1_pos).mp h3
    rw [neg_div, neg_lt_iff_pos_add]
    have hdiv : 0 < (1 + (n : ℝ) * θ) / (n : ℝ) := div_pos h1n hn_pos
    have hsplit : (1 + (n : ℝ) * θ) / (n : ℝ) = 1 / (n : ℝ) + θ := by field_simp
    linarith
  · rintro ⟨hσ, hτ, hge2⟩
    have hlin : ∀ {w : ℝ} (hw : 0 < w) (hwn : 2 ≤ n → 0 < w + (n - 1 : ℝ) * θ)
        (S : Finset (Antichain n)), S.Nonempty → 0 < (∑ _u ∈ S, w) + ∑ _pq ∈ S.offDiag, θ := by
      intro w hw hwn S hSne
      rw [hsum_card]
      have hk_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      refine mul_pos hk_pos ?_
      have hk_le : S.card ≤ n := (Finset.card_le_card (Finset.subset_univ S)).trans_eq hcard_univ
      by_cases h1 : S.card = 1
      · simp [h1, hw]
      · have hn2 : 2 ≤ n := by have := hSne.card_pos; omega
        have hwn' := hwn hn2
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith
        have hk_le' : (S.card : ℝ) - 1 ≤ (n : ℝ) - 1 := by
          have : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le; linarith
        have hk_pos1 : (0 : ℝ) < (S.card : ℝ) - 1 := by
          have : 2 ≤ S.card := by have := hSne.card_pos; omega
          have : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.mpr this; linarith
        have hcomb : ((n : ℝ) - 1) * (w + ((S.card : ℝ) - 1) * θ) =
            ((n : ℝ) - (S.card : ℝ)) * w + ((S.card : ℝ) - 1) * (w + ((n : ℝ) - 1) * θ) := by ring
        have hpos_rhs : 0 < ((n : ℝ) - 1) * (w + ((S.card : ℝ) - 1) * θ) := by
          rw [hcomb]
          exact add_pos_of_nonneg_of_pos
            (mul_nonneg (by linarith) hw.le) (mul_pos hk_pos1 hwn')
        exact (mul_pos_iff_of_pos_left hn1_pos).mp hpos_rhs
    refine ⟨fun U hUne _ ↦ hlin hσ (fun hn2 ↦ (hge2 hn2).2.1) U hUne,
      fun D hDne _ ↦ hlin hτ (fun hn2 ↦ (hge2 hn2).2.2) D hDne,
      fun K hK2 _ ↦ ?_⟩
    rw [hsum_K]
    have hk_le : K.card ≤ n := (Finset.card_le_card (Finset.subset_univ K)).trans_eq hcard_univ
    have hn2 : 2 ≤ n := hK2.trans hk_le
    have hθ := (hge2 hn2).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1n : 0 < 1 + (n : ℝ) * θ := by
      rw [neg_div, neg_lt_iff_pos_add] at hθ
      have hmul := mul_pos hn_pos hθ
      have heq : (n : ℝ) * (θ + 1 / (n : ℝ)) = 1 + (n : ℝ) * θ := by field_simp; ring
      linarith
    have hk1_pos : (0 : ℝ) < (K.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K.card : ℝ) := Nat.ofNat_le_cast.mpr hK2; linarith
    refine mul_pos hk1_pos ?_
    have hk_pos : (0 : ℝ) < (K.card : ℝ) := by
      have : (2 : ℝ) ≤ (K.card : ℝ) := Nat.ofNat_le_cast.mpr hK2; linarith
    have hk_le' : (K.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le
    by_cases hθ_nonneg : 0 ≤ θ
    · nlinarith
    · nlinarith

end SelbergCorollary

section Examples

/-! ### Example 1: Non-interval order-convex divergence vs. convergence on the crown poset $K_{2,2}$ -/

private structure Crown where
  val : Fin 4
deriving DecidableEq

private instance : Fintype Crown :=
  Fintype.ofEquiv (Fin 4) ⟨Crown.mk, Crown.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : PartialOrder Crown where
  le x y := x = y ∨ (x.val.1 < 2 ∧ 2 ≤ y.val.1)
  lt x y := x.val.1 < 2 ∧ 2 ≤ y.val.1
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | ⟨h1a, h1b⟩
    · exact h2
    · rcases h2 with rfl | ⟨h2a, h2b⟩
      · exact Or.inr ⟨h1a, h1b⟩
      · omega
  le_antisymm x y h1 h2 := by
    rcases h1 with rfl | ⟨h1a, h1b⟩
    · rfl
    · rcases h2 with rfl | ⟨h2a, h2b⟩
      · rfl
      · omega
  lt_iff_le_not_ge x y := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr ⟨h1, h2⟩, fun h ↦ ?_⟩
      rcases h with rfl | ⟨h3, h4⟩ <;> omega
    · rintro ⟨h1, h2⟩
      rcases h1 with rfl | h
      · exact absurd (Or.inl rfl) h2
      · exact h

private instance : DecidableRel (· < · : Crown → Crown → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.val.1 < 2 ∧ 2 ≤ y.val.1))

/-- On the 4-element crown poset $K_{2,2}$ (`0, 1 < 2, 3`), every closed interval $[p, q]$ has
`|[p, q]| = 2` and satisfies `1 - 4/5 > 0`, yet the non-interval order-convex set $K_{2,2}$ has
4 comparable pairs giving `3 + 4 * (-4/5) = -1/5 < 0`, so the integral diverges. -/
example :
    ¬ IntegrableOn
      (fun t : Crown → ℝ ↦
        (∏ x : Crown, (t x) ^ ((10 : ℝ) - 1) * (1 - t x) ^ ((10 : ℝ) - 1)) *
          ∏ pq ∈ (Finset.univ : Finset Crown).offDiag,
            |t pq.1 - t pq.2| ^ (if pq.1 < pq.2 then (-4 / 5 : ℝ) else 0))
      (MultipleZeta.orderPolytope Crown) := by
  rw [integrableOn_orderPolytope_selberg_iff (a := fun _ ↦ (10 : ℝ)) (b := fun _ ↦ (10 : ℝ))
    (c := fun p q ↦ if p < q then (-4 / 5 : ℝ) else 0)]
  rintro ⟨_, _, hK⟩
  have h4 := hK Finset.univ (by decide) (by rw [Finset.coe_univ]; exact Set.ordConnected_univ)
  have hcard : (Finset.univ : Finset Crown).card = 4 := by decide
  have hsum : ∑ pq ∈ (Finset.univ : Finset Crown).offDiag,
      (if pq.1 < pq.2 then (-4 / 5 : ℝ) else 0) = 4 * (-4 / 5 : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ : Finset Crown).offDiag.filter fun pq ↦ pq.1 < pq.2).card = 4 := by
      decide
    rw [hc]; norm_num
  rw [hcard, hsum] at h4
  norm_num at h4

/-- Lowering the coupling strength on $K_{2,2}$ from `-4/5` to `-7/10` makes `3 + 4 * (-7/10) = 1/5 > 0`
and restores integrability. -/
example :
    IntegrableOn
      (fun t : Crown → ℝ ↦
        (∏ x : Crown, (t x) ^ ((10 : ℝ) - 1) * (1 - t x) ^ ((10 : ℝ) - 1)) *
          ∏ pq ∈ (Finset.univ : Finset Crown).offDiag,
            |t pq.1 - t pq.2| ^ (if pq.1 < pq.2 then (-7 / 10 : ℝ) else 0))
      (MultipleZeta.orderPolytope Crown) := by
  rw [integrableOn_orderPolytope_selberg_iff (a := fun _ ↦ (10 : ℝ)) (b := fun _ ↦ (10 : ℝ))
    (c := fun p q ↦ if p < q then (-7 / 10 : ℝ) else 0)]
  have hsum_eq : ∀ S : Finset Crown,
      ∑ pq ∈ S.offDiag, (if pq.1 < pq.2 then (-7 / 10 : ℝ) else 0) =
        ((S.offDiag.filter fun pq ↦ pq.1 < pq.2).card : ℝ) * (-7 / 10 : ℝ) := fun S ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hbound_U : ∀ S : Finset Crown, S.Nonempty →
      7 * (S.offDiag.filter fun pq ↦ pq.1 < pq.2).card < 100 * S.card := by decide
  have hbound_K : ∀ K : Finset Crown, 2 ≤ K.card →
      7 * (K.offDiag.filter fun pq ↦ pq.1 < pq.2).card < 10 * (K.card - 1) := by decide
  refine ⟨fun U hUne _ ↦ ?_, fun D hDne _ ↦ ?_, fun K hK2 _ ↦ ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, hsum_eq]
    have h : (7 * ((U.offDiag.filter fun pq ↦ pq.1 < pq.2).card : ℝ)) < 100 * (U.card : ℝ) := by
      exact_mod_cast hbound_U U hUne
    linarith
  · rw [Finset.sum_const, nsmul_eq_mul, hsum_eq]
    have h : (7 * ((D.offDiag.filter fun pq ↦ pq.1 < pq.2).card : ℝ)) < 100 * (D.card : ℝ) := by
      exact_mod_cast hbound_U D hDne
    linarith
  · rw [hsum_eq]
    have h : (7 * ((K.offDiag.filter fun pq ↦ pq.1 < pq.2).card : ℝ)) <
        10 * ((K.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hbound_K K hK2
    rw [Nat.cast_sub (by omega : 1 ≤ K.card), Nat.cast_one] at h
    linarith

/-! ### Example 2: Signed internal regularization on the 3-element chain `Fin 3` -/

/-- On `Fin 3` (`0 < 1 < 2`), the singular exponent `c(0, 2) = -5/2` violates the unsigned
threshold `|[0, 2]| - 1 = 2`, yet pairing it with `c(0, 1) = +1` regularizes the integral. -/
example :
    IntegrableOn
      (fun t : Fin 3 → ℝ ↦
        (∏ x : Fin 3, (t x) ^ ((1 : ℝ) - 1) * (1 - t x) ^ ((1 : ℝ) - 1)) *
          ∏ pq ∈ (Finset.univ : Finset (Fin 3)).offDiag,
            |t pq.1 - t pq.2| ^
              (if pq.1 = 0 ∧ pq.2 = 2 then (-5 / 2 : ℝ)
               else if pq.1 = 0 ∧ pq.2 = 1 then (1 : ℝ) else 0))
      (MultipleZeta.orderPolytope (Fin 3)) := by
  rw [integrableOn_orderPolytope_selberg_iff (a := fun _ ↦ (1 : ℝ)) (b := fun _ ↦ (1 : ℝ))
    (c := fun x y ↦ if x = 0 ∧ y = 2 then (-5 / 2 : ℝ) else if x = 0 ∧ y = 1 then (1 : ℝ) else 0)]
  let c : Fin 3 → Fin 3 → ℝ := fun x y ↦
    if x = 0 ∧ y = 2 then (-5 / 2 : ℝ) else if x = 0 ∧ y = 1 then (1 : ℝ) else 0
  have hsum_c : ∀ S : Finset (Fin 3),
      ∑ pq ∈ S.offDiag, c pq.1 pq.2 =
        (if (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then (-5 / 2 : ℝ) else 0) +
        (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then (1 : ℝ) else 0) := fun S ↦ by
    have hsplit : ∀ pq ∈ S.offDiag,
        c pq.1 pq.2 =
          (if pq = (0, 2) then (-5 / 2 : ℝ) else 0) +
          (if pq = (0, 1) then (1 : ℝ) else 0) := fun ⟨x, y⟩ _ ↦ by
      dsimp [c]; by_cases h1 : x = 0 ∧ y = 2 <;> by_cases h2 : x = 0 ∧ y = 1
      · exfalso; have : (1 : Fin 3) = 2 := h2.2.symm.trans h1.2; exact absurd this (by decide)
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, h2, Prod.ext_iff]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [Finset.mem_offDiag]
  refine ⟨fun U hUne hU ↦ ?_, fun D hDne hD ↦ ?_, fun K hK2 hK ↦ ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hsum_c]
    by_cases h0 : (0 : Fin 3) ∈ U
    · have h1 : (1 : Fin 3) ∈ U := hU (by decide : (0 : Fin 3) ≤ 1) h0
      have h2 : (2 : Fin 3) ∈ U := hU (by decide : (0 : Fin 3) ≤ 2) h0
      have hUuniv : U = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
        fin_cases x <;> assumption
      rw [hUuniv]; norm_num
    · simp only [h0, false_and, ↓reduceIte, add_zero]
      exact Nat.cast_pos.mpr hUne.card_pos
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hsum_c]
    by_cases h2 : (2 : Fin 3) ∈ D
    · have h0 : (0 : Fin 3) ∈ D := hD (by decide : (0 : Fin 3) ≤ 2) h2
      have h1 : (1 : Fin 3) ∈ D := hD (by decide : (1 : Fin 3) ≤ 2) h2
      have hDuniv : D = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
        fin_cases x <;> assumption
      rw [hDuniv]; norm_num
    · have hcard : (1 : ℝ) ≤ (D.card : ℝ) := Nat.one_le_cast.mpr hDne.card_pos
      simp [h2]; split_ifs <;> linarith
  · rw [hsum_c]
    by_cases h02 : (0 : Fin 3) ∈ K ∧ (2 : Fin 3) ∈ K
    · have h1 : (1 : Fin 3) ∈ K :=
        hK.out h02.1 h02.2 ⟨by decide, by decide⟩
      have hKuniv : K = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
        fin_cases x <;> [exact h02.1; exact h1; exact h02.2]
      rw [hKuniv]; norm_num
    · have hcard : (2 : ℝ) ≤ (K.card : ℝ) := Nat.ofNat_le_cast.mpr hK2
      simp only [h02, ↓reduceIte, zero_add]
      split_ifs <;> linarith

/-- Reducing the regularizing exponent `c(0, 1)` from `+1` to the critical value `+1/2` gives
`(3 - 1) + (-5/2 + 1/2) = 0`, causing divergence. -/
example :
    ¬ IntegrableOn
      (fun t : Fin 3 → ℝ ↦
        (∏ x : Fin 3, (t x) ^ ((1 : ℝ) - 1) * (1 - t x) ^ ((1 : ℝ) - 1)) *
          ∏ pq ∈ (Finset.univ : Finset (Fin 3)).offDiag,
            |t pq.1 - t pq.2| ^
              (if pq.1 = 0 ∧ pq.2 = 2 then (-5 / 2 : ℝ)
               else if pq.1 = 0 ∧ pq.2 = 1 then (1 / 2 : ℝ) else 0))
      (MultipleZeta.orderPolytope (Fin 3)) := by
  rw [integrableOn_orderPolytope_selberg_iff (a := fun _ ↦ (1 : ℝ)) (b := fun _ ↦ (1 : ℝ))
    (c := fun x y ↦ if x = 0 ∧ y = 2 then (-5 / 2 : ℝ) else if x = 0 ∧ y = 1 then (1 / 2 : ℝ) else 0)]
  rintro ⟨_, _, hK⟩
  have h3 := hK Finset.univ (by decide) (by rw [Finset.coe_univ]; exact Set.ordConnected_univ)
  have hsum : ∑ pq ∈ (Finset.univ : Finset (Fin 3)).offDiag,
      (if pq.1 = 0 ∧ pq.2 = 2 then (-5 / 2 : ℝ)
       else if pq.1 = 0 ∧ pq.2 = 1 then (1 / 2 : ℝ) else 0) = (-2 : ℝ) := by
    have hsplit : ∀ pq ∈ (Finset.univ : Finset (Fin 3)).offDiag,
        (if pq.1 = 0 ∧ pq.2 = 2 then (-5 / 2 : ℝ)
         else if pq.1 = 0 ∧ pq.2 = 1 then (1 / 2 : ℝ) else 0) =
          (if pq = (0, 2) then (-5 / 2 : ℝ) else 0) +
          (if pq = (0, 1) then (1 / 2 : ℝ) else 0) := fun ⟨x, y⟩ _ ↦ by
      by_cases h1 : x = 0 ∧ y = 2 <;> by_cases h2 : x = 0 ∧ y = 1
      · exfalso; have : (1 : Fin 3) = 2 := h2.2.symm.trans h1.2; exact absurd this (by decide)
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, h2, Prod.ext_iff]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [Finset.mem_offDiag]; norm_num
  rw [hsum] at h3
  norm_num at h3

/-! ### Example 3: Signed boundary regularization on the 2-element chain `Fin 2` -/

/-- On `Fin 2` (`0 < 1`), the endpoint weights `a(0) = -1/2, a(1) = 1/4` have negative total sum
`-1/4 < 0` (violating all unsigned criteria), yet the positive pairwise exponent `c(0, 1) = +1`
makes the integral converge. -/
example :
    IntegrableOn
      (fun t : Fin 2 → ℝ ↦
        (∏ x : Fin 2, (t x) ^ ((if x = 0 then (-1 / 2 : ℝ) else (1 / 4 : ℝ)) - 1) *
            (1 - t x) ^ ((1 : ℝ) - 1)) *
          ∏ pq ∈ (Finset.univ : Finset (Fin 2)).offDiag,
            |t pq.1 - t pq.2| ^ (if pq.1 = 0 ∧ pq.2 = 1 then (1 : ℝ) else 0))
      (MultipleZeta.orderPolytope (Fin 2)) := by
  rw [integrableOn_orderPolytope_selberg_iff
    (a := fun x : Fin 2 ↦ if x = 0 then (-1 / 2 : ℝ) else (1 / 4 : ℝ))
    (b := fun _ ↦ (1 : ℝ))
    (c := fun x y ↦ if x = 0 ∧ y = 1 then (1 : ℝ) else 0)]
  have hsum_c : ∀ S : Finset (Fin 2),
      ∑ pq ∈ S.offDiag, (if pq.1 = 0 ∧ pq.2 = 1 then (1 : ℝ) else 0) =
        if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then (1 : ℝ) else 0 := fun S ↦ by
    have hrew : ∀ pq ∈ S.offDiag,
        (if pq.1 = 0 ∧ pq.2 = 1 then (1 : ℝ) else 0) = if pq = (0, 1) then (1 : ℝ) else 0 :=
      fun ⟨x, y⟩ _ ↦ by simp [Prod.ext_iff]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
    simp [Finset.mem_offDiag]
  refine ⟨fun U hUne hU ↦ ?_, fun D hDne _ ↦ ?_, fun K hK2 _ ↦ ?_⟩
  · rw [hsum_c]
    by_cases h0 : (0 : Fin 2) ∈ U
    · have h1 : (1 : Fin 2) ∈ U := hU (by decide : (0 : Fin 2) ≤ 1) h0
      have hUuniv : U = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
        fin_cases x <;> assumption
      rw [hUuniv, Fin.sum_univ_two]; norm_num
    · have h1 : (1 : Fin 2) ∈ U := by
        obtain ⟨x, hx⟩ := hUne; fin_cases x
        · exact absurd hx h0
        · exact hx
      have hUs : U = {1} := by
        ext x; fin_cases x <;> simp [h0, h1]
      rw [hUs]; norm_num
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hsum_c]
    have hcard : (1 : ℝ) ≤ (D.card : ℝ) := Nat.one_le_cast.mpr hDne.card_pos
    split_ifs <;> linarith
  · rw [hsum_c]
    have hcard : (2 : ℝ) ≤ (K.card : ℝ) := Nat.ofNat_le_cast.mpr hK2
    split_ifs <;> linarith

/-! ### Example 4: Classical Selberg kernel critical divergence witness -/

/-- At `n = 3, σ = 1, τ = 1, θ = -1/3`, the classical Selberg kernel hits the critical boundary
`θ = -1/n` and fails to be integrable on `(0, 1)^3`. -/
example :
    ¬ IntegrableOn (Real.selbergAbsKernel 1 1 (-1 / 3) 3)
      (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1) := by
  rw [integrableOn_selbergAbsKernel_iff (by decide : 0 < 3)]
  norm_num

end Examples

end PosetSelbergIntegral
