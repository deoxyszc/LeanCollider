import PaperLib.Dynamics.Circle.Ostrowski
import PaperLib.Algebra.ContinuedFractions.Folding
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

/-!
# Ostrowski Characterization and Folding Dichotomy for Best Approximation Denominators

This file bridges three domains in Lean 4 while eliminating intermediate continued-fraction
stream scaffolding (`GenContFract.of`, `GenContFract.TerminatedAt`):

1. **Dynamics** (`PaperLib.Dynamics.Circle.Ostrowski`):
   Gauss-map continuant denominators `Dynamics.convDen α k`, Ostrowski level thresholds
   `Dynamics.ostrowskiThreshold α k = q_k(α) + q_{k-1}(α)`, and unique Ostrowski numeration
   `(ostrowskiLevel α n, ostrowskiMul α n, ostrowskiRem α n)`;
2. **Algebra** (`PaperLib.Algebra.ContinuedFractions.Folding`):
   canonical regular continued fractions `GenContFract.regularCF`, continuants, and the
   van der Poorten–Shallit folding lemma (`regularCF_fold_one`, `regularCF_fold_of_two_le`);
3. **Number Theory** (`PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange`):
   Lagrange's law for best rational approximations of the second kind (`Real.IsBestApproxSecondKind`)
   and best approximation denominators (`Real.IsBestApproxDen`).

## Main Results

- `Discovery.isBestApproxDen_iff_ostrowski_of_two_le`:
  For any irrational `α : ℝ` and any `n ≥ 2`, `n` is a best approximation denominator for `α`
  if and only if its Ostrowski numeration has maximal multiplier `ostrowskiMul α n = a_{k+1}(α)`
  and zero remainder `ostrowskiRem α n = 0` (sharp at `n = 1`).
- `Discovery.foldedConvergent_bestApproxDen_of_two_le`:
  For irrational `α ∈ (0, 1/2)`, `m ≥ 2` with `a_m(α) ≥ 2`, and folding multiplier `b ≥ 2`,
  the van der Poorten–Shallit folded rational `foldedConvergent α m b` satisfies:
  1. exact prefix agreement of best approximation denominators with `α` up to `q_m(α)`;
  2. `(p_m(α), q_m(α))` is a best approximation of the second kind to `foldedConvergent α m b`;
  3. the immediate successor best approximation denominator after `q_m(α)` is exactly
     `(b - 1) * q_m(α) + q_{m-1}(α)` (which equals `ostrowskiThreshold α m` at `b = 2` and has
     Ostrowski representation `(m, b - 1, 0)` whenever `b - 1 ≤ a_{m+1}(α)`);
  4. the best approximation denominator spectrum has exact cardinality `2 * m + 3`.
- `Discovery.foldedConvergent_bestApproxDen_one`:
  At the critical multiplier `b = 1` (sharpness/collapse), `q_m(α)` drops out of the best
  approximation denominator spectrum, the spectrum agrees with `α` strictly below `q_m(α)`,
  jumps directly from `q_{m-1}(α)` to `ostrowskiThreshold α m`, and has exact cardinality `2 * m + 1`.
-/

namespace Discovery

open GenContFract Dynamics Real

/-! ### 1. Ostrowski Characterization of Best Approximation Denominators -/

/-- For every irrational `α : ℝ` and integer `n ≥ 2`, `n` is a best approximation denominator for
`α` if and only if its Ostrowski representation has maximal multiplier
`ostrowskiMul α n = cfPartQuotNat α (ostrowskiLevel α n + 1)` and zero remainder
`ostrowskiRem α n = 0`. -/
theorem isBestApproxDen_iff_ostrowski_of_two_le {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hn : 2 ≤ n) :
    IsBestApproxDen α n ↔
      ostrowskiMul α n = cfPartQuotNat α (ostrowskiLevel α n + 1) ∧ ostrowskiRem α n = 0 := by
  constructor
  · intro hden
    obtain ⟨m, hm⟩ := isBestApproxDen_iff_exists_eq_den_convergent.mp hden
    rw [den_convergent_eq_convDen hα] at hm
    cases m with
    | zero =>
      simp only [convDen_zero] at hm
      omega
    | succ k =>
      have hrep : IsOstrowskiRep α n k (cfPartQuotNat α (k + 1)) 0 := by
        refine ⟨?_, one_le_cfPartQuotNat_succ hα k, le_rfl, one_le_convDen hα k⟩
        rw [hm, convDen_succ_eq, add_zero]
      have hcanon := isOstrowskiRep_ostrowskiLevel hα (by omega : 1 ≤ n)
      have heq := eq_of_isOstrowskiRep hα hcanon hrep
      have hk : ostrowskiLevel α n = k := congrArg Prod.fst heq
      have hμ : ostrowskiMul α n = cfPartQuotNat α (k + 1) := congrArg (fun p ↦ p.2.1) heq
      have hr : ostrowskiRem α n = 0 := congrArg (fun p ↦ p.2.2) heq
      exact ⟨hk ▸ hμ, hr⟩
  · rintro ⟨hμ, hr⟩
    have hcanon := isOstrowskiRep_ostrowskiLevel hα (by omega : 1 ≤ n)
    rcases hcanon with ⟨heq, -, -, -⟩
    rw [hμ, hr, add_zero, ← convDen_succ_eq] at heq
    rw [heq, ← den_convergent_eq_convDen hα]
    exact isBestApproxDen_den_convergent α (ostrowskiLevel α n + 1)

/-! ### 2. Rational-to-Real `GenContFract.of` Bridge (Internal Scaffolding) -/

private lemma floor_ratCast (q : ℚ) : ⌊(q : ℝ)⌋ = ⌊q⌋ := by
  rw [Int.floor_eq_iff]
  have h := Int.floor_eq_iff.mp (rfl : ⌊q⌋ = ⌊q⌋)
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private lemma fract_ratCast (q : ℚ) : Int.fract (q : ℝ) = ((Int.fract q : ℚ) : ℝ) := by
  rw [Int.fract, Int.fract, floor_ratCast]; push_cast; rfl

private lemma ratCast_intFractPair_stream (q : ℚ) (k : ℕ) :
    IntFractPair.stream (q : ℝ) k =
      (IntFractPair.stream q k).map (fun p ↦ ⟨p.b, (p.fr : ℝ)⟩) := by
  induction k generalizing q with
  | zero =>
    change some (IntFractPair.of (q : ℝ)) =
      (some (IntFractPair.of q)).map (fun p ↦ ⟨p.b, (p.fr : ℝ)⟩)
    simp only [Option.map_some, IntFractPair.of, floor_ratCast, fract_ratCast]
  | succ k ih =>
    have h0 : IntFractPair.stream (q : ℝ) 0 = some (IntFractPair.of (q : ℝ)) := rfl
    have h0q : IntFractPair.stream q 0 = some (IntFractPair.of q) := rfl
    by_cases hfr : Int.fract q = 0
    · have hfrR : Int.fract (q : ℝ) = 0 := by rw [fract_ratCast, hfr, Rat.cast_zero]
      have hnoneR : IntFractPair.stream (q : ℝ) 1 = none :=
        IntFractPair.stream_eq_none_of_fr_eq_zero h0 hfrR
      have hnoneQ : IntFractPair.stream q 1 = none :=
        IntFractPair.stream_eq_none_of_fr_eq_zero h0q hfr
      have hstR : ∀ n, IntFractPair.stream (q : ℝ) (n + 1) = none := by
        intro n
        induction n with
        | zero => exact hnoneR
        | succ m ihm => exact IntFractPair.succ_nth_stream_eq_none_iff.mpr (Or.inl ihm)
      have hstQ : ∀ n, IntFractPair.stream q (n + 1) = none := by
        intro n
        induction n with
        | zero => exact hnoneQ
        | succ m ihm => exact IntFractPair.succ_nth_stream_eq_none_iff.mpr (Or.inl ihm)
      rw [hstR k, hstQ k]; rfl
    · have hfrR : Int.fract (q : ℝ) ≠ 0 := by
        intro h; apply hfr
        rw [fract_ratCast] at h
        exact_mod_cast h
      have hshiftR : ∀ n, IntFractPair.stream (q : ℝ) (n + 1) =
          IntFractPair.stream ((Int.fract (q : ℝ))⁻¹) n := by
        have h1 : IntFractPair.stream (q : ℝ) 1 =
            some (IntFractPair.of (Int.fract (q : ℝ))⁻¹) :=
          IntFractPair.stream_succ_of_some h0 hfrR
        intro n
        induction n with
        | zero => exact h1
        | succ m ihm =>
          change (IntFractPair.stream (q : ℝ) (m + 1)).bind _ = _
          rw [ihm]; rfl
      have hshiftQ : ∀ n, IntFractPair.stream q (n + 1) =
          IntFractPair.stream ((Int.fract q)⁻¹) n := by
        have h1 : IntFractPair.stream q 1 = some (IntFractPair.of (Int.fract q)⁻¹) :=
          IntFractPair.stream_succ_of_some h0q hfr
        intro n
        induction n with
        | zero => exact h1
        | succ m ihm =>
          change (IntFractPair.stream q (m + 1)).bind _ = _
          rw [ihm]; rfl
      have hinv : ((Int.fract (q : ℝ))⁻¹ : ℝ) = (((Int.fract q)⁻¹ : ℚ) : ℝ) := by
        rw [fract_ratCast, Rat.cast_inv]
      rw [hshiftR k, hshiftQ k, hinv]
      exact ih (Int.fract q)⁻¹

private lemma of_ratCast_s_get? (q : ℚ) (k : ℕ) :
    (GenContFract.of (q : ℝ)).s.get? k =
      ((GenContFract.of q).s.get? k).map (fun gp ↦ ⟨(gp.a : ℝ), (gp.b : ℝ)⟩) := by
  cases h : IntFractPair.stream q (k + 1) with
  | none =>
    have hR : IntFractPair.stream (q : ℝ) (k + 1) = none := by
      rw [ratCast_intFractPair_stream, h]; rfl
    have h1 : (GenContFract.of q).s.get? k = none :=
      of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr h
    have h2 : (GenContFract.of (q : ℝ)).s.get? k = none :=
      of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hR
    rw [h1, h2]; rfl
  | some ifp =>
    have hR : IntFractPair.stream (q : ℝ) (k + 1) = some ⟨ifp.b, (ifp.fr : ℝ)⟩ := by
      rw [ratCast_intFractPair_stream, h]; rfl
    have h1 := get?_of_eq_some_of_succ_get?_intFractPair_stream h
    have h2 := get?_of_eq_some_of_succ_get?_intFractPair_stream hR
    rw [h1, h2]; simp

private lemma of_ratCast_terminatedAt_iff (q : ℚ) (k : ℕ) :
    (GenContFract.of (q : ℝ)).TerminatedAt k ↔ (regularCF q).tail.length ≤ k := by
  rw [← of_terminatedAt_iff_regularCF_tail_length_le q k]
  change (GenContFract.of (q : ℝ)).s.get? k = none ↔ (GenContFract.of q).s.get? k = none
  rw [of_ratCast_s_get?, Option.map_eq_none_iff]

private lemma of_ratCast_s_get?_eq_regularCF_tail (q : ℚ) {k : ℕ}
    (hk : k < (regularCF q).tail.length) :
    (GenContFract.of (q : ℝ)).s.get? k = some ⟨1, (((regularCF q).tail[k]'hk : ℤ) : ℝ)⟩ := by
  have hpd := of_partDens_get?_eq_regularCF_tail q k
  rw [List.getElem?_eq_getElem hk, Option.map_some] at hpd
  have hne : ¬ (GenContFract.of q).TerminatedAt k := by
    rw [of_terminatedAt_iff_regularCF_tail_length_le]; omega
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hne
  have ha : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hgp)
  have hb : gp.b = (((regularCF q).tail[k]'hk : ℤ) : ℚ) := by
    have := partDen_eq_s_b hgp
    rw [hpd] at this
    exact Option.some.inj this.symm
  rw [of_ratCast_s_get?, hgp, Option.map_some, ha, hb]
  simp

private lemma den_convergent_ratCast_eq_continuant (q : ℚ) (k : ℕ)
    (hk : k ≤ (regularCF q).tail.length) :
    (((q : ℝ).convergent k).den : ℤ) = continuant ((regularCF q).tail.take k) := by
  suffices h : (GenContFract.of (q : ℝ)).dens k =
      ((continuant ((regularCF q).tail.take k) : ℤ) : ℝ) by
    rw [← Real.den_convergent] at h
    exact_mod_cast h
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · have h0 : 0 < (regularCF q).tail.length := by omega
      have hs := of_ratCast_s_get?_eq_regularCF_tail q h0
      rw [first_den_eq hs]
      have htake1 : (regularCF q).tail.take 1 = [(regularCF q).tail[0]'h0] := by
        simpa using List.take_succ_eq_append_getElem h0
      rw [htake1, continuant_singleton]
    · have hlt : k + 1 < (regularCF q).tail.length := by omega
      have hs := of_ratCast_s_get?_eq_regularCF_tail q hlt
      have hrec := dens_recurrence hs (ih k (by omega) (by omega))
        (ih (k + 1) (by omega) (by omega))
      rw [hrec, one_mul]
      have htake : (regularCF q).tail.take (k + 2) =
          (regularCF q).tail.take (k + 1) ++ [(regularCF q).tail[k + 1]'hlt] :=
        List.take_succ_eq_append_getElem hlt
      have htake1 : (regularCF q).tail.take (k + 1) =
          (regularCF q).tail.take k ++ [(regularCF q).tail[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega : k < (regularCF q).tail.length)
      rw [htake, htake1, List.append_assoc, List.singleton_append, continuant_concat_two, ← htake1]
      push_cast; ring

private lemma num_convergent_ratCast_eq_continuant (q : ℚ) (hq0 : ⌊q⌋ = 0) (k : ℕ)
    (hk : k ≤ (regularCF q).tail.length) :
    ((q : ℝ).convergent k).num = continuant (0 :: (regularCF q).tail.take k) := by
  suffices h : (GenContFract.of (q : ℝ)).nums k =
      ((continuant (0 :: (regularCF q).tail.take k) : ℤ) : ℝ) by
    rw [← Real.num_convergent] at h
    exact_mod_cast h
  have hflR : ⌊(q : ℝ)⌋ = 0 := by rw [floor_ratCast, hq0]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [of_h_eq_floor, hflR]
    · have h0 : 0 < (regularCF q).tail.length := by omega
      have hs := of_ratCast_s_get?_eq_regularCF_tail q h0
      rw [first_num_eq hs, of_h_eq_floor, hflR]
      have htake1 : (regularCF q).tail.take 1 = [(regularCF q).tail[0]'h0] := by
        simpa using List.take_succ_eq_append_getElem h0
      rw [htake1, continuant_cons_cons]
      simp
    · have hlt : k + 1 < (regularCF q).tail.length := by omega
      have hs := of_ratCast_s_get?_eq_regularCF_tail q hlt
      have hrec := nums_recurrence hs (ih k (by omega) (by omega))
        (ih (k + 1) (by omega) (by omega))
      rw [hrec, one_mul]
      have htake : (regularCF q).tail.take (k + 2) =
          (regularCF q).tail.take (k + 1) ++ [(regularCF q).tail[k + 1]'hlt] :=
        List.take_succ_eq_append_getElem hlt
      have htake1 : (regularCF q).tail.take (k + 1) =
          (regularCF q).tail.take k ++ [(regularCF q).tail[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega : k < (regularCF q).tail.length)
      rw [htake, htake1, List.append_assoc, List.singleton_append, ← List.cons_append,
        ← List.cons_append, continuant_concat_two, List.cons_append, ← htake1]
      push_cast; ring

private lemma den_convergent_ratCast_strictMono {q : ℚ}
    (hne : (regularCF q).tail ≠ []) (hhead : 2 ≤ (regularCF q).tail.head hne) :
    StrictMono (fun k : Fin ((regularCF q).tail.length + 1) ↦ ((q : ℝ).convergent k.1).den) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i < j at hij
  dsimp only
  suffices hstep : ∀ k : ℕ, k < (regularCF q).tail.length →
      ((q : ℝ).convergent k).den < ((q : ℝ).convergent (k + 1)).den by
    have hlt : ∀ d : ℕ, i + d + 1 ≤ (regularCF q).tail.length →
        ((q : ℝ).convergent i).den < ((q : ℝ).convergent (i + d + 1)).den := by
      intro d
      induction d with
      | zero => intro hle; exact hstep i (by omega)
      | succ d ih =>
        intro hle
        exact (ih (by omega)).trans (hstep (i + d + 1) (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    have hd' : j = i + d + 1 := by omega
    rw [hd']
    exact hlt d (by omega)
  intro k hk
  have h1 := den_convergent_ratCast_eq_continuant q k (by omega)
  have h2 := den_convergent_ratCast_eq_continuant q (k + 1) (by omega)
  have hpos : ∀ x ∈ (regularCF q).tail, 0 < x := (isRegularCF_regularCF q).2.1
  rcases k with _ | k
  · have htake1 : (regularCF q).tail.take 1 = [(regularCF q).tail.head hne] := by
      rw [List.head_eq_getElem hne]
      simpa using List.take_succ_eq_append_getElem hk
    rw [List.take_zero, continuant_nil] at h1
    rw [htake1, continuant_singleton] at h2
    omega
  · have htake_succ : (regularCF q).tail.take (k + 2) =
        (regularCF q).tail.take (k + 1) ++ [(regularCF q).tail[k + 1]'hk] :=
      List.take_succ_eq_append_getElem hk
    have htake_k1 : (regularCF q).tail.take (k + 1) =
        (regularCF q).tail.take k ++ [(regularCF q).tail[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake_succ, htake_k1, List.append_assoc, List.singleton_append, continuant_concat_two,
      ← htake_k1] at h2
    have hck_pos : 0 < continuant ((regularCF q).tail.take k) :=
      continuant_pos (fun x hx ↦ hpos x (List.mem_of_mem_take hx))
    have hck1_pos : 0 < continuant ((regularCF q).tail.take (k + 1)) :=
      continuant_pos (fun x hx ↦ hpos x (List.mem_of_mem_take hx))
    have hpk1_pos : 0 < (regularCF q).tail[k + 1]'hk := hpos _ (List.getElem_mem hk)
    nlinarith

private lemma den_convergent_ratCast_stable (q : ℚ) {k : ℕ}
    (hk : (regularCF q).tail.length ≤ k) :
    ((q : ℝ).convergent k).den = ((q : ℝ).convergent (regularCF q).tail.length).den := by
  have ht : (GenContFract.of (q : ℝ)).TerminatedAt (regularCF q).tail.length :=
    (of_ratCast_terminatedAt_iff q _).mpr le_rfl
  have hstab := dens_stable_of_terminated hk ht
  rw [← Real.den_convergent, ← Real.den_convergent] at hstab
  exact_mod_cast hstab

private lemma isBestApproxDen_ratCast_iff {q : ℚ} (d : ℕ) :
    IsBestApproxDen (q : ℝ) d ↔
      ∃ k : Fin ((regularCF q).tail.length + 1), d = ((q : ℝ).convergent k.1).den := by
  rw [isBestApproxDen_iff_exists_eq_den_convergent]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k ≤ (regularCF q).tail.length
    · exact ⟨⟨k, by omega⟩, rfl⟩
    · exact ⟨⟨(regularCF q).tail.length, by omega⟩, den_convergent_ratCast_stable q (by omega)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, rfl⟩

private lemma ncard_isBestApproxDen_ratCast {q : ℚ}
    (hne : (regularCF q).tail ≠ []) (hhead : 2 ≤ (regularCF q).tail.head hne) :
    {d : ℕ | IsBestApproxDen (q : ℝ) d}.ncard = (regularCF q).tail.length + 1 := by
  let f : Fin ((regularCF q).tail.length + 1) → ℕ := fun k ↦ ((q : ℝ).convergent k.1).den
  have hset : {d : ℕ | IsBestApproxDen (q : ℝ) d} = Set.range f := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_range, f, isBestApproxDen_ratCast_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  rw [hset, Set.ncard_range_of_injective (den_convergent_ratCast_strictMono hne hhead).injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### 3. Regular CF of an Irrational's Convergent -/

private noncomputable def cfPrefix (α : ℝ) (m : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin m ↦ (cfPartQuotNat α (i.1 + 1) : ℤ))

private lemma cfPrefix_length (α : ℝ) (m : ℕ) : (cfPrefix α m).length = m := by
  simp [cfPrefix]

private lemma cfPrefix_take (α : ℝ) {k m : ℕ} (hkm : k ≤ m) :
    (cfPrefix α m).take k = cfPrefix α k := by
  apply List.ext_getElem
  · simp [cfPrefix, hkm]
  · intro i h1 h2
    simp [cfPrefix]

private lemma cfPrefix_succ (α : ℝ) (k : ℕ) :
    cfPrefix α (k + 1) = cfPrefix α k ++ [(cfPartQuotNat α (k + 1) : ℤ)] := by
  apply List.ext_getElem
  · simp [cfPrefix]
  · intro i h1 h2
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [cfPrefix]; omega)]
      simp only [cfPrefix, List.getElem_ofFn]
    · have hi : i = k := by simp [cfPrefix] at h1; omega
      subst hi
      rw [List.getElem_append_right (by simp [cfPrefix])]
      simp only [cfPrefix, List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]

private lemma continuant_cfPrefix_eq_convDen (α : ℝ) (k : ℕ) :
    continuant (cfPrefix α k) = (convDen α k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [cfPrefix]
    · simp [cfPrefix]
    · rw [cfPrefix_succ, cfPrefix_succ, List.append_assoc, List.singleton_append,
        continuant_concat_two, ← cfPrefix_succ, ih (k + 1) (by omega), ih k (by omega),
        convDen_add_two]
      push_cast; ring

private lemma continuant_zero_cons_cfPrefix_eq_num {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    continuant (0 :: cfPrefix α k) = (α.convergent k).num := by
  have hfl : ⌊α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hα0.le, hα1⟩
  suffices h : ((continuant (0 :: cfPrefix α k) : ℤ) : ℝ) = (GenContFract.of α).nums k by
    rw [← Real.num_convergent] at h
    exact_mod_cast h
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [cfPrefix, of_h_eq_floor, hfl]
    · rw [first_num_eq (genContFract_of_s_get? hα 0), of_h_eq_floor, hfl]
      simp [cfPrefix]
    · rw [nums_recurrence (genContFract_of_s_get? hα (k + 1))
        (ih k (by omega)).symm (ih (k + 1) (by omega)).symm, one_mul,
        cfPrefix_succ, cfPrefix_succ, ← List.cons_append, ← List.cons_append,
        List.append_assoc, List.singleton_append, continuant_concat_two, List.cons_append,
        ← cfPrefix_succ]
      have hcast : ((cfPartQuotNat α (k + 2) : ℕ) : ℝ) = (cfPartQuot α (k + 2) : ℝ) := by
        rw [cfPartQuotNat_def, ← Int.cast_natCast,
          Int.toNat_of_nonneg (by linarith [one_le_cfPartQuot_succ hα (k + 1)])]
      push_cast
      rw [hcast]
      ring

private lemma two_le_cfPartQuotNat_one {α : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    2 ≤ cfPartQuotNat α 1 := by
  have hfr : Int.fract α = α := Int.fract_eq_self.mpr ⟨hα0.le, by linarith⟩
  have hinv : (2 : ℝ) < α⁻¹ := by
    rw [lt_inv_comm₀ zero_lt_two hα0]; norm_num at hα_half ⊢; exact hα_half
  have hfl : (2 : ℤ) ≤ ⌊α⁻¹⌋ := Int.le_floor.mpr (by norm_num; linarith)
  rw [cfPartQuotNat_def, cfPartQuot_def, cfIter_succ, cfIter_zero, hfr]
  omega

private lemma convDen_strictMono {α : ℝ} (hα : Irrational α) (hα0 : 0 < α)
    (hα_half : α < 1 / 2) : StrictMono (convDen α) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases k with _ | k
  · change convDen α 0 < convDen α 1
    rw [convDen_zero, convDen_one]
    have := two_le_cfPartQuotNat_one hα0 hα_half; omega
  · rw [convDen_add_two]
    have h1 := one_le_cfPartQuotNat_succ hα (k + 1)
    have h2 := one_le_convDen hα k
    have h3 := one_le_convDen hα (k + 1)
    nlinarith

/-! ### 4. Main Three-Domain Theorems: Van der Poorten–Shallit Folding Dichotomy -/

/-- The `b`-folded van der Poorten–Shallit rational built from the `m`-th convergent of `α`:
`((b * p_m(α) * q_m(α) + (-1)^m) / (b * q_m(α)^2)) ∈ ℚ`. -/
noncomputable def foldedConvergent (α : ℝ) (m b : ℕ) : ℚ :=
  ((b : ℤ) * (α.convergent m).num * (convDen α m : ℤ) + (-1 : ℤ) ^ m : ℚ) /
    ((b * (convDen α m) ^ 2 : ℕ) : ℚ)

private lemma regularCF_foldedConvergent_of_two_le {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) {m b : ℕ} (hm : 2 ≤ m)
    (hm_quot : 2 ≤ cfPartQuotNat α m) (hb : 2 ≤ b) :
    regularCF (foldedConvergent α m b) =
      0 :: (cfPrefix α m ++ [(b : ℤ) - 1, 1, (cfPartQuotNat α m : ℤ) - 1] ++
        (cfPrefix α m).dropLast.reverse) := by
  set l := cfPrefix α m
  have hl_len : 2 ≤ l.length := by simpa [l, cfPrefix_length] using hm
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    simp only [l, cfPrefix, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact_mod_cast one_le_cfPartQuotNat_succ hα i.1
  have hhead : 2 ≤ l.head hne := by
    have h0 : 0 < l.length := by omega
    rw [List.head_eq_getElem hne]
    simp only [l, cfPrefix, List.getElem_ofFn, zero_add]
    exact_mod_cast two_le_cfPartQuotNat_one hα0 hα_half
  have hlast_eq : l.getLast hne = (cfPartQuotNat α m : ℤ) := by
    rw [List.getLast_eq_getElem]
    simp only [l, cfPrefix, List.length_ofFn, List.getElem_ofFn]
    congr 2; omega
  have hlast : 2 ≤ l.getLast hne := by rw [hlast_eq]; exact_mod_cast hm_quot
  obtain ⟨_, _, _, hrc⟩ := regularCF_fold_of_two_le hl_len hpos hhead hlast hb
  have hq : (continuant l).toNat = convDen α m := by
    rw [continuant_cfPrefix_eq_convDen, Int.toNat_natCast]
  have ha_nonneg : 0 ≤ (α.convergent m).num := by
    have h1 : 0 < continuant (0 :: l) := by
      cases hl : l with
      | nil => exact absurd hl hne
      | cons c u =>
        rw [continuant_cons_cons, zero_mul, zero_add]
        exact continuant_pos (fun x hx ↦ hpos x (hl ▸ List.mem_cons_of_mem c hx))
    rw [continuant_zero_cons_cfPrefix_eq_num hα hα0 (by linarith)] at h1
    exact h1.le
  have ha : ((continuant (0 :: l)).toNat : ℤ) = (α.convergent m).num := by
    rw [continuant_zero_cons_cfPrefix_eq_num hα hα0 (by linarith), Int.toNat_of_nonneg ha_nonneg]
  have hnum_nonneg : 0 ≤ (b : ℤ) * (α.convergent m).num * (convDen α m : ℤ) + (-1 : ℤ) ^ m := by
    have ha_pos : 1 ≤ (α.convergent m).num := by
      have h1 : 0 < continuant (0 :: l) := by
        cases hl : l with
        | nil => exact absurd hl hne
        | cons c u =>
          rw [continuant_cons_cons, zero_mul, zero_add]
          exact continuant_pos (fun x hx ↦ hpos x (hl ▸ List.mem_cons_of_mem c hx))
      rw [continuant_zero_cons_cfPrefix_eq_num hα hα0 (by linarith)] at h1
      omega
    have hq_pos : (1 : ℤ) ≤ convDen α m := by exact_mod_cast one_le_convDen hα m
    have hpow : (-1 : ℤ) ≤ (-1 : ℤ) ^ m := by
      rcases neg_one_pow_eq_or ℤ m with hp | hp <;> omega
    have hbZ : (2 : ℤ) ≤ b := by exact_mod_cast hb
    have hba : (2 : ℤ) ≤ (b : ℤ) * (α.convergent m).num := by nlinarith
    nlinarith
  have harg : (((Int.toNat ((b : ℤ) * ((continuant (0 :: l)).toNat : ℤ) *
      ((continuant l).toNat : ℤ) + (-1 : ℤ) ^ l.length) : ℕ) : ℚ) /
      ((b * (continuant l).toNat ^ 2 : ℕ) : ℚ)) = foldedConvergent α m b := by
    rw [hq, ha, cfPrefix_length, foldedConvergent]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
  rw [harg, hlast_eq] at hrc
  exact hrc

private lemma regularCF_foldedConvergent_one {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) {m : ℕ} (hm : 2 ≤ m)
    (hm_quot : 2 ≤ cfPartQuotNat α m) :
    regularCF (foldedConvergent α m 1) =
      0 :: ((cfPrefix α m).dropLast ++
        [(cfPartQuotNat α m : ℤ) + 1, (cfPartQuotNat α m : ℤ) - 1] ++
        (cfPrefix α m).dropLast.reverse) := by
  set l := cfPrefix α m
  have hl_len : 2 ≤ l.length := by simpa [l, cfPrefix_length] using hm
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    simp only [l, cfPrefix, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact_mod_cast one_le_cfPartQuotNat_succ hα i.1
  have hhead : 2 ≤ l.head hne := by
    rw [List.head_eq_getElem hne]
    simp only [l, cfPrefix, List.getElem_ofFn, zero_add]
    exact_mod_cast two_le_cfPartQuotNat_one hα0 hα_half
  have hlast_eq : l.getLast hne = (cfPartQuotNat α m : ℤ) := by
    rw [List.getLast_eq_getElem]
    simp only [l, cfPrefix, List.length_ofFn, List.getElem_ofFn]
    congr 2; omega
  have hlast : 2 ≤ l.getLast hne := by rw [hlast_eq]; exact_mod_cast hm_quot
  obtain ⟨_, _, _, hrc⟩ := regularCF_fold_one hl_len hpos hhead hlast
  have hq : (continuant l).toNat = convDen α m := by
    rw [continuant_cfPrefix_eq_convDen, Int.toNat_natCast]
  have ha_pos : 1 ≤ (α.convergent m).num := by
    have h1 : 0 < continuant (0 :: l) := by
      cases hl : l with
      | nil => exact absurd hl hne
      | cons c u =>
        rw [continuant_cons_cons, zero_mul, zero_add]
        exact continuant_pos (fun x hx ↦ hpos x (hl ▸ List.mem_cons_of_mem c hx))
    rw [continuant_zero_cons_cfPrefix_eq_num hα hα0 (by linarith)] at h1
    omega
  have ha : ((continuant (0 :: l)).toNat : ℤ) = (α.convergent m).num := by
    rw [continuant_zero_cons_cfPrefix_eq_num hα hα0 (by linarith),
      Int.toNat_of_nonneg (by omega)]
  have hnum_nonneg : 0 ≤ (α.convergent m).num * (convDen α m : ℤ) + (-1 : ℤ) ^ m := by
    have hq_pos : (1 : ℤ) ≤ convDen α m := by exact_mod_cast one_le_convDen hα m
    have hpow : (-1 : ℤ) ≤ (-1 : ℤ) ^ m := by
      rcases neg_one_pow_eq_or ℤ m with hp | hp <;> omega
    nlinarith
  have harg : (((Int.toNat (((continuant (0 :: l)).toNat : ℤ) * ((continuant l).toNat : ℤ) +
      (-1 : ℤ) ^ l.length) : ℕ) : ℚ) / (((continuant l).toNat ^ 2 : ℕ) : ℚ)) =
      foldedConvergent α m 1 := by
    rw [hq, ha, cfPrefix_length, foldedConvergent]
    simp only [Nat.cast_one, one_mul]
    congr 1
    rw [Int.cast_one, one_mul]
    exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
  rw [harg, hlast_eq] at hrc
  exact hrc

/-- **Main Theorem (Regime I: `b ≥ 2`) — Folding Spectrum Preservation, Ostrowski-Linear Jump, and
Exact Cardinality.**
For irrational `α ∈ (0, 1/2)`, level `m ≥ 2` with `2 ≤ cfPartQuotNat α m`, and folding multiplier
`b ≥ 2`, the van der Poorten–Shallit folded rational `r = foldedConvergent α m b` satisfies:
1. Best approximation denominators `d ≤ q_m(α)` of `r` coincide identically with those of `α`.
2. `(p_m(α), q_m(α))` is a best approximation of the second kind to `r`.
3. The immediate next best approximation denominator of `r` after `q_m(α)` is exactly
   `(b - 1) * q_m(α) + q_{m-1}(α)` (which equals `ostrowskiThreshold α m` when `b = 2`).
4. The set of all best approximation denominators of `r` has exact cardinality `2 * m + 3`. -/
theorem foldedConvergent_bestApproxDen_of_two_le {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) {m b : ℕ} (hm : 2 ≤ m)
    (hm_quot : 2 ≤ cfPartQuotNat α m) (hb : 2 ≤ b) :
    let r : ℝ := (foldedConvergent α m b : ℝ)
    (∀ d ≤ convDen α m, IsBestApproxDen r d ↔ IsBestApproxDen α d) ∧
    IsBestApproxSecondKind r (α.convergent m).num (convDen α m) ∧
    IsBestApproxDen r ((b - 1) * convDen α m + convDenPred α m) ∧
    (∀ d, convDen α m < d → d < (b - 1) * convDen α m + convDenPred α m →
      ¬ IsBestApproxDen r d) ∧
    {d : ℕ | IsBestApproxDen r d}.ncard = 2 * m + 3 := by
  set q : ℚ := foldedConvergent α m b
  have hrc := regularCF_foldedConvergent_of_two_le hα hα0 hα_half hm hm_quot hb
  have htail : (regularCF q).tail =
      cfPrefix α m ++ [(b : ℤ) - 1, 1, (cfPartQuotNat α m : ℤ) - 1] ++
        (cfPrefix α m).dropLast.reverse := by
    rw [hrc]; rfl
  have hlen : (regularCF q).tail.length = 2 * m + 2 := by
    rw [htail]; simp [cfPrefix_length, List.length_dropLast]; omega
  have hne : (regularCF q).tail ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  have hhead : 2 ≤ (regularCF q).tail.head hne := by
    have hpref_ne : cfPrefix α m ≠ [] := by
      intro h; have := congrArg List.length h; simp [cfPrefix_length] at this; omega
    have hhead_eq : (regularCF q).tail.head hne = (cfPrefix α m).head hpref_ne := by
      rw [← Option.some_inj, ← List.head?_eq_some_head hne, ← List.head?_eq_some_head hpref_ne,
        htail, List.append_assoc, List.head?_append_of_ne_nil _ hpref_ne]
    rw [hhead_eq, List.head_eq_getElem hpref_ne]
    simp only [cfPrefix, List.getElem_ofFn, zero_add]
    exact_mod_cast two_le_cfPartQuotNat_one hα0 hα_half
  have hmono_q := den_convergent_ratCast_strictMono hne hhead
  have hmono_α := convDen_strictMono hα hα0 hα_half
  have hden_prefix : ∀ k ≤ m, ((q : ℝ).convergent k).den = convDen α k := by
    intro k hk
    have htake : (regularCF q).tail.take k = cfPrefix α k := by
      rw [htail, List.append_assoc, List.take_append_of_le_length (by rw [cfPrefix_length]; exact hk),
        cfPrefix_take α hk]
    have h1 := den_convergent_ratCast_eq_continuant q k (by omega)
    rw [htake, continuant_cfPrefix_eq_convDen] at h1
    exact_mod_cast h1
  have hden_succ : ((q : ℝ).convergent (m + 1)).den =
      (b - 1) * convDen α m + convDenPred α m := by
    have htake : (regularCF q).tail.take (m + 1) = cfPrefix α m ++ [(b : ℤ) - 1] := by
      rw [htail, List.append_assoc, List.take_append, cfPrefix_length,
        List.take_of_length_le (by rw [cfPrefix_length]; omega)]
      have hsub : m + 1 - m = 1 := by omega
      rw [hsub]; simp
    have h1 := den_convergent_ratCast_eq_continuant q (m + 1) (by omega)
    rw [htake] at h1
    have hpm : cfPrefix α m = cfPrefix α (m - 1) ++ [(cfPartQuotNat α m : ℤ)] := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h := cfPrefix_succ α (m - 1)
      rwa [← hm1] at h
    rw [hpm, List.append_assoc, List.singleton_append, continuant_concat_two, ← hpm,
      continuant_cfPrefix_eq_convDen, continuant_cfPrefix_eq_convDen] at h1
    have hpred : convDen α (m - 1) = convDenPred α m := by
      cases m with | zero => omega | succ m' => rfl
    rw [hpred] at h1
    have hbm1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    rw [← hbm1, mul_comm] at h1
    exact_mod_cast h1
  have hfl0 : ⌊q⌋ = 0 := by
    have hh := of_h_eq_regularCF_head q
    rw [of_h_eq_floor] at hh
    have hhead0 : (regularCF q).head (regularCF_ne_nil q) = 0 := by
      rw [← Option.some_inj, ← List.head?_eq_some_head (regularCF_ne_nil q), hrc]; rfl
    rw [hhead0] at hh
    exact_mod_cast hh
  have hnum_m : ((q : ℝ).convergent m).num = (α.convergent m).num := by
    have htake : (regularCF q).tail.take m = cfPrefix α m := by
      rw [htail, List.append_assoc, List.take_append_of_le_length (by rw [cfPrefix_length]),
        cfPrefix_take α le_rfl]
    rw [num_convergent_ratCast_eq_continuant q hfl0 m (by omega), htake,
      continuant_zero_cons_cfPrefix_eq_num hα hα0 (by linarith)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [isBestApproxDen_ratCast_iff, isBestApproxDen_iff_exists_eq_den_convergent]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      dsimp only at hd ⊢
      by_cases hkm : k ≤ m
      · exact ⟨k, by rw [hden_prefix k hkm, den_convergent_eq_convDen hα]⟩
      · have hlt : ((q : ℝ).convergent m).den < ((q : ℝ).convergent k).den :=
          hmono_q (show (⟨m, by omega⟩ : Fin _) < ⟨k, hk⟩ by change m < k; omega)
        rw [hden_prefix m le_rfl] at hlt
        omega
    · rintro ⟨k, rfl⟩
      rw [den_convergent_eq_convDen hα] at hd ⊢
      have hkm : k ≤ m := by
        by_contra hgt
        have := hmono_α (show m < k by omega)
        omega
      exact ⟨⟨k, by omega⟩, (hden_prefix k hkm).symm⟩
  · have ht_not : ¬ (GenContFract.of (q : ℝ)).TerminatedAt (m - 1) := by
      rw [of_ratCast_terminatedAt_iff, hlen]; omega
    have hsk := isBestApproxSecondKind_convergent_of_one_le (ξ := (q : ℝ)) (k := m)
      (by omega) ht_not
    rw [hnum_m, hden_prefix m le_rfl] at hsk
    exact hsk
  · rw [← hden_succ]
    exact isBestApproxDen_den_convergent (q : ℝ) (m + 1)
  · intro d hd_lo hd_hi hden
    obtain ⟨⟨k, hk⟩, rfl⟩ := (isBestApproxDen_ratCast_iff d).mp hden
    dsimp only at hd_lo hd_hi
    by_cases hkm : k ≤ m
    · have hle : ((q : ℝ).convergent k).den ≤ ((q : ℝ).convergent m).den :=
        hmono_q.monotone (show (⟨k, hk⟩ : Fin _) ≤ ⟨m, by omega⟩ by change k ≤ m; omega)
      rw [hden_prefix m le_rfl] at hle
      omega
    · have hle : ((q : ℝ).convergent (m + 1)).den ≤ ((q : ℝ).convergent k).den :=
        hmono_q.monotone (show (⟨m + 1, by omega⟩ : Fin _) ≤ ⟨k, hk⟩ by change m + 1 ≤ k; omega)
      rw [hden_succ] at hle
      omega
  · rw [ncard_isBestApproxDen_ratCast hne hhead, hlen]

/-- **Ostrowski Specialization at `b = 2`**: when folding with multiplier `b = 2`, the immediate
successor best approximation denominator after `q_m(α)` is identically the `m`-th Ostrowski
threshold `ostrowskiThreshold α m`, and for every `2 ≤ b ≤ cfPartQuotNat α (m + 1) + 1`, the
successor denominator `(b - 1) * q_m(α) + q_{m-1}(α)` has Ostrowski representation
`IsOstrowskiRep α _ m (b - 1) 0`. -/
theorem foldedConvergent_next_isOstrowskiRep {α : ℝ} (hα : Irrational α)
    {m b : ℕ} (hb2 : 2 ≤ b) (hb_le : b - 1 ≤ cfPartQuotNat α (m + 1)) :
    IsOstrowskiRep α ((b - 1) * convDen α m + convDenPred α m) m (b - 1) 0 :=
  ⟨by omega, by omega, hb_le, one_le_convDen hα m⟩

/-- **Main Theorem (Regime II: `b = 1`) — Critical Collapse and Sharpness.**
At folding multiplier `b = 1`, `q_m(α)` is eliminated from the best approximation denominator
spectrum of `r = foldedConvergent α m 1`:
1. Best approximation denominators `d < q_m(α)` of `r` coincide identically with those of `α`.
2. `q_m(α)` is NOT a best approximation denominator of `r`.
3. The spectrum jumps directly from `q_{m-1}(α)` to `ostrowskiThreshold α m` with no intermediate
   best approximation denominators.
4. The total number of best approximation denominators drops by 2 to `2 * m + 1`. -/
theorem foldedConvergent_bestApproxDen_one {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) {m : ℕ} (hm : 2 ≤ m)
    (hm_quot : 2 ≤ cfPartQuotNat α m) :
    let r : ℝ := (foldedConvergent α m 1 : ℝ)
    (∀ d < convDen α m, IsBestApproxDen r d ↔ IsBestApproxDen α d) ∧
    ¬ IsBestApproxDen r (convDen α m) ∧
    IsBestApproxDen r (ostrowskiThreshold α m) ∧
    (∀ d, convDenPred α m < d → d < ostrowskiThreshold α m → ¬ IsBestApproxDen r d) ∧
    {d : ℕ | IsBestApproxDen r d}.ncard = 2 * m + 1 := by
  set q : ℚ := foldedConvergent α m 1
  have hrc := regularCF_foldedConvergent_one hα hα0 hα_half hm hm_quot
  have hdl : (cfPrefix α m).dropLast = cfPrefix α (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1, cfPrefix_succ]
    simp [List.dropLast_append_of_ne_nil]
  have htail : (regularCF q).tail =
      cfPrefix α (m - 1) ++ [(cfPartQuotNat α m : ℤ) + 1, (cfPartQuotNat α m : ℤ) - 1] ++
        (cfPrefix α (m - 1)).reverse := by
    rw [hrc, hdl]; rfl
  have hlen : (regularCF q).tail.length = 2 * m := by
    rw [htail]; simp [cfPrefix_length]; omega
  have hne : (regularCF q).tail ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  have hhead : 2 ≤ (regularCF q).tail.head hne := by
    have hpref_ne : cfPrefix α (m - 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [cfPrefix_length] at this; omega
    have hhead_eq : (regularCF q).tail.head hne = (cfPrefix α (m - 1)).head hpref_ne := by
      rw [← Option.some_inj, ← List.head?_eq_some_head hne, ← List.head?_eq_some_head hpref_ne,
        htail, List.append_assoc, List.head?_append_of_ne_nil _ hpref_ne]
    rw [hhead_eq, List.head_eq_getElem hpref_ne]
    simp only [cfPrefix, List.getElem_ofFn, zero_add]
    exact_mod_cast two_le_cfPartQuotNat_one hα0 hα_half
  have hmono_q := den_convergent_ratCast_strictMono hne hhead
  have hmono_α := convDen_strictMono hα hα0 hα_half
  have hden_prefix : ∀ k ≤ m - 1, ((q : ℝ).convergent k).den = convDen α k := by
    intro k hk
    have htake : (regularCF q).tail.take k = cfPrefix α k := by
      rw [htail, List.append_assoc,
        List.take_append_of_le_length (by rw [cfPrefix_length]; exact hk), cfPrefix_take α hk]
    have h1 := den_convergent_ratCast_eq_continuant q k (by omega)
    rw [htake, continuant_cfPrefix_eq_convDen] at h1
    exact_mod_cast h1
  have hden_m : ((q : ℝ).convergent m).den = ostrowskiThreshold α m := by
    have htake : (regularCF q).tail.take m =
        cfPrefix α (m - 1) ++ [(cfPartQuotNat α m : ℤ) + 1] := by
      rw [htail, List.append_assoc, List.take_append, cfPrefix_length,
        List.take_of_length_le (by rw [cfPrefix_length]; omega)]
      have hsub : m - (m - 1) = 1 := by omega
      rw [hsub]; simp
    have h1 := den_convergent_ratCast_eq_continuant q m (by omega)
    rw [htake] at h1
    have hpm1 : cfPrefix α (m - 1) = cfPrefix α (m - 2) ++ [(cfPartQuotNat α (m - 1) : ℤ)] := by
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      have h := cfPrefix_succ α (m - 2)
      rwa [← hm2] at h
    rw [hpm1, List.append_assoc, List.singleton_append, continuant_concat_two, ← hpm1,
      continuant_cfPrefix_eq_convDen, continuant_cfPrefix_eq_convDen] at h1
    have hm_eq : m = (m - 2) + 2 := by omega
    have hm1_eq : m - 1 = (m - 2) + 1 := by omega
    have hrec : convDen α m =
        cfPartQuotNat α m * convDen α (m - 1) + convDen α (m - 2) := by
      conv_lhs => rw [hm_eq, convDen_add_two]
      rw [← hm_eq, ← hm1_eq]
    have hpred : convDen α (m - 1) = convDenPred α m := by
      cases m with | zero => omega | succ m' => rfl
    rw [ostrowskiThreshold_def, ← hpred]
    have hZ : (((q : ℝ).convergent m).den : ℤ) = ((convDen α m + convDen α (m - 1) : ℕ) : ℤ) := by
      rw [h1, hrec]; push_cast; ring
    exact_mod_cast hZ
  have hpred_eq : convDen α (m - 1) = convDenPred α m := by
    cases m with | zero => omega | succ m' => rfl
  have hpred_lt_qm : convDenPred α m < convDen α m := by
    rw [← hpred_eq]; exact hmono_α (by omega)
  have hqm_lt_S : convDen α m < ostrowskiThreshold α m := by
    rw [ostrowskiThreshold_def, ← hpred_eq]
    have := one_le_convDen hα (m - 1); omega
  have hno_between : ∀ d, convDenPred α m < d → d < ostrowskiThreshold α m →
      ¬ IsBestApproxDen (q : ℝ) d := by
    intro d hd_lo hd_hi hden
    obtain ⟨⟨k, hk⟩, rfl⟩ := (isBestApproxDen_ratCast_iff d).mp hden
    dsimp only at hd_lo hd_hi
    by_cases hkm : k ≤ m - 1
    · have hle : ((q : ℝ).convergent k).den ≤ ((q : ℝ).convergent (m - 1)).den :=
        hmono_q.monotone (show (⟨k, hk⟩ : Fin _) ≤ ⟨m - 1, by omega⟩ by change k ≤ m - 1; omega)
      rw [hden_prefix (m - 1) le_rfl, hpred_eq] at hle
      omega
    · have hle : ((q : ℝ).convergent m).den ≤ ((q : ℝ).convergent k).den :=
        hmono_q.monotone (show (⟨m, by omega⟩ : Fin _) ≤ ⟨k, hk⟩ by change m ≤ k; omega)
      rw [hden_m] at hle
      omega
  refine ⟨?_, hno_between (convDen α m) hpred_lt_qm hqm_lt_S, ?_, hno_between, ?_⟩
  · intro d hd
    rw [isBestApproxDen_ratCast_iff, isBestApproxDen_iff_exists_eq_den_convergent]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      dsimp only at hd ⊢
      by_cases hkm : k ≤ m - 1
      · exact ⟨k, by rw [hden_prefix k hkm, den_convergent_eq_convDen hα]⟩
      · have hle : ((q : ℝ).convergent m).den ≤ ((q : ℝ).convergent k).den :=
          hmono_q.monotone (show (⟨m, by omega⟩ : Fin _) ≤ ⟨k, hk⟩ by change m ≤ k; omega)
        rw [hden_m] at hle
        omega
    · rintro ⟨k, rfl⟩
      rw [den_convergent_eq_convDen hα] at hd ⊢
      have hkm : k ≤ m - 1 := by
        by_contra hgt
        have hle := hmono_α.monotone (show m ≤ k by omega)
        omega
      exact ⟨⟨k, by omega⟩, (hden_prefix k hkm).symm⟩
  · rw [← hden_m]
    exact isBestApproxDen_den_convergent (q : ℝ) m
  · rw [ncard_isBestApproxDen_ratCast hne hhead, hlen]

/-! ### 5. Non-Degenerate Concrete Witnesses on `α = √2 - 1` -/

private lemma sqrt_two_sub_one_irrational : Irrational (√2 - 1) :=
  irrational_sqrt_two.sub_intCast 1

private lemma sqrt_two_sub_one_pos : (0 : ℝ) < √2 - 1 := by
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma sqrt_two_sub_one_lt_half : √2 - 1 < 1 / 2 := by
  have h2 : √2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

private lemma cfIter_sqrt_two_sub_one_succ (k : ℕ) :
    cfIter (√2 - 1) (k + 1) = √2 + 1 := by
  have hinv : (√2 - 1)⁻¹ = √2 + 1 := by
    have hne : √2 - 1 ≠ 0 := sqrt_two_sub_one_pos.ne'
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hfl : ⌊√2 + 1⌋ = 2 := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) < √2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      norm_num; linarith
    · have h2 : √2 < 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      norm_num; linarith
  have hfr_add : Int.fract (√2 + 1) = √2 - 1 := by
    rw [Int.fract, hfl]; norm_num; ring
  induction k with
  | zero =>
    rw [cfIter_succ, cfIter_zero,
      Int.fract_eq_self.mpr ⟨sqrt_two_sub_one_pos.le, by linarith [sqrt_two_sub_one_lt_half]⟩,
      hinv]
  | succ k ih =>
    rw [cfIter_succ, ih, hfr_add, hinv]

private lemma cfPartQuotNat_sqrt_two_sub_one_succ (k : ℕ) :
    cfPartQuotNat (√2 - 1) (k + 1) = 2 := by
  have hfl : ⌊√2 + 1⌋ = 2 := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) < √2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      norm_num; linarith
    · have h2 : √2 < 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      norm_num; linarith
  rw [cfPartQuotNat_def, cfPartQuot_def, cfIter_sqrt_two_sub_one_succ, hfl]
  rfl

private lemma convDen_sqrt_two_sub_one_two : convDen (√2 - 1) 2 = 5 := by
  rw [convDen_add_two, convDen_one, convDen_zero,
    cfPartQuotNat_sqrt_two_sub_one_succ 1, cfPartQuotNat_sqrt_two_sub_one_succ 0]

private lemma ostrowskiThreshold_sqrt_two_sub_one_two :
    ostrowskiThreshold (√2 - 1) 2 = 7 := by
  rw [ostrowskiThreshold_def, convDen_sqrt_two_sub_one_two, convDenPred_succ, convDen_one,
    cfPartQuotNat_sqrt_two_sub_one_succ 0]

/-- **Concrete Witness 1 (Regime I vs Regime II Dichotomy on `α = √2 - 1`, `m = 2`)**:
At `m = 2`, `q_2(√2 - 1) = 5` and `ostrowskiThreshold (√2 - 1) 2 = 7`.
- Folding with `b = 2` (`21/50`) preserves `5` as a best approximation denominator, has `7` as its
  immediate successor, and has exactly `7 = 2*2 + 3` best approximation denominators.
- Folding with `b = 1` (`11/25`) eliminates `5`, jumps directly to `7`, and has exactly
  `5 = 2*2 + 1` best approximation denominators. -/
example :
    IsBestApproxDen (foldedConvergent (√2 - 1) 2 2 : ℝ) 5 ∧
    IsBestApproxDen (foldedConvergent (√2 - 1) 2 2 : ℝ) 7 ∧
    {d : ℕ | IsBestApproxDen (foldedConvergent (√2 - 1) 2 2 : ℝ) d}.ncard = 7 ∧
    ¬ IsBestApproxDen (foldedConvergent (√2 - 1) 2 1 : ℝ) 5 ∧
    IsBestApproxDen (foldedConvergent (√2 - 1) 2 1 : ℝ) 7 ∧
    {d : ℕ | IsBestApproxDen (foldedConvergent (√2 - 1) 2 1 : ℝ) d}.ncard = 5 := by
  have h2 := foldedConvergent_bestApproxDen_of_two_le sqrt_two_sub_one_irrational
    sqrt_two_sub_one_pos sqrt_two_sub_one_lt_half (m := 2) (b := 2) le_rfl
    (by rw [cfPartQuotNat_sqrt_two_sub_one_succ 1]) le_rfl
  have h1 := foldedConvergent_bestApproxDen_one sqrt_two_sub_one_irrational
    sqrt_two_sub_one_pos sqrt_two_sub_one_lt_half (m := 2) le_rfl
    (by rw [cfPartQuotNat_sqrt_two_sub_one_succ 1])
  have hq5 : IsBestApproxDen (√2 - 1) 5 := by
    rw [← convDen_sqrt_two_sub_one_two, ← den_convergent_eq_convDen sqrt_two_sub_one_irrational]
    exact isBestApproxDen_den_convergent (√2 - 1) 2
  have h5_in : IsBestApproxDen (foldedConvergent (√2 - 1) 2 2 : ℝ) 5 :=
    (h2.1 5 (by rw [convDen_sqrt_two_sub_one_two])).mpr hq5
  have h7_in2 : IsBestApproxDen (foldedConvergent (√2 - 1) 2 2 : ℝ) 7 := by
    have h7eq : (2 - 1) * convDen (√2 - 1) 2 + convDenPred (√2 - 1) 2 = 7 := by
      rw [convDen_sqrt_two_sub_one_two, convDenPred_succ, convDen_one,
        cfPartQuotNat_sqrt_two_sub_one_succ 0]
    exact h7eq ▸ h2.2.2.1
  refine ⟨h5_in, h7_in2, h2.2.2.2.2, ?_, ?_, h1.2.2.2.2⟩
  · exact convDen_sqrt_two_sub_one_two ▸ h1.2.1
  · exact ostrowskiThreshold_sqrt_two_sub_one_two ▸ h1.2.2.1

/-- **Concrete Witness 2 (Ostrowski Characterization & Sharpness at `n = 1`)**:
For `α = √2 - 1`, `n = 5` is a best approximation denominator with maximal Ostrowski multiplier
and zero remainder, whereas `n = 1` is a best approximation denominator whose Ostrowski multiplier
`1` is strictly less than `a_1(√2 - 1) = 2` (confirming sharpness of `2 ≤ n`). -/
example :
    (ostrowskiMul (√2 - 1) 5 = cfPartQuotNat (√2 - 1) (ostrowskiLevel (√2 - 1) 5 + 1) ∧
      ostrowskiRem (√2 - 1) 5 = 0) ∧
    IsBestApproxDen (√2 - 1) 1 ∧
    ostrowskiMul (√2 - 1) 1 ≠ cfPartQuotNat (√2 - 1) (ostrowskiLevel (√2 - 1) 1 + 1) := by
  have hq5 : IsBestApproxDen (√2 - 1) 5 := by
    rw [← convDen_sqrt_two_sub_one_two, ← den_convergent_eq_convDen sqrt_two_sub_one_irrational]
    exact isBestApproxDen_den_convergent (√2 - 1) 2
  have h5 := (isBestApproxDen_iff_ostrowski_of_two_le sqrt_two_sub_one_irrational
    (by omega : 2 ≤ 5)).mp hq5
  have hrep1 : IsOstrowskiRep (√2 - 1) 1 0 1 0 :=
    ⟨by simp, le_rfl, one_le_cfPartQuotNat_succ sqrt_two_sub_one_irrational 0, by simp⟩
  have heq1 := eq_of_isOstrowskiRep sqrt_two_sub_one_irrational
    (isOstrowskiRep_ostrowskiLevel sqrt_two_sub_one_irrational le_rfl) hrep1
  have hlev1 : ostrowskiLevel (√2 - 1) 1 = 0 := congrArg Prod.fst heq1
  have hmul1 : ostrowskiMul (√2 - 1) 1 = 1 := congrArg (fun p ↦ p.2.1) heq1
  refine ⟨h5, isBestApproxDen_one (√2 - 1), ?_⟩
  rw [hlev1, hmul1, cfPartQuotNat_sqrt_two_sub_one_succ 0]
  decide

end Discovery
