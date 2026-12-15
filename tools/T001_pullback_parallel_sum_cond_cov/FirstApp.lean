import ToolCore

/-!
# SingularKalmanFusion (`FirstApp.lean`)

First application of `PullbackParallelSumCondCov` (`ToolCore.lean`):
multi-sensor singular Kalman covariance fusion over arbitrary (possibly infinite-dimensional)
real or complex Hilbert spaces with a finite family of bounded linear sensors, a positive
semidefinite prior covariance, and block-diagonal positive semidefinite sensor noise covariances
(allowing singular / zero noise and rank-deficient innovation operators).

## Main results
- `batchObs`, `batchNoise`, `batchFusionCov`: direct-sum batch observation, block-diagonal noise,
  and batch posterior covariance via `PullbackParallelSumCondCov.condCov`.
- `seqFusionCov`: recursive sequential Kalman covariance update along a sensor list.
- `seqFusionCov_perm`: permutation invariance across arbitrary sensor orderings.
- `seqFusionCov_eq_batchFusionCov`: recursive sequential covariance equals batch covariance.
- `batchFusionCov_le_compress`: sensor-wise linear compression never decreases posterior covariance.
- `batchFusionCov_compress_eq_of_denseRange`: equality when each sensor compression has dense-range
  adjoint.
- Top-level `example`: 3D fusion of a repeated noiseless sensor (`x ↦ (x₀, x₀)`) and a unit-noise
  sensor (`x ↦ x₀ + x₁`) on prior `I₃`, showing batch and both sequential orderings equal
  `diag(0, 1/2, 1)` (nontrivial: neither `0` nor `I₃`).
-/

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap PullbackParallelSumCondCov

namespace SingularKalmanFusion

local postfix:1024 "†" => ContinuousLinearMap.adjoint

noncomputable section

section FiniteSensorFamily

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)] [∀ i, CompleteSpace (F i)]
variable {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)] [∀ i, CompleteSpace (G i)]

/-- Direct-sum (batch) observation operator `x ↦ (H i x)_{i ∈ ι}` into `PiLp 2 F`. -/
def batchObs (H : ∀ i : ι, E →L[𝕜] F i) : E →L[𝕜] PiLp 2 F :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (fun i => H i x)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
    (Real.sqrt (∑ i : ι, ‖H i‖ ^ 2))
    (fun x => by
      have hsq : ‖WithLp.toLp 2 (fun i => H i x)‖ ^ 2 ≤
          (∑ i : ι, ‖H i‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ i : ι, ‖H i x‖ ^ 2
            ≤ ∑ i : ι, (‖H i‖ * ‖x‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm (H i) x) 2
          _ = (∑ i : ι, ‖H i‖ ^ 2) * ‖x‖ ^ 2 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
      exact hsqrt)

@[simp] lemma batchObs_apply (H : ∀ i : ι, E →L[𝕜] F i) (x : E) (i : ι) :
    batchObs H x i = H i x := rfl

lemma batchObs_adjoint_apply (H : ∀ i : ι, E →L[𝕜] F i) (v : PiLp 2 F) :
    ((batchObs H)†) v = ∑ i : ι, ((H i)†) (v i) := by
  apply ext_inner_left 𝕜
  intro x
  rw [adjoint_inner_right, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [batchObs_apply, adjoint_inner_right]

/-- Block-diagonal continuous linear map `(v_i)_{i ∈ ι} ↦ (U i (v_i))_{i ∈ ι}` on `PiLp 2`. -/
def batchMap (U : ∀ i : ι, F i →L[𝕜] G i) : PiLp 2 F →L[𝕜] PiLp 2 G :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun i => U i (v i))
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c v => by ext i; simp }
    (Real.sqrt (∑ i : ι, ‖U i‖ ^ 2))
    (fun v => by
      have hsq : ‖WithLp.toLp 2 (fun i => U i (v i))‖ ^ 2 ≤
          (∑ i : ι, ‖U i‖ ^ 2) * ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ i : ι, ‖U i (v i)‖ ^ 2
            ≤ ∑ i : ι, (‖U i‖ * ‖v i‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm (U i) (v i)) 2
          _ ≤ ∑ i : ι, ‖U i‖ ^ 2 * ‖v‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v i) 2
          _ = (∑ i : ι, ‖U i‖ ^ 2) * ‖v‖ ^ 2 := by rw [Finset.sum_mul]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
      exact hsqrt)

@[simp] lemma batchMap_apply (U : ∀ i : ι, F i →L[𝕜] G i) (v : PiLp 2 F) (i : ι) :
    batchMap U v i = U i (v i) := rfl

lemma batchMap_adjoint_apply (U : ∀ i : ι, F i →L[𝕜] G i) (w : PiLp 2 G) (i : ι) :
    ((batchMap U)†) w i = ((U i)†) (w i) := by
  have h : ((batchMap U)†) w = WithLp.toLp 2 (fun j => ((U j)†) (w j)) := by
    apply ext_inner_left 𝕜
    intro v
    rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [batchMap_apply, adjoint_inner_right]
  exact congrArg (fun f : PiLp 2 F => f i) h

/-- Block-diagonal sensor noise covariance operator on `PiLp 2 F`. -/
def batchNoise (S : ∀ i : ι, F i →L[𝕜] F i) : PiLp 2 F →L[𝕜] PiLp 2 F :=
  batchMap S

@[simp] lemma batchNoise_apply (S : ∀ i : ι, F i →L[𝕜] F i) (v : PiLp 2 F) (i : ι) :
    batchNoise S v i = S i (v i) := rfl

lemma batchNoise_isPositive {S : ∀ i : ι, F i →L[𝕜] F i}
    (hS : ∀ i, (S i).IsPositive) : (batchNoise S).IsPositive := by
  constructor
  · intro v w
    simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, batchNoise_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (hS i).1 (v i) (w i)
  · intro v
    change 0 ≤ RCLike.re ⟪batchNoise S v, v⟫_𝕜
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [batchNoise_apply]
    exact (hS i).re_inner_nonneg_left (v i)

/-- Batch posterior covariance for a finite sensor family `(H, S)` with prior `C`. -/
def batchFusionCov (H : ∀ i : ι, E →L[𝕜] F i) (C : E →L[𝕜] E)
    (S : ∀ i : ι, F i →L[𝕜] F i) : E →L[𝕜] E :=
  condCov (batchObs H) C (batchNoise S)

lemma batchFusionCov_isPositive (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive) :
    (batchFusionCov H C S).IsPositive :=
  condCov_isPositive hC (batchNoise_isPositive hS)

lemma batchFusionCov_le_prior (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive) :
    batchFusionCov H C S ≤ C :=
  condCov_le_prior hC (batchNoise_isPositive hS)

/-- Recursive sequential Kalman covariance update along a list of sensors. -/
def seqFusionCov (H : ∀ i : ι, E →L[𝕜] F i) (S : ∀ i : ι, F i →L[𝕜] F i)
    (C : E →L[𝕜] E) : List ι → (E →L[𝕜] E)
  | [] => C
  | i :: l => condCov (H i) (seqFusionCov H S C l) (S i)

lemma seqFusionCov_isPositive (H : ∀ i : ι, E →L[𝕜] F i) {S : ∀ i : ι, F i →L[𝕜] F i}
    {C : E →L[𝕜] E} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive) :
    ∀ l : List ι, (seqFusionCov H S C l).IsPositive
  | [] => hC
  | i :: l => condCov_isPositive (seqFusionCov_isPositive H hC hS l) (hS i)

/-- **Permutation invariance**: sequential singular Kalman fusion is invariant under
arbitrary permutations of the sensor list. -/
theorem seqFusionCov_perm (H : ∀ i : ι, E →L[𝕜] F i) {S : ∀ i : ι, F i →L[𝕜] F i}
    {C : E →L[𝕜] E} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive)
    {l₁ l₂ : List ι} (hperm : l₁.Perm l₂) :
    seqFusionCov H S C l₁ = seqFusionCov H S C l₂ := by
  induction hperm with
  | nil => rfl
  | cons x _ ih => simp only [seqFusionCov, ih]
  | swap x y l =>
    simp only [seqFusionCov]
    exact condCov_seq_comm (seqFusionCov_isPositive H hC hS l) (hS x) (hS y)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Batch fusion covariance restricted to a subset `s : Finset ι` of sensors. -/
def finsetBatchFusionCov (H : ∀ i : ι, E →L[𝕜] F i) (C : E →L[𝕜] E)
    (S : ∀ i : ι, F i →L[𝕜] F i) (s : Finset ι) : E →L[𝕜] E :=
  batchFusionCov (fun j : s => H j.1) C (fun j : s => S j.1)

lemma finsetBatchFusionCov_empty (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive) :
    finsetBatchFusionCov H C S ∅ = C := by
  unfold finsetBatchFusionCov batchFusionCov
  symm
  refine condCov_unique hC (batchNoise_isPositive (fun j : (∅ : Finset ι) => hS j.1))
    hC.isSelfAdjoint fun x => ?_
  have hconst : ∀ v : PiLp 2 (fun j : (∅ : Finset ι) => F j.1),
      condCovQuadForm (batchObs (fun j : (∅ : Finset ι) => H j.1)) C
        (batchNoise (fun j : (∅ : Finset ι) => S j.1)) x v = RCLike.re ⟪x, C x⟫_𝕜 := by
    intro v
    unfold condCovQuadForm
    rw [batchObs_adjoint_apply]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, PiLp.inner_apply, map_zero,
      add_zero]
  simp_rw [hconst]
  exact (ciInf_const).symm

lemma finsetBatchFusionCov_insert (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive)
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    finsetBatchFusionCov H C S (insert i s) =
      condCov (H i) (finsetBatchFusionCov H C S s) (S i) := by
  unfold finsetBatchFusionCov batchFusionCov
  rw [condCov_seq_eq_prod hC (batchNoise_isPositive (fun j : s => hS j.1)) (hS i)]
  have hS_ins : (batchNoise (fun j : ↥(insert i s) => S j.1)).IsPositive :=
    batchNoise_isPositive (fun j : ↥(insert i s) => hS j.1)
  have hS_prod : (prodNoise (batchNoise (fun j : s => S j.1)) (S i)).IsPositive :=
    prodNoise_isPositive (batchNoise_isPositive (fun j : s => hS j.1)) (hS i)
  refine condCov_unique hC hS_prod (condCov_isSelfAdjoint hC hS_ins) fun x => ?_
  rw [condCov_re_inner_eq_iInf hC hS_ins x]
  let toProd : PiLp 2 (fun j : ↥(insert i s) => F j.1) →
      WithLp 2 (PiLp 2 (fun j : s => F j.1) × F i) :=
    fun v => WithLp.toLp 2
      (WithLp.toLp 2 (fun j : s => v ⟨j.1, Finset.mem_insert_of_mem j.2⟩),
        v ⟨i, Finset.mem_insert_self i s⟩)
  let fromProd : WithLp 2 (PiLp 2 (fun j : s => F j.1) × F i) →
      PiLp 2 (fun j : ↥(insert i s) => F j.1) :=
    fun w => WithLp.toLp 2 (fun j : ↥(insert i s) =>
      if h : j.1 = i then cast (congrArg F h.symm) (WithLp.ofLp w).2
      else (WithLp.ofLp w).1 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩)
  let emb : ↥s ↪ ↥(insert i s) :=
    ⟨fun j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩,
      fun _ _ hab => Subtype.ext (congrArg (Subtype.val : ↥(insert i s) → ι) hab)⟩
  have hsub : (insert i s).attach =
      insert ⟨i, Finset.mem_insert_self i s⟩ (s.attach.map emb) := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, true_and,
      Subtype.mk.injEq, true_iff, emb, Function.Embedding.coeFn_mk]
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · left; rfl
    · right; exact ⟨⟨j, hjs⟩, rfl⟩
  have hnotmem : (⟨i, Finset.mem_insert_self i s⟩ : ↥(insert i s)) ∉
      s.attach.map emb := by
    rw [Finset.mem_map]
    rintro ⟨⟨j, hj⟩, _, heq⟩
    have hji : j = i := congrArg Subtype.val heq
    exact hi (hji ▸ hj)
  have hsum_split : ∀ (v : PiLp 2 (fun j : ↥(insert i s) => F j.1)),
      (∑ j ∈ (insert i s).attach, ((H j.1)†) (v j)) =
        (∑ j ∈ s.attach, ((H j.1)†) (v ⟨j.1, Finset.mem_insert_of_mem j.2⟩)) +
          ((H i)†) (v ⟨i, Finset.mem_insert_self i s⟩) := by
    intro v
    rw [hsub, Finset.sum_insert hnotmem, Finset.sum_map, add_comm]
    rfl
  have hnoise_split : ∀ (v : PiLp 2 (fun j : ↥(insert i s) => F j.1)),
      ⟪v, batchNoise (fun j : ↥(insert i s) => S j.1) v⟫_𝕜 =
        ⟪WithLp.toLp 2 (fun j : s => v ⟨j.1, Finset.mem_insert_of_mem j.2⟩),
          batchNoise (fun j : s => S j.1)
            (WithLp.toLp 2 (fun j : s => v ⟨j.1, Finset.mem_insert_of_mem j.2⟩))⟫_𝕜 +
        ⟪v ⟨i, Finset.mem_insert_self i s⟩, S i (v ⟨i, Finset.mem_insert_self i s⟩)⟫_𝕜 := by
    intro v
    simp only [PiLp.inner_apply, batchNoise_apply]
    change (∑ j ∈ (insert i s).attach, ⟪v j, S j.1 (v j)⟫_𝕜) =
      (∑ j ∈ s.attach, ⟪v ⟨j.1, Finset.mem_insert_of_mem j.2⟩,
        S j.1 (v ⟨j.1, Finset.mem_insert_of_mem j.2⟩)⟫_𝕜) +
      ⟪v ⟨i, Finset.mem_insert_self i s⟩, S i (v ⟨i, Finset.mem_insert_self i s⟩)⟫_𝕜
    rw [hsub, Finset.sum_insert hnotmem, Finset.sum_map, add_comm]
    rfl
  have hquad_toProd : ∀ v : PiLp 2 (fun j : ↥(insert i s) => F j.1),
      condCovQuadForm (batchObs (fun j : ↥(insert i s) => H j.1)) C
        (batchNoise (fun j : ↥(insert i s) => S j.1)) x v =
      condCovQuadForm (prodObs (batchObs (fun j : s => H j.1)) (H i)) C
        (prodNoise (batchNoise (fun j : s => S j.1)) (S i)) x (toProd v) := by
    intro v
    unfold condCovQuadForm
    rw [batchObs_adjoint_apply, prodObs_adjoint_apply, batchObs_adjoint_apply,
      prodNoise_apply, WithLp.prod_inner_apply]
    dsimp [toProd]
    rw [hsum_split v, hnoise_split v, map_add]
  have hto_from : ∀ w : WithLp 2 (PiLp 2 (fun j : s => F j.1) × F i),
      toProd (fromProd w) = w := by
    intro w
    apply WithLp.ofLp_injective 2
    ext1
    · apply WithLp.ofLp_injective 2
      ext ⟨j, hj⟩
      dsimp [toProd, fromProd]
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      rw [dif_neg hne]
    · dsimp [toProd, fromProd]
      rw [dif_pos rfl]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun w => ?_
    have hle := ciInf_le
      (condCovQuadForm_bddBelow (batchObs (fun j : ↥(insert i s) => H j.1)) hC hS_ins x)
      (fromProd w)
    rw [hquad_toProd (fromProd w), hto_from w] at hle
    exact hle
  · refine le_ciInf fun v => ?_
    rw [hquad_toProd v]
    exact ciInf_le
      (condCovQuadForm_bddBelow (prodObs (batchObs (fun j : s => H j.1)) (H i)) hC hS_prod x)
      (toProd v)

lemma seqFusionCov_eq_finsetBatchFusionCov (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive) :
    ∀ {l : List ι}, l.Nodup → seqFusionCov H S C l = finsetBatchFusionCov H C S l.toFinset
  | [], _ => (finsetBatchFusionCov_empty H hC hS).symm
  | i :: l, hnd => by
    rw [List.nodup_cons] at hnd
    have hi : i ∉ l.toFinset := by simpa [List.mem_toFinset] using hnd.1
    simp only [seqFusionCov, List.toFinset_cons]
    rw [seqFusionCov_eq_finsetBatchFusionCov H hC hS hnd.2,
      finsetBatchFusionCov_insert H hC hS hi]

lemma finsetBatchFusionCov_univ (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive) :
    finsetBatchFusionCov H C S Finset.univ = batchFusionCov H C S := by
  unfold finsetBatchFusionCov batchFusionCov
  have hS_u : (batchNoise (fun j : (Finset.univ : Finset ι) => S j.1)).IsPositive :=
    batchNoise_isPositive (fun j => hS j.1)
  have hS_all : (batchNoise S).IsPositive := batchNoise_isPositive hS
  refine condCov_unique hC hS_all (condCov_isSelfAdjoint hC hS_u) fun x => ?_
  rw [condCov_re_inner_eq_iInf hC hS_u x]
  let toAll : PiLp 2 (fun j : (Finset.univ : Finset ι) => F j.1) → PiLp 2 F :=
    fun v => WithLp.toLp 2 (fun i => v ⟨i, Finset.mem_univ i⟩)
  let fromAll : PiLp 2 F → PiLp 2 (fun j : (Finset.univ : Finset ι) => F j.1) :=
    fun w => WithLp.toLp 2 (fun j => w j.1)
  have hquad : ∀ v : PiLp 2 (fun j : (Finset.univ : Finset ι) => F j.1),
      condCovQuadForm (batchObs (fun j : (Finset.univ : Finset ι) => H j.1)) C
        (batchNoise (fun j : (Finset.univ : Finset ι) => S j.1)) x v =
      condCovQuadForm (batchObs H) C (batchNoise S) x (toAll v) := by
    intro v
    unfold condCovQuadForm
    rw [batchObs_adjoint_apply, batchObs_adjoint_apply]
    let e : ↥(Finset.univ : Finset ι) ≃ ι :=
      ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
    have hsum : (∑ j : ↥(Finset.univ : Finset ι), ((H j.1)†) (v j)) =
        ∑ i : ι, ((H i)†) (toAll v i) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    have hnoise : ⟪v, batchNoise (fun j : ↥(Finset.univ : Finset ι) => S j.1) v⟫_𝕜 =
        ⟪toAll v, batchNoise S (toAll v)⟫_𝕜 := by
      simp only [PiLp.inner_apply, batchNoise_apply]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsum, hnoise]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun w => ?_
    have hle := ciInf_le
      (condCovQuadForm_bddBelow (batchObs (fun j : ↥(Finset.univ : Finset ι) => H j.1)) hC hS_u x)
      (fromAll w)
    rw [hquad (fromAll w)] at hle
    exact hle
  · refine le_ciInf fun v => ?_
    rw [hquad v]
    exact ciInf_le (condCovQuadForm_bddBelow (batchObs H) hC hS_all x) (toAll v)

/-- **Sequential-equals-batch theorem**: for any duplicate-free enumeration `l` of all sensors `ι`,
the recursive sequential covariance equals the direct-sum batch covariance. -/
theorem seqFusionCov_eq_batchFusionCov (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive)
    {l : List ι} (hnd : l.Nodup) (hfull : ∀ i : ι, i ∈ l) :
    seqFusionCov H S C l = batchFusionCov H C S := by
  rw [seqFusionCov_eq_finsetBatchFusionCov H hC hS hnd]
  have huniv : l.toFinset = Finset.univ := by
    ext i; simp [List.mem_toFinset, hfull i]
  rw [huniv, finsetBatchFusionCov_univ H hC hS]

/-- **Sensor-wise compression inequality**: applying bounded linear maps `U i : F i →L[𝕜] G i`
to each sensor's observation channel never decreases the batch posterior covariance. -/
theorem batchFusionCov_le_compress (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (U : ∀ i : ι, F i →L[𝕜] G i)
    (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive) :
    batchFusionCov H C S ≤
      batchFusionCov (fun i => U i ∘L H i) C (fun i => U i ∘L S i ∘L (U i)†) := by
  unfold batchFusionCov
  have hcomp_obs : batchObs (fun i => U i ∘L H i) = batchMap U ∘L batchObs H := by
    ext x i; rfl
  have hcomp_noise : batchNoise (fun i => U i ∘L S i ∘L (U i)†) =
      batchMap U ∘L batchNoise S ∘L (batchMap U)† := by
    ext v i
    simp only [batchNoise_apply, ContinuousLinearMap.comp_apply, batchMap_apply,
      batchMap_adjoint_apply]
  rw [hcomp_obs, hcomp_noise]
  exact condCov_le_compress (batchObs H) hC (batchNoise_isPositive hS) (batchMap U)

/-- **Lossless sensor-wise compression**: if each `(U i)†` has dense range, sensor-wise
compression leaves the batch posterior covariance unchanged. -/
theorem batchFusionCov_compress_eq_of_denseRange (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (U : ∀ i : ι, F i →L[𝕜] G i)
    (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive)
    (hdense : ∀ i, DenseRange ((U i)†)) :
    batchFusionCov (fun i => U i ∘L H i) C (fun i => U i ∘L S i ∘L (U i)†) =
      batchFusionCov H C S := by
  unfold batchFusionCov
  have hcomp_obs : batchObs (fun i => U i ∘L H i) = batchMap U ∘L batchObs H := by
    ext x i; rfl
  have hcomp_noise : batchNoise (fun i => U i ∘L S i ∘L (U i)†) =
      batchMap U ∘L batchNoise S ∘L (batchMap U)† := by
    ext v i
    simp only [batchNoise_apply, ContinuousLinearMap.comp_apply, batchMap_apply,
      batchMap_adjoint_apply]
  rw [hcomp_obs, hcomp_noise]
  refine condCov_compress_eq_of_denseRange (batchObs H) hC (batchNoise_isPositive hS)
    (batchMap U) ?_
  rw [Metric.denseRange_iff]
  intro v ε hε
  let δ : ℝ := ε / Real.sqrt ((Fintype.card ι : ℝ) + 1)
  have hcard_pos : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hcard_pos)
  have hpick : ∀ i : ι, ∃ w : G i, dist (v i) (((U i)†) w) < δ :=
    fun i => (Metric.denseRange_iff.mp (hdense i)) (v i) δ hδ
  choose w hw using hpick
  refine ⟨WithLp.toLp 2 w, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖v - ((batchMap U)†) (WithLp.toLp 2 w)‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖(v - ((batchMap U)†) (WithLp.toLp 2 w)) i‖ ^ 2
        ≤ ∑ _i : ι, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hdi : ‖(v - ((batchMap U)†) (WithLp.toLp 2 w)) i‖ < δ := by
            have := hw i
            rw [dist_eq_norm] at this
            simpa only [PiLp.sub_apply, batchMap_adjoint_apply] using this
          exact le_of_lt (pow_lt_pow_left₀ hdi (norm_nonneg _) two_ne_zero)
      _ = (Fintype.card ι : ℝ) * δ ^ 2 := by simp
      _ < ((Fintype.card ι : ℝ) + 1) * δ ^ 2 := by
          nlinarith [sq_pos_of_pos hδ]
      _ = ε ^ 2 := by
          dsimp [δ]
          rw [div_pow, Real.sq_sqrt (le_of_lt hcard_pos)]
          field_simp [ne_of_gt hcard_pos]
  nlinarith [norm_nonneg (v - ((batchMap U)†) (WithLp.toLp 2 w))]

/-- **Main theorem (`SingularKalmanFusion`)**: packages the four core guarantees of singular
Kalman covariance fusion for an arbitrary finite family of bounded linear sensors `(H, S)` with
positive semidefinite prior `C` and sensor noise `S`:
1. Sequential-equals-batch equivalence for any duplicate-free full sensor list `l`.
2. Permutation invariance across arbitrary sensor list permutations `l₁.Perm l₂`.
3. Sensor-wise compression monotonicity for any bounded linear channels `U`.
4. Lossless sensor-wise compression when every `(U i)†` has dense range. -/
theorem singularKalmanFusion_main (H : ∀ i : ι, E →L[𝕜] F i) {C : E →L[𝕜] E}
    {S : ∀ i : ι, F i →L[𝕜] F i} (hC : C.IsPositive) (hS : ∀ i, (S i).IsPositive) :
    (∀ {l : List ι}, l.Nodup → (∀ i : ι, i ∈ l) →
      seqFusionCov H S C l = batchFusionCov H C S) ∧
    (∀ {l₁ l₂ : List ι}, l₁.Perm l₂ →
      seqFusionCov H S C l₁ = seqFusionCov H S C l₂) ∧
    (∀ (U : ∀ i : ι, F i →L[𝕜] G i),
      batchFusionCov H C S ≤
        batchFusionCov (fun i => U i ∘L H i) C (fun i => U i ∘L S i ∘L (U i)†)) ∧
    (∀ (U : ∀ i : ι, F i →L[𝕜] G i), (∀ i, DenseRange ((U i)†)) →
      batchFusionCov (fun i => U i ∘L H i) C (fun i => U i ∘L S i ∘L (U i)†) =
        batchFusionCov H C S) :=
  ⟨fun hnd hfull => seqFusionCov_eq_batchFusionCov H hC hS hnd hfull,
   fun hperm => seqFusionCov_perm H hC hS hperm,
   fun U => batchFusionCov_le_compress H U hC hS,
   fun U hdense => batchFusionCov_compress_eq_of_denseRange H U hC hS hdense⟩

end FiniteSensorFamily

section RepeatedNoiselessExample

/-- Two-sensor observation spaces for the 3D singular Kalman fusion example:
sensor 0 has a 2D repeated noiseless channel; sensor 1 has a 1D unit-noise channel. -/
abbrev ExSpace : Fin 2 → Type
  | 0 => EuclideanSpace ℝ (Fin 2)
  | 1 => ℝ

instance exSpaceNormedAddCommGroup : ∀ i : Fin 2, NormedAddCommGroup (ExSpace i)
  | 0 => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))
  | 1 => inferInstanceAs (NormedAddCommGroup ℝ)

instance exSpaceInnerProductSpace : ∀ i : Fin 2, InnerProductSpace ℝ (ExSpace i)
  | 0 => inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)))
  | 1 => inferInstanceAs (InnerProductSpace ℝ ℝ)

instance exSpaceCompleteSpace : ∀ i : Fin 2, CompleteSpace (ExSpace i)
  | 0 => inferInstanceAs (CompleteSpace (EuclideanSpace ℝ (Fin 2)))
  | 1 => inferInstanceAs (CompleteSpace ℝ)

/-- Two-sensor observation family: sensor 0 repeats `x₀` twice; sensor 1 observes `x₀ + x₁`. -/
def exFamilyObs : ∀ i : Fin 2, EuclideanSpace ℝ (Fin 3) →L[ℝ] ExSpace i
  | 0 => exSensor1
  | 1 => exSensor2

/-- Two-sensor noise family: sensor 0 is noiseless (`S₀ = 0`); sensor 1 has unit noise (`S₁ = 1`). -/
def exFamilyNoise : ∀ i : Fin 2, ExSpace i →L[ℝ] ExSpace i
  | 0 => 0
  | 1 => 1

/-- Concrete 3D singular Kalman fusion example:
fusing a repeated noiseless sensor (`x ↦ (x₀, x₀)`, rank-1 singular innovation) and a unit-noise
sensor (`x ↦ x₀ + x₁`) on prior `I₃` yields `diag(0, 1/2, 1)` identically for batch fusion and both
sequential sensor orderings `[0, 1]` and `[1, 0]`, and is nontrivial (`≠ 0` and `≠ I₃`). -/
example :
    batchFusionCov exFamilyObs (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        exFamilyNoise = exDiagOp ∧
    seqFusionCov exFamilyObs exFamilyNoise 1 [0, 1] = exDiagOp ∧
    seqFusionCov exFamilyObs exFamilyNoise 1 [1, 0] = exDiagOp ∧
    batchFusionCov exFamilyObs 1 exFamilyNoise ≠ 0 ∧
    batchFusionCov exFamilyObs 1 exFamilyNoise ≠ 1 := by
  have h1 : (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).IsPositive :=
    ContinuousLinearMap.isPositive_one
  have hS : ∀ i : Fin 2, (exFamilyNoise i).IsPositive
    | 0 => ContinuousLinearMap.isPositive_zero
    | 1 => ContinuousLinearMap.isPositive_one
  have hseq01 : seqFusionCov exFamilyObs exFamilyNoise 1 [0, 1] = exDiagOp := by
    simp only [seqFusionCov, exFamilyObs, exFamilyNoise]
    rw [condCov_seq_comm h1 ContinuousLinearMap.isPositive_one ContinuousLinearMap.isPositive_zero,
      condCov_seq_eq_prod h1 ContinuousLinearMap.isPositive_zero ContinuousLinearMap.isPositive_one]
    exact exCombined_condCov_eq_diag
  have hseq10 : seqFusionCov exFamilyObs exFamilyNoise 1 [1, 0] = exDiagOp := by
    have hperm : ([1, 0] : List (Fin 2)).Perm [0, 1] := List.Perm.swap 0 1 []
    rw [seqFusionCov_perm exFamilyObs h1 hS hperm, hseq01]
  have hbatch : batchFusionCov exFamilyObs 1 exFamilyNoise = exDiagOp := by
    have hnd : ([0, 1] : List (Fin 2)).Nodup := by decide
    have hfull : ∀ i : Fin 2, i ∈ ([0, 1] : List (Fin 2)) := by
      intro i; fin_cases i <;> decide
    rw [← seqFusionCov_eq_batchFusionCov exFamilyObs h1 hS hnd hfull, hseq01]
  refine ⟨hbatch, hseq01, hseq10, ?_, ?_⟩
  · rw [hbatch]
    intro h0
    have h2 : (exDiagOp (WithLp.toLp 2 ![0, 0, 1])) 2 = 0 := by rw [h0]; rfl
    simp [exDiagOp] at h2
  · rw [hbatch]
    intro h1'
    have h0 : (exDiagOp (WithLp.toLp 2 ![1, 0, 0])) 0 = (1 : ℝ) := by rw [h1']; rfl
    simp [exDiagOp] at h0

end RepeatedNoiselessExample

end

end SingularKalmanFusion
