import HelperMidpoint
import HelperAdaptive

open scoped BigOperators Matrix InnerProductSpace
open HelperMidpoint HelperAdaptive

/-! # Adaptive Asymmetric Unitary Interpolation from Commutator Spectral Gap

This entry file exposes the two main theorems of D-007.3:
1. `adaptive_angle_spectral_minimax`: uniform spectral minimax optimality of the adaptive
   weight `t(ε) = 2 / (2 + a(ε) + b(ε))` and margin `c(ε) = (b(ε) - a(ε)) / (2 + a(ε) + b(ε))`
   over `S(ε) = {x ∈ [-1, 1] : x²(1 - x²) ≤ ε²}` for `0 ≤ ε < 1/2` (optimality is strictly
   for this uniform spectral certificate, not global cross-basis optimality).
2. `adaptive_hermitian_pinching_repair`: for every finite nonempty index type `ι` and every
   complex Hermitian unitary `W` satisfying only `‖E_I E_W - E_W E_I‖_{HS→HS} ≤ ε < 1/2`
   (with no mixing, connectivity, or extra spectral assumptions), the adaptive interpolation
   `B = √t • I + i √(1 - t) • W` is unitary and achieves
   `max ‖E_I - E_B‖ ‖E_W - E_B‖ ≤ √(1 - c²) < 1`.
-/

/-- Uniform spectral minimax optimality of the adaptive weight `t(ε) = 2 / (2 + a(ε) + b(ε))`
and margin `c(ε) = (b(ε) - a(ε)) / (2 + a(ε) + b(ε))` for `0 ≤ ε < 1/2`.
Optimality holds specifically for this uniform spectral certificate over `S(ε)`. -/
theorem adaptive_angle_spectral_minimax
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    let t := adaptiveWeight ε
    let c := adaptiveMargin ε
    ((0 < c ∧ c < 1) ∧ (0 < t ∧ t < 1)) ∧
    (∀ x ∈ spectralSet ε, c ≤ angleScore t x) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ spectralSet ε, angleScore u x ≤ c) :=
  HelperAdaptive.adaptive_angle_spectral_minimax hε0 hε1

/-- Commutator-only adaptive Hermitian pinching repair: for every finite nonempty index type `ι`,
every complex Hermitian unitary `W` (`Wᴴ = W`, `Wᴴ * W = 1`), and every `0 ≤ ε < 1/2` with
`‖pinchOp 1 * pinchOp W - pinchOp W * pinchOp 1‖ ≤ ε`, the adaptive unitary
`B = √t • 1 + i √(1 - t) • W` is unitary and satisfies
`max ‖pinchOp 1 - pinchOp B‖ ‖pinchOp W - pinchOp B‖ ≤ √(1 - c²) < 1`. -/
theorem adaptive_hermitian_pinching_repair
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hWherm : Wᴴ = W) (hWunit : Wᴴ * W = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hcomm : ‖pinchOp (1 : Matrix ι ι ℂ) * pinchOp W -
      pinchOp W * pinchOp (1 : Matrix ι ι ℂ)‖ ≤ ε) :
    let B := adaptiveUnitary ε W
    let c := adaptiveMargin ε
    Bᴴ * B = 1 ∧
    max ‖pinchOp (1 : Matrix ι ι ℂ) - pinchOp B‖ ‖pinchOp W - pinchOp B‖ ≤
      Real.sqrt (1 - c ^ 2) ∧
    Real.sqrt (1 - c ^ 2) < 1 :=
  HelperAdaptive.adaptive_hermitian_pinching_repair W hWherm hWunit hε0 hε1 hcomm

/-! ### Non-degenerate discriminating tests -/

/-- Discriminating tests (a), (b), (c):
- (a) `x = -1 ∈ S(0)` kills the symmetric midpoint `u = 1/2` (`angleScore (1/2) (-1) = 0`);
- (b) at `ε = 0`, `adaptiveWeight 0 = 2/3` and `adaptiveMargin 0 = 1/3`;
- (c) at `ε = √3 / 4`, the fixed angle `u = 2/3` degenerates to `0` at `x = -1/2 ∈ S(√3/4)`,
  whereas the adaptive weight `adaptiveWeight (√3/4)` preserves a strictly positive margin
  `0 < adaptiveMargin (√3/4) ≤ angleScore (adaptiveWeight (√3/4)) (-1/2)`. -/
example :
    ((-1 : ℝ) ∈ spectralSet 0 ∧ angleScore (1 / 2) (-1) = 0) ∧
    (adaptiveWeight 0 = 2 / 3 ∧ adaptiveMargin 0 = 1 / 3) ∧
    ((-1 / 2 : ℝ) ∈ spectralSet (Real.sqrt 3 / 4) ∧
      angleScore (2 / 3) (-1 / 2) = 0 ∧
      0 < adaptiveMargin (Real.sqrt 3 / 4) ∧
      adaptiveMargin (Real.sqrt 3 / 4) ≤
        angleScore (adaptiveWeight (Real.sqrt 3 / 4)) (-1 / 2)) := by
  have ha0 : adaptiveA 0 = 0 := by
    simp [adaptiveA]
  have hb0 : adaptiveB 0 = 1 := by
    simp [adaptiveB]
  have hε0 : (0 : ℝ) ≤ Real.sqrt 3 / 4 := by positivity
  have hε1 : Real.sqrt 3 / 4 < 1 / 2 := by
    have hlt : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
      norm_num
    linarith
  have hmem_half : (-1 / 2 : ℝ) ∈ spectralSet (Real.sqrt 3 / 4) := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hsq : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hsq]
    norm_num
  obtain ⟨⟨⟨hc_pos, _⟩, _⟩, hlo, _⟩ := _root_.adaptive_angle_spectral_minimax hε0 hε1
  refine ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩, ⟨?_, ?_⟩,
    ⟨hmem_half, ?_, hc_pos, hlo (-1 / 2) hmem_half⟩⟩
  · unfold angleScore; norm_num
  · unfold adaptiveWeight; rw [ha0, hb0]; norm_num
  · unfold adaptiveMargin; rw [ha0, hb0]; norm_num
  · unfold angleScore; norm_num

/-- Discriminating test (d): concrete 2×2 bipartite Hermitian unitary (Pauli-X swap matrix
`W = !![0, 1; 1, 0]`, whose squared-modulus matrix has eigenvalue `-1`) instantiated directly
with `adaptive_hermitian_pinching_repair` at `ε = 0`, yielding a unitary `B` and strict `< 1`
two-sided pinching distance bound `≤ √(1 - (1/3)²) < 1`. -/
example :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ,
      W = !![0, 1; 1, 0] ∧
      let B := adaptiveUnitary 0 W
      Bᴴ * B = 1 ∧
      max ‖pinchOp (1 : Matrix (Fin 2) (Fin 2) ℂ) - pinchOp B‖ ‖pinchOp W - pinchOp B‖ ≤
        Real.sqrt (1 - (adaptiveMargin 0) ^ 2) ∧
      Real.sqrt (1 - (adaptiveMargin 0) ^ 2) < 1 := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hWherm : Wᴴ = W := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hWunit : Wᴴ * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hatom0 : atom W 0 = atom (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
    ext ⟨k, l⟩
    fin_cases k <;> fin_cases l <;> simp [W, atom_apply]
  have hatom1 : atom W 1 = atom (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 := by
    ext ⟨k, l⟩
    fin_cases k <;> fin_cases l <;> simp [W, atom_apply]
  have hpinch_eq : pinchOp W = pinchOp (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext v
    simp only [pinchOp_apply, Fin.sum_univ_two, hatom0, hatom1]
    exact add_comm _ _
  have hcomm : ‖pinchOp (1 : Matrix (Fin 2) (Fin 2) ℂ) * pinchOp W -
      pinchOp W * pinchOp (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 0 := by
    rw [hpinch_eq, sub_self, norm_zero]
  exact ⟨W, rfl, _root_.adaptive_hermitian_pinching_repair W hWherm hWunit le_rfl (by norm_num) hcomm⟩

#print axioms _root_.adaptive_hermitian_pinching_repair
#print axioms _root_.adaptive_angle_spectral_minimax
