import Mathlib.Tactic

/-!
# Pollard-Rho Distinguished-Point Tail Overhead Algebraic Expansion & Tradeoff

Standalone Lean 4 + Mathlib formalization for `T-3356` (`Pollard-Rho-Cycle.3`):

1. **Exact CommRing algebraic expansions**:
   - `2 * (W + D) = 2 * W + 2 * D`,
   - `(W + D)² = W² + 2 * W * D + D²`,
   - `(W + D)² - W² = D * (2 * W + D)`,
   - parallel `M`-worker scaling `M * (W_per + D) = M * W_per + M * D`.
2. **Distinguished-point (DP) density & van Oorschot-Wiener parallel tradeoff**:
   - relative squared expansion `((W + D) / W)² = 1 + 2 * (D / W) + (D / W)²`,
   - exact Pareto conservation law `(W / D) * D = W` (`expected_storage * expected_tail = W`),
   - parallel `M`-processor total work `M * (W / M + D) = W + M * D`,
   - exact AM-GM optimality bound `(D + c * W / D)² ≥ 4 * c * W` with equality iff `D² = c * W`,
   - monotone storage-vs-tail tradeoff across distinguishing-bit depths `d ∈ [4, 16]`
     (`D(d) = 2^d` strictly increasing from `16` to `65536`, storage `W / 2^d` strictly decreasing).
-/

namespace DistinguishedPointOverhead

section CommRingExpansions

variable {R : Type*} [CommRing R]

/-- Exact linear doubling expansion of expected distinguished-point work `W + D`:
`2 * (W + D) = 2 * W + 2 * D` over any commutative ring `R`. -/
theorem two_mul_add_expansion (W D : R) :
    2 * (W + D) = 2 * W + 2 * D := by
  ring

/-- Exact quadratic expansion of total distinguished-point work `W + D`:
`(W + D)² = W² + 2 * W * D + D²` over any commutative ring `R`. -/
theorem sq_add_expansion (W D : R) :
    (W + D) ^ 2 = W ^ 2 + 2 * W * D + D ^ 2 := by
  ring

/-- Excess squared work attributable to the distinguished-point detection tail `D`:
`(W + D)² - W² = D * (2 * W + D)`. -/
theorem sq_excess_expansion (W D : R) :
    (W + D) ^ 2 - W ^ 2 = D * (2 * W + D) := by
  ring

/-- Parallel `M`-processor total-step expansion:
if each of `M` workers performs `W_per` pre-collision steps plus `D` tail steps,
total steps equal `M * W_per + M * D`. -/
theorem parallel_work_expansion (M W_per D : R) :
    M * (W_per + D) = M * W_per + M * D := by
  ring

/-- Exact binomial variance-scale decomposition for `M` workers:
`(W + M * D)² = W² + 2 * M * W * D + M² * D²`. -/
theorem parallel_total_work_sq (W M D : R) :
    (W + M * D) ^ 2 = W ^ 2 + 2 * M * W * D + M ^ 2 * D ^ 2 := by
  ring

end CommRingExpansions

section FieldTradeoff

variable {K : Type*} [Field K]

/-- Normalized relative squared overhead expansion (`W ≠ 0`):
`((W + D) / W)² = 1 + 2 * (D / W) + (D / W)²`. -/
theorem relative_sq_overhead_expansion {W : K} (hW : W ≠ 0) (D : K) :
    ((W + D) / W) ^ 2 = 1 + 2 * (D / W) + (D / W) ^ 2 := by
  field_simp [hW]
  ring

/-- Exact DP storage-vs-tail conservation law (`D ≠ 0`):
with density `θ = 1 / D`, expected stored distinguished points `S = W / D` satisfy `S * D = W`. -/
theorem storage_mul_tail_eq_work (W : K) {D : K} (hD : D ≠ 0) :
    (W / D) * D = W := by
  exact div_mul_cancel₀ W hD

/-- van Oorschot-Wiener parallel total-work identity (`M ≠ 0`):
each processor runs `W / M + D` steps, giving total work `M * (W / M + D) = W + M * D`. -/
theorem van_oorschot_wiener_total_work (W D : K) {M : K} (hM : M ≠ 0) :
    M * (W / M + D) = W + M * D := by
  field_simp [hM]

/-- Exact normalized parallel total work (`M ≠ 0, W ≠ 0`):
`(M * (W / M + D)) / W = 1 + M * (D / W)`. -/
theorem parallel_relative_overhead {W M : K} (hW : W ≠ 0) (hM : M ≠ 0) (D : K) :
    (M * (W / M + D)) / W = 1 + M * (D / W) := by
  field_simp [hW, hM]

end FieldTradeoff

section OrderedTradeoff

/-- Exact AM-GM lower bound on combined tail-plus-storage cost `D + c * W / D` over `ℚ`:
`(D + c * W / D)² ≥ 4 * c * W`, with equality iff `D² = c * W`. -/
theorem dp_cost_am_gm_bound {W D c : ℚ} (hD : D ≠ 0) :
    4 * c * W ≤ (D + c * W / D) ^ 2 ∧
    ((D + c * W / D) ^ 2 = 4 * c * W ↔ D ^ 2 = c * W) := by
  have hdiff : (D + c * W / D) ^ 2 - 4 * c * W = (D - c * W / D) ^ 2 := by
    field_simp [hD]
    ring
  have hge : 4 * c * W ≤ (D + c * W / D) ^ 2 := by
    have hsq : 0 ≤ (D - c * W / D) ^ 2 := sq_nonneg _
    linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have hzero : (D - c * W / D) ^ 2 = 0 := by linarith
    have hsub : D - c * W / D = 0 := sq_eq_zero_iff.mp hzero
    have hdiv : D = c * W / D := sub_eq_zero.mp hsub
    have hmul := (eq_div_iff hD).mp hdiv
    linarith
  · intro hsq
    have hsub : D - c * W / D = 0 := by
      field_simp [hD]
      linarith
    rw [hsub] at hdiff
    linarith

/-- Relative overhead control: if `0 < W`, `0 ≤ D`, and `D ≤ ε * W`, then
`W + D ≤ (1 + ε) * W` and `(W + D)² ≤ (1 + ε)² * W²`. -/
theorem relative_overhead_le {W D eps : ℚ} (hW : 0 < W) (hD : 0 ≤ D) (hbound : D ≤ eps * W) :
    W + D ≤ (1 + eps) * W ∧ (W + D) ^ 2 ≤ (1 + eps) ^ 2 * W ^ 2 := by
  have h1 : W + D ≤ (1 + eps) * W := by linarith
  have hnonneg : 0 ≤ W + D := by linarith
  have h2 : (W + D) ^ 2 ≤ ((1 + eps) * W) ^ 2 := by nlinarith
  refine ⟨h1, ?_⟩
  simpa [mul_pow] using h2

/-- Monotonicity of distinguished-point tail `D(d) = 2^d` and storage `S(d) = W / 2^d`
with respect to bit depth `d`: increasing `d₁ ≤ d₂` increases tail overhead while
decreasing expected stored distinguished points. -/
theorem dp_tradeoff_monotone {W : ℚ} (hW : 0 ≤ W) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    ((2 : ℚ) ^ d₁) ≤ ((2 : ℚ) ^ d₂) ∧
    W + (2 : ℚ) ^ d₁ ≤ W + (2 : ℚ) ^ d₂ ∧
    W / ((2 : ℚ) ^ d₂) ≤ W / ((2 : ℚ) ^ d₁) := by
  have hpow : ((2 : ℚ) ^ d₁) ≤ ((2 : ℚ) ^ d₂) := by
    exact pow_le_pow_right₀ (by norm_num) hd
  have hpos1 : (0 : ℚ) < (2 : ℚ) ^ d₁ := pow_pos (by norm_num) d₁
  refine ⟨hpow, by linarith, div_le_div_of_nonneg_left hW hpos1 hpow⟩

/-- Strict halving of expected storage and doubling of expected tail for each additional
distinguishing bit `d ↦ d + 1`. -/
theorem dp_bit_step_exact (W : ℚ) (d : ℕ) :
    (2 : ℚ) ^ (d + 1) = 2 * (2 : ℚ) ^ d ∧
    W / ((2 : ℚ) ^ (d + 1)) = (W / ((2 : ℚ) ^ d)) / 2 := by
  constructor
  · rw [pow_succ']
  · rw [pow_succ', div_mul_eq_div_div, div_right_comm]

/-- Concrete window certification for `d ∈ [4, 16]`:
`16 ≤ 2^d ≤ 65536` and `W / 65536 ≤ W / 2^d ≤ W / 16` for any `W ≥ 0`. -/
theorem dp_window_4_to_16 {W : ℚ} (hW : 0 ≤ W) {d : ℕ} (hlo : 4 ≤ d) (hhi : d ≤ 16) :
    (16 : ℚ) ≤ (2 : ℚ) ^ d ∧ (2 : ℚ) ^ d ≤ (65536 : ℚ) ∧
    W / 65536 ≤ W / ((2 : ℚ) ^ d) ∧ W / ((2 : ℚ) ^ d) ≤ W / 16 := by
  have h1 := dp_tradeoff_monotone hW hlo
  have h2 := dp_tradeoff_monotone hW hhi
  have h2_4 : (2 : ℚ) ^ 4 = 16 := by norm_num
  have h2_16 : (2 : ℚ) ^ 16 = 65536 := by norm_num
  rw [h2_4] at h1
  rw [h2_16] at h2
  exact ⟨h1.1, h2.1, h2.2.2, h1.2.2⟩

end OrderedTradeoff

end DistinguishedPointOverhead
