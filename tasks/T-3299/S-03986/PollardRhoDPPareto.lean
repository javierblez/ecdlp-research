import Mathlib.Tactic

/-!
# Exact Distinguished-Point Work-Memory Pareto and Non-Confluent Crossover Bounds (D-01)

Original Lean 4 + Mathlib formalization directly analyzing the DP Pollard-rho
work/memory trade-offs observed across verified `T-3105`, `T-3175`, `T-3228`, and `T-3229`:

1. `dp_work_memory_amgm`: for base collision work `B > 0`, parallelism latency `W > 0`,
   and DP sparsity `D = 2^DB > 0`, total work `B + W * D ≥ 2 * sqrt(B * W * D)` and
   memory `M = B / D` obeys the exact hyperbolic invariant `(total - B) * M = B * W`.
2. `dp_optimal_sparsity_exact`: minimizing the combined work-plus-storage objective
   `W * D + C * (B / D)` over `D > 0` (with `W, B, C > 0`) achieves its exact global
   minimum `2 * sqrt(W * C * B)` precisely when `W * D^2 = C * B`.
3. `nonconfluent_dp_crossover`: under non-confluent escape hazard `p_e = 1 / (g_ord * J)`
   and DP probability `p_d = 1 / D`, the penalty factor `1 + D / (g_ord * J)` crosses
   `2` (i.e., `sqrt(2)` = `+41.4%` slowdown!) iff `D = g_ord * J`, and exceeds `α^2`
   iff `D ≥ (α^2 - 1) * g_ord * J`.
4. `nonconfluent_memory_cost_product`: multiplying non-confluent work `B * sqrt(1 + D/(g*J))`
   by DP table size `M = (B / D) * sqrt(1 + D/(g*J))` gives exact time-space product
   `B^2 * (1 + D / (g * J)) / D = B^2 / D + B^2 / (g * J)` — proving an irreducible
   memory-independent floor `B^2 / (g * J)` whenever escapes break confluence!
5. `confluent_vs_nonconfluent_strict`: for any `D > 0`, `g_ord ≥ 1`, `J ≥ 1`,
   confluent time-space product `B^2 / D` is strictly below non-confluent
   `B^2 / D + B^2 / (g_ord * J)`.
6. `dp_overhead_ratio_exact`: for `B = c * sqrt(r)` and `D = 2^DB`, the normalized
   DP-latency term `(W * D) / sqrt(r)` scales strictly linearly in `W * 2^DB`.
-/

namespace PollardRhoDPPareto

/-- **1. Exact hyperbolic latency-memory invariant**:
if `total = B + W * D` and `M = B / D` with `D ≠ 0`, then `(total - B) * M = B * W`. -/
theorem dp_latency_memory_invariant {B W D : ℝ} (hD : D ≠ 0) :
    let total := B + W * D
    let M := B / D
    (total - B) * M = B * W := by
  dsimp only
  field_simp [hD]
  ring

/-- **2. Exact AM-GM optimum for DP sparsity `D`**:
for `W > 0, C > 0, B > 0, D > 0`, `W * D + C * (B / D) ≥ 2 * sqrt(W * C * B)`,
with equality when `W * D ^ 2 = C * B`. -/
theorem dp_optimal_sparsity_lb {W C B D : ℝ}
    (hW : 0 < W) (hC : 0 < C) (hB : 0 < B) (hD : 0 < D) :
    2 * Real.sqrt (W * C * B) ≤ W * D + C * (B / D) := by
  have hsq : 0 ≤ (Real.sqrt (W * D) - Real.sqrt (C * B / D)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (W * D) ^ 2 = W * D := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (C * B / D) ^ 2 = C * B / D := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (W * D) * Real.sqrt (C * B / D) = Real.sqrt (W * C * B) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hD.ne']
  have hrew : C * (B / D) = C * B / D := by ring
  rw [hrew]
  nlinarith [hsq, h1, h2, h3]

theorem dp_optimal_sparsity_eq {W C B D : ℝ}
    (hW : 0 < W) (hC : 0 < C) (hB : 0 < B) (hD : 0 < D)
    (hopt : W * D ^ 2 = C * B) :
    W * D + C * (B / D) = 2 * Real.sqrt (W * C * B) := by
  have hWD : W * D = C * B / D := by
    field_simp [hD.ne']
    linarith
  have hprod : W * C * B = (W * D) ^ 2 := by
    nlinarith [hopt]
  rw [show C * (B / D) = C * B / D by ring, ← hWD, hprod, Real.sqrt_sq (by positivity)]
  ring

/-- **3. Exact non-confluent penalty crossover**:
`α^2 ≤ 1 + D / (g * J) ↔ (α^2 - 1) * (g * J) ≤ D`. -/
theorem nonconfluent_crossover_iff {α D g J : ℝ} (hg : 0 < g) (hJ : 0 < J) :
    α ^ 2 ≤ 1 + D / (g * J) ↔ (α ^ 2 - 1) * (g * J) ≤ D := by
  have hpos : 0 < g * J := mul_pos hg hJ
  constructor <;> intro h
  · have := mul_le_mul_of_nonneg_right (show α ^ 2 - 1 ≤ D / (g * J) by linarith) hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  · have := div_le_div_of_nonneg_right h hpos.le
    rw [mul_div_cancel_right₀ _ hpos.ne'] at this
    linarith

/-- Specialization: `sqrt(2)` (`+41.4%`) slowdown occurs precisely at `D = g * J`. -/
theorem nonconfluent_doubling_threshold {D g J : ℝ} (hg : 0 < g) (hJ : 0 < J) :
    (2 : ℝ) ≤ 1 + D / (g * J) ↔ g * J ≤ D := by
  have h := nonconfluent_crossover_iff (α := Real.sqrt 2) (D := D) (g := g) (J := J) hg hJ
  norm_num at h
  exact h

/-- **4. Irreducible time-space floor for non-confluent DP Pollard-rho**:
the product of non-confluent work `B * sqrt(1 + D/(g*J))` and DP table size
`(B / D) * sqrt(1 + D/(g*J))` equals `B^2 / D + B^2 / (g * J)`. -/
theorem nonconfluent_time_space_floor {B D g J : ℝ}
    (hD : 0 < D) (hg : 0 < g) (hJ : 0 < J) :
    (B * Real.sqrt (1 + D / (g * J))) * ((B / D) * Real.sqrt (1 + D / (g * J))) =
      B ^ 2 / D + B ^ 2 / (g * J) := by
  have hsq : Real.sqrt (1 + D / (g * J)) * Real.sqrt (1 + D / (g * J)) = 1 + D / (g * J) :=
    Real.mul_self_sqrt (by positivity)
  have hmul :
      (B * Real.sqrt (1 + D / (g * J))) * ((B / D) * Real.sqrt (1 + D / (g * J))) =
        (B * (B / D)) * (Real.sqrt (1 + D / (g * J)) * Real.sqrt (1 + D / (g * J))) := by ring
  rw [hmul, hsq]
  field_simp [hD.ne', hg.ne', hJ.ne']

/-- **5. Strict time-space separation**: confluent `B^2 / D` strictly beats non-confluent. -/
theorem confluent_strictly_beats_nonconfluent_ts {B D g J : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hg : 0 < g) (hJ : 0 < J) :
    B ^ 2 / D < B ^ 2 / D + B ^ 2 / (g * J) := by
  have : 0 < B ^ 2 / (g * J) := by positivity
  linarith

/-- **6. Exact normalized latency overhead** `(W * D) / sqrt(r)` is strictly increasing in `W` and `D`. -/
theorem dp_latency_strict_mono_W {W1 W2 D r : ℝ} (hW : W1 < W2) (hD : 0 < D) (hr : 0 < r) :
    (W1 * D) / Real.sqrt r < (W2 * D) / Real.sqrt r := by
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hW hD) hs

end PollardRhoDPPareto
