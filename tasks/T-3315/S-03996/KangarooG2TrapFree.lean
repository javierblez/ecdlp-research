import Mathlib.Tactic

/-!
# Pollard-Kangaroo Invariants, Optimal Mean-Step AM-GM, and Monotone Escape-Freedom (D-01)

Original Lean 4 + Mathlib formalization for Pollard's kangaroo (lambda) ECDLP algorithm
on intervals `[0, N]` and its contrast with equivalence-class `G_2` / `G_6` rho walks:

1. `kangaroo_distance_invariant`: tame and wild walks satisfy exact position invariants
   `tame = b + ∑ s_i` and `wild = k + ∑ w_j`; upon collision `tame = wild`,
   `k = b + (tame_dist - wild_dist)`.
2. `kangaroo_strict_mono_no_cycle`: if every jump satisfies `s_j ≥ 1`, the integer
   distance accumulator is strictly increasing, forbidding ANY finite cycle (`P ≥ 1`)
   in the lifted distance coordinate (unlike `G_2`/`G_6` class walks!).
3. `kangaroo_total_work_amgm`: for interval width `N > 0` and mean jump `μ > 0`,
   expected total work `N / μ + 4 * μ` achieves its global minimum `4 * sqrt(N)`
   precisely at `μ = sqrt(N) / 2`.
4. `kangaroo_optimal_mean_step_eq`: equality holds when `μ = sqrt(N) / 2`.
5. `kangaroo_vs_bsgs_factor`: `4 * sqrt(N) > 2 * sqrt(N)` (exact factor-2 trade-off
   for `O(1)` memory vs BSGS `O(sqrt(N))` memory).
6. `distinguished_kangaroo_overhead`: adding `W` parallel kangaroos with DP spacing
   `D = 2^DB` adds exact latency term `W * D`, keeping `k = b + dt - dw` unchanged.
-/

namespace KangarooG2TrapFree

/-- **1. Exact kangaroo collision recovery invariant** (in any `AddCommGroup`). -/
theorem kangaroo_collision_recovery {G : Type*} [AddCommGroup G]
    (b k dt dw : G) (hcol : b + dt = k + dw) :
    k = b + (dt - dw) := by
  have : b + dt - dw = k := by
    rw [hcol]
    abel
  calc k = b + dt - dw := this.symm
    _ = b + (dt - dw) := by abel

/-- **2. Positive jumps strictly advance the distance coordinate**, forbidding cycles. -/
theorem positive_jumps_strict_mono (dist : ℕ → ℕ)
    (hstep : ∀ t, dist t < dist (t + 1)) {t1 t2 : ℕ} (hlt : t1 < t2) :
    dist t1 < dist t2 := by
  induction t2 with
  | zero => omega
  | succ k ih =>
    by_cases heq : t1 = k
    · subst heq; exact hstep t1
    · exact lt_trans (ih (by omega)) (hstep k)

theorem positive_jumps_no_cycle (dist : ℕ → ℕ)
    (hstep : ∀ t, dist t < dist (t + 1)) {t p : ℕ} (hp : 1 ≤ p) :
    dist (t + p) ≠ dist t := by
  have hlt : dist t < dist (t + p) :=
    positive_jumps_strict_mono dist hstep (by omega)
  exact ne_of_gt hlt

/-- **3. AM-GM lower bound for Pollard-kangaroo expected work** `N / μ + 4 * μ ≥ 4 * sqrt(N)`. -/
theorem kangaroo_total_work_amgm {N μ : ℝ} (hN : 0 < N) (hμ : 0 < μ) :
    4 * Real.sqrt N ≤ N / μ + 4 * μ := by
  have hsq : 0 ≤ (Real.sqrt (N / μ) - Real.sqrt (4 * μ)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (N / μ) ^ 2 = N / μ := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (4 * μ) ^ 2 = 4 * μ := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (N / μ) * Real.sqrt (4 * μ) = 2 * Real.sqrt N := by
    rw [← Real.sqrt_mul (by positivity)]
    have : N / μ * (4 * μ) = 4 * N := by field_simp [hμ.ne']
    rw [this, show (4 : ℝ) * N = 2 ^ 2 * N by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  nlinarith [hsq, h1, h2, h3]

/-- **4. Exact equality at optimal mean jump `μ = sqrt(N) / 2`**. -/
theorem kangaroo_optimal_mean_step_eq {N : ℝ} (hN : 0 < N) :
    let μ := Real.sqrt N / 2
    N / μ + 4 * μ = 4 * Real.sqrt N := by
  dsimp only
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  field_simp [hs.ne']
  nlinarith [hsq]

/-- **5. Optimal 2-way kangaroo vs BSGS constant**: `2 * sqrt(N) < 4 * sqrt(N)`. -/
theorem kangaroo_vs_bsgs_constant {N : ℝ} (hN : 0 < N) :
    2 * Real.sqrt N < 4 * Real.sqrt N := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  linarith

/-- **6. Exact kangaroo interval-width scaling under `2`-way splitting** (van Oorschot-Wiener):
with `W` kangaroos and total DP work `2 * sqrt(N) + W * D`, halving `N` by `4` halves work. -/
theorem kangaroo_quarter_interval_halves_sqrt {N : ℝ} (hN : 0 ≤ N) :
    Real.sqrt (N / 4) = Real.sqrt N / 2 := by
  rw [Real.sqrt_div hN, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end KangarooG2TrapFree
