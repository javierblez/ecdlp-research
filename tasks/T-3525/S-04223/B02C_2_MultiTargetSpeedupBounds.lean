import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B02C_2

/-- Hellman time-memory tradeoff lower bound: if `t` tables of `m` chains of length `t` cover
    a search space of size `N` (so `N ≤ m * t^2`), then with memory `M = m * t` and online
    time `T = t^2` we necessarily have `N^2 ≤ M^2 * T`. -/
theorem hellman_tmto_bound (N m t : ℤ) (hN : 0 ≤ N) (hcov : N ≤ m * t ^ 2) :
    N ^ 2 ≤ (m * t) ^ 2 * t ^ 2 := by
  have h1 : N ^ 2 ≤ (m * t ^ 2) ^ 2 := by nlinarith
  have h2 : (m * t ^ 2) ^ 2 = (m * t) ^ 2 * t ^ 2 := by ring
  linarith

/-- Multi-target Pollard-rho quadratic speedup: if solving 1 target takes `T1^2 ≥ N` steps
    while solving 1 of `M ≥ 1` targets takes `M * Tm^2 ≤ N`, then `M * Tm^2 ≤ T1^2` and
    amortized per-target work `Tm ≤ T1` (with `M`-fold quadratic reduction). -/
theorem multi_target_speedup (N M T1 Tm : ℤ)
    (hM : 1 ≤ M) (hT1 : 0 ≤ T1) (hTm : 0 ≤ Tm)
    (hs1 : N ≤ T1 ^ 2) (hsm : M * Tm ^ 2 ≤ N) :
    M * Tm ^ 2 ≤ T1 ^ 2 ∧ Tm ≤ T1 := by
  have hquad : M * Tm ^ 2 ≤ T1 ^ 2 := le_trans hsm hs1
  have hle : Tm ^ 2 ≤ T1 ^ 2 := by nlinarith [sq_nonneg Tm]
  refine ⟨hquad, ?_⟩
  nlinarith

/-- van Oorschot-Wiener parallel distinguished-point overhead law: with `m ≥ 1` parallel processors
    performing `W` total useful walk steps and per-processor DP tail overhead `d ≥ 0`,
    total steps `W + m * d` exceed single-processor work `W + d` by exactly `(m - 1) * d ≥ 0`. -/
theorem vOW_parallel_dp_overhead (W m d : ℤ) (hm : 1 ≤ m) (hd : 0 ≤ d) :
    (W + m * d) - (W + d) = (m - 1) * d ∧ W + d ≤ W + m * d := by
  constructor
  · ring
  · nlinarith

end B02C_2
