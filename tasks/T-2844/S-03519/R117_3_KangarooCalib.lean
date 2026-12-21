import Mathlib

namespace T0001_R117_3

/-- Pollard-Kangaroo vs Pollard-Rho generic square-root step-count comparison:
For interval width `W` and full group order `r` with `4 * W ≤ r`,
Kangaroo's expected step count `2 * √W` is strictly better than full-group generic `√r`
(formalized without square roots as `(2 * k)² = 4 * k² ≤ r` when `k² ≤ W` and `4 * W ≤ r`). -/
theorem kangaroo_interval_advantage (W r k : ℕ) (hk : k ^ 2 ≤ W) (hWr : 4 * W ≤ r) :
    (2 * k) ^ 2 ≤ r := by
  nlinarith

end T0001_R117_3
