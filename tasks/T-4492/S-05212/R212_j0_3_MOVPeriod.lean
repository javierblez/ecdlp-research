import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Group

namespace R212_j0_3

/-- Order-n target-group periodicity in mu_n over any CommGroup GT:
    if g^n = 1, then g^(k + m*n) = g^k. -/
theorem mov_pairing_order_period {GT : Type*} [CommGroup GT] (g : GT) (k m n : ℤ)
    (hord : g ^ n = 1) : g ^ (k + m * n) = g ^ k := by
  rw [zpow_add, mul_comm m n, zpow_mul, hord, one_zpow, mul_one]

end R212_j0_3
