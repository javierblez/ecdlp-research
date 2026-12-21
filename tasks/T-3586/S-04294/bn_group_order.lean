import Mathlib.Tactic.Ring

def bn_p (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def bn_t (u : ℤ) : ℤ := 6 * u ^ 2 + 1
def bn_n (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- The BN group-order polynomial is `p(u) + 1 - t(u)`. -/
theorem bn_group_order_poly (u : ℤ) : bn_p u + 1 - bn_t u = bn_n u := by
  unfold bn_p bn_t bn_n
  ring
