import Mathlib.Tactic.Ring

def bn_p (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def bn_n (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- The BN field prime and subgroup order differ by `6*u^2`. -/
theorem bn_prime_minus_order (u : ℤ) : bn_p u - bn_n u = 6 * u ^ 2 := by
  unfold bn_p bn_n
  ring
