import Mathlib.Tactic.Ring

namespace R187_j0_1

def bn_p (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def bn_t (u : ℤ) : ℤ := 6 * u ^ 2 + 1

/-- Exact Cornacchia CM norm identity for the Barreto-Naehrig (BN) j=0 curve family:
    4*p(u) - t(u)^2 = 3*(6*u^2 + 4*u + 1)^2 for all integers u. -/
theorem bn_cornacchia_cm_norm (u : ℤ) :
    4 * bn_p u - (bn_t u) ^ 2 = 3 * (6 * u ^ 2 + 4 * u + 1) ^ 2 := by
  unfold bn_p bn_t
  ring

end R187_j0_1
