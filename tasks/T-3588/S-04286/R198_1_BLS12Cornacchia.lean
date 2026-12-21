import Mathlib.Tactic.Ring

namespace R198_1

def bls12_p3 (u : ℤ) : ℤ := (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u
def bls12_t (u : ℤ) : ℤ := u + 1

/-- Exact scaled Cornacchia CM norm identity for the BLS12 pairing-friendly family:
    4 * (3*p(u)) - 3 * t(u)^2 = ((u - 1) * (2*u^2 - 1))^2 for all integers u. -/
theorem bls12_scaled_cornacchia (u : ℤ) :
    4 * bls12_p3 u - 3 * (bls12_t u) ^ 2 = ((u - 1) * (2 * u ^ 2 - 1)) ^ 2 := by
  unfold bls12_p3 bls12_t
  ring

end R198_1
