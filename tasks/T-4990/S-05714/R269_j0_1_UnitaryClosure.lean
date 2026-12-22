import Mathlib.Tactic

namespace ECDLP.R269J0

/-- Multiplicative norm-1 closure of the cyclotomic subgroup `G_{Phi_6}`:
    if `a1^2 - v * b1^2 = 1` and `a2^2 - v * b2^2 = 1`,
    then `(a1*a2 + v*b1*b2)^2 - v*(a1*b2 + b1*a2)^2 = 1`. -/
theorem cyclotomic_unitary_closure {R : Type*} [CommRing R]
    (a1 b1 a2 b2 v : R)
    (h1 : a1 ^ 2 - v * b1 ^ 2 = 1)
    (h2 : a2 ^ 2 - v * b2 ^ 2 = 1) :
    (a1 * a2 + v * b1 * b2) ^ 2 - v * (a1 * b2 + b1 * a2) ^ 2 = 1 := by
  have hmul : (a1 ^ 2 - v * b1 ^ 2) * (a2 ^ 2 - v * b2 ^ 2) = 1 := by rw [h1, h2, mul_one]
  linear_combination hmul

end ECDLP.R269J0
