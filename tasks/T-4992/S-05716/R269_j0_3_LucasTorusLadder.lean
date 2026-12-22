import Mathlib.Tactic

namespace ECDLP.R269J0

/-- XTR / Lucas-chain cyclotomic torus ladder identity:
    given `a1^2 - v*b1^2 = 1` and `a2^2 - v*b2^2 = 1`, the sum and product traces
    `a_plus = a1*a2 + v*b1*b2` and `a_minus = a1*a2 - v*b1*b2` satisfy
    `a_plus + a_minus = 2*a1*a2` and `a_plus * a_minus = a1^2 + a2^2 - 1`. -/
theorem cyclotomic_lucas_ladder {R : Type*} [CommRing R]
    (a1 b1 a2 b2 v : R)
    (h1 : a1 ^ 2 - v * b1 ^ 2 = 1)
    (h2 : a2 ^ 2 - v * b2 ^ 2 = 1) :
    ((a1 * a2 + v * b1 * b2) + (a1 * a2 - v * b1 * b2) = 2 * a1 * a2) ∧
    ((a1 * a2 + v * b1 * b2) * (a1 * a2 - v * b1 * b2) = a1 ^ 2 + a2 ^ 2 - 1) := by
  refine ⟨by ring, ?_⟩
  have hv1 : v * b1 ^ 2 = a1 ^ 2 - 1 := by linear_combination -h1
  have hv2 : v * b2 ^ 2 = a2 ^ 2 - 1 := by linear_combination -h2
  linear_combination -(v * b2 ^ 2) * hv1 - (a1 ^ 2 - 1) * hv2

end ECDLP.R269J0
