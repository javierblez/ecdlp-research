import Mathlib.Tactic

namespace ECDLP.R269J0

/-- Chebyshev-Lucas cyclotomic cubing identity in `G_{Phi_6}`:
    if `w^2 = v` and `a^2 - v * b^2 = 1`, then
    `(a + b * w)^3 = (4 * a^3 - 3 * a) + (4 * a^2 - 1) * b * w`. -/
theorem cyclotomic_chebyshev_cube {R : Type*} [CommRing R]
    (a b w v : R)
    (hw2 : w ^ 2 = v)
    (hnorm : a ^ 2 - v * b ^ 2 = 1) :
    (a + b * w) ^ 3 = (4 * a ^ 3 - 3 * a) + (4 * a ^ 2 - 1) * b * w := by
  have hw3 : w ^ 3 = v * w := by rw [pow_succ, hw2]
  have hvb2 : v * b ^ 2 = a ^ 2 - 1 := by linear_combination -hnorm
  have hexp : (a + b * w) ^ 3 = a ^ 3 + 3 * a ^ 2 * b * w + 3 * a * b ^ 2 * w ^ 2 + b ^ 3 * w ^ 3 := by ring
  rw [hexp, hw2, hw3]
  linear_combination (3 * a + b * w) * hvb2

end ECDLP.R269J0
