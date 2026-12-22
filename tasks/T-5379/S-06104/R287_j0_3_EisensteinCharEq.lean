import Mathlib.Tactic

namespace ECDLP.R287J0

/-- Characteristic quadratic equation satisfied by every Eisenstein integer `alpha = a + b*omega`:
    `alpha^2 - (2*a - b)*alpha + (a^2 - a*b + b^2) = 0`. -/
theorem j0_eisenstein_char_eq {R : Type*} [CommRing R]
    (a b omega : R)
    (hw : omega ^ 2 + omega + 1 = 0) :
    (a + b * omega) ^ 2 - (2 * a - b) * (a + b * omega) + (a ^ 2 - a * b + b ^ 2) = 0 := by
  linear_combination b ^ 2 * hw

end ECDLP.R287J0
