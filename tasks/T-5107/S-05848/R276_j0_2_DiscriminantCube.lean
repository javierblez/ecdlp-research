import Mathlib.Tactic

namespace ECDLP.R276J0

/-- Exact discriminant of the j=0 2-torsion cubic `x^3 + b`:
    `((r - omega*r)*(r - omega^2*r)*(omega*r - omega^2*r))^2 = -27 * b^2`,
    yielding Weierstrass discriminant `Delta = 16 * (-27 * b^2) = -432 * b^2`. -/
theorem j0_2torsion_discriminant {R : Type*} [CommRing R]
    (r b omega : R)
    (hr : r ^ 3 = -b)
    (hw : omega ^ 2 + omega + 1 = 0) :
    ((r - omega * r) * (r - omega ^ 2 * r) * (omega * r - omega ^ 2 * r)) ^ 2 = -27 * b ^ 2 := by
  have h1 : (1 - omega) * (1 - omega ^ 2) = 3 := by
    linear_combination (omega - 2) * hw
  have h2 : (omega * (1 - omega)) ^ 2 = -3 := by
    linear_combination (omega ^ 2 - 3 * omega + 3) * hw
  have hfac : ((r - omega * r) * (r - omega ^ 2 * r) * (omega * r - omega ^ 2 * r)) ^ 2 =
      (r ^ 3) ^ 2 * ((1 - omega) * (1 - omega ^ 2)) ^ 2 * (omega * (1 - omega)) ^ 2 := by
    ring
  rw [hfac, hr, h1, h2]
  ring

end ECDLP.R276J0
