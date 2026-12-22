import Mathlib.Tactic

namespace ECDLP.R340J0

/-- Exact Miller tangent-line doubling cubic intersection identity on `j = 0` (`x3 = m^2 - 2*x0`). -/
theorem j0_miller_tangent_vieta {R : Type*} [CommRing R] (x x0 m : R) :
    let x3 := m ^ 2 - 2 * x0
    (x - x0) ^ 2 * (x - x3) =
      x ^ 3 - m ^ 2 * x ^ 2 + (2 * m ^ 2 * x0 - 3 * x0 ^ 2) * x - x0 ^ 2 * (m ^ 2 - 2 * x0) := by
  dsimp only
  ring

end ECDLP.R340J0
