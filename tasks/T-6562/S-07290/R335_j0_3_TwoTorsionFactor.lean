import Mathlib.Tactic

namespace ECDLP.R335J0

/-- Exact 2-torsion cubic factorization and discriminant `-3*r^2` governing full `E(F_p)[2]` splitting on `j = 0`. -/
theorem j0_two_torsion_factor {R : Type*} [CommRing R] (x r : R) :
    x ^ 3 - r ^ 3 = (x - r) * (x ^ 2 + r * x + r ^ 2) ∧
    (2 * x + r) ^ 2 + 3 * r ^ 2 = 4 * (x ^ 2 + r * x + r ^ 2) := by
  constructor <;> ring

end ECDLP.R335J0
