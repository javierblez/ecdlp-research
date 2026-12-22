import Mathlib.Tactic

namespace ECDLP.R274J0

/-- Forward birational map from the Fermat cubic `u^3 + v^3 = c` to the projective j=0
    Weierstrass curve `Y^2 * Z = X^3 - 432 * c^2 * Z^3` via `X = 12*c`, `Y = 36*c*(u - v)`, `Z = u + v`. -/
theorem j0_fermat_to_weierstrass {R : Type*} [CommRing R]
    (u v c : R)
    (hf : u ^ 3 + v ^ 3 = c) :
    (36 * c * (u - v)) ^ 2 * (u + v) = (12 * c) ^ 3 - 432 * c ^ 2 * (u + v) ^ 3 := by
  linear_combination 1728 * c ^ 2 * hf

end ECDLP.R274J0
