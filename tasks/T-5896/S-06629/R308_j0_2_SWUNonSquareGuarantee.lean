import Mathlib.Tactic

namespace ECDLP.R308J0

/-- RFC 9380 SWU constant-time square guarantee: if `g(x1) = Z * s^2`, then `g(x2) = (Z^2 * u^3 * s)^2`. -/
theorem j0_swu_square_guarantee {R : Type*} [CommRing R]
    (Z u s g1 g2 : R)
    (hg : g2 = (Z * u ^ 2) ^ 3 * g1)
    (hns : g1 = Z * s ^ 2) :
    g2 = (Z ^ 2 * u ^ 3 * s) ^ 2 := by
  rw [hg, hns]
  ring

end ECDLP.R308J0
