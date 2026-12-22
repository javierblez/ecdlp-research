import Mathlib.Tactic

namespace ECDLP.R338J0

/-- Exact SWU quadratic-character flip identity: `g2 = Z^3 * u^6 * g1` implies `g1 * g2 = Z * (Z * u^3 * g1)^2`. -/
theorem j0_swu_legendre_flip {R : Type*} [CommRing R] (Z u g1 g2 : R)
    (h : g2 = Z ^ 3 * u ^ 6 * g1) : g1 * g2 = Z * (Z * u ^ 3 * g1) ^ 2 := by
  subst h
  ring

end ECDLP.R338J0
