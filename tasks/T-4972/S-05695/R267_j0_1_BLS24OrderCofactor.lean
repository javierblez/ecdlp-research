import Mathlib.Tactic

namespace ECDLP.R267J0

/-- BLS24 (Barreto-Lynn-Scott k=24, j=0, 192-bit security) exact group-order cofactor identity:
    given `3 * p = (u - 1)^2 * r + 3 * u` and `t = u + 1`,
    we have `3 * (p + 1 - t) = (u - 1)^2 * r`. -/
theorem bls24_order_cofactor {R : Type*} [CommRing R]
    (u p t r : R)
    (hp : 3 * p = (u - 1) ^ 2 * r + 3 * u)
    (ht : t = u + 1) :
    3 * (p + 1 - t) = (u - 1) ^ 2 * r := by
  linear_combination hp - 3 * ht

end ECDLP.R267J0
