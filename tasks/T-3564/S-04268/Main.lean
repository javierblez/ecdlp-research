import Mathlib

namespace EcdlpJ0Disc

/-- Short-Weierstrass discriminant `-16 * (4*a^3 + 27*b^2)`. -/
def disc_sw {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a^3 + 27 * b^2)

/-- Weight-12 scaling of the j=0 short-Weierstrass discriminant under
`b -> u^6 * b`. -/
theorem j0_discriminant_weight12 {R : Type*} [CommRing R] (u b : R) :
    disc_sw 0 (u^6 * b) = u^12 * disc_sw 0 b := by
  unfold disc_sw
  ring

/-- Integer specialization matching `disc_sw : Int -> Int -> Int`. -/
example (u b : ℤ) : disc_sw 0 (u^6 * b) = u^12 * disc_sw 0 b :=
  j0_discriminant_weight12 u b

end EcdlpJ0Disc
