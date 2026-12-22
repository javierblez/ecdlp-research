import Mathlib.Tactic

namespace CDHPolarScalar

theorem cdh_polarization_scalar {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 2 - x ^ 2 - y ^ 2 = 2 * x * y := by
  ring

end CDHPolarScalar
