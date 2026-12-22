import Mathlib.Tactic

namespace ShamirLagrangeScalar

theorem shamir_3of3_lagrange_zero {R : Type*} [CommRing R] (s a1 a2 : R) :
    3 * (s + a1 + a2) - 3 * (s + 2 * a1 + 4 * a2) + (s + 3 * a1 + 9 * a2) = s := by
  ring

end ShamirLagrangeScalar
