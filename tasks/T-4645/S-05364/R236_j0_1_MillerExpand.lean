import Mathlib.Tactic

namespace J0MillerTangentExpand

theorem j0_miller_tangent_expand {R : Type*} [CommRing R] (xT yT xP yP : R) :
    2 * yT * (yP - yT) - 3 * xT ^ 2 * (xP - xT) =
    2 * yT * yP - 3 * xT ^ 2 * xP + (3 * xT ^ 3 - 2 * yT ^ 2) := by
  ring

end J0MillerTangentExpand
