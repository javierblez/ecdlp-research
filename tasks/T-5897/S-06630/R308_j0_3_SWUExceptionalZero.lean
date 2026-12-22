import Mathlib.Tactic

namespace ECDLP.R308J0

/-- RFC 9380 SWU exceptional-case (`t^2 + t = 0`) fallback `x1 = B / (Z * A)` curve evaluation identity. -/
theorem j0_swu_exceptional_fallback {R : Type*} [CommRing R]
    (A B Z x1 : R)
    (hx : A * Z * x1 = B) :
    Z * (x1 ^ 3 + A * x1 + B) = Z * x1 ^ 3 + B * (Z + 1) := by
  linear_combination hx

end ECDLP.R308J0
