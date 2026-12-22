import Mathlib.Tactic

namespace ECDLP.R275

/-- Exact KZG cubic polynomial quotient-remainder identity `f(x) - f(z) = (x - z) * q(x, z)`. -/
theorem kzg_cubic_quotient {R : Type*} [CommRing R]
    (a0 a1 a2 a3 x z : R) :
    (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3) - (a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3) =
      (x - z) * (a1 + a2 * (x + z) + a3 * (x ^ 2 + x * z + z ^ 2)) := by
  ring

end ECDLP.R275
