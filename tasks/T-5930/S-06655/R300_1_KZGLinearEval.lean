import Mathlib.Tactic

namespace ECDLP.R300

/-- KZG polynomial remainder factor theorem for degree-2 and degree-3 polynomials `f(X) - f(z) = (X - z) * q(X)`. -/
theorem kzg_poly_factor {R : Type*} [CommRing R] (a0 a1 a2 a3 X z : R) :
    ((a0 + a1 * X + a2 * X ^ 2) - (a0 + a1 * z + a2 * z ^ 2) =
      (X - z) * (a1 + a2 * (X + z))) ∧
    ((a0 + a1 * X + a2 * X ^ 2 + a3 * X ^ 3) - (a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3) =
      (X - z) * (a1 + a2 * (X + z) + a3 * (X ^ 2 + X * z + z ^ 2))) := by
  constructor <;> ring

end ECDLP.R300
