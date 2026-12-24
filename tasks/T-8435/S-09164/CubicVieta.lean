import Mathlib.Tactic

/-!
# Proposal companion: cubic polynomial factorization, Vieta relations, and Newton power sums

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) over a commutative ring
`R` for monic cubics and their three roots.
-/

namespace ECDLP.CubicAlgebra

/-- **Factor expansion / Vieta relations:** expanding
`(X - r1)(X - r2)(X - r3)` gives the elementary symmetric coefficients. -/
theorem cubic_factor_expansion {R : Type*} [CommRing R] (r1 r2 r3 X : R) :
    (X - r1) * (X - r2) * (X - r3) =
      X ^ 3 - (r1 + r2 + r3) * X ^ 2 +
        (r1 * r2 + r1 * r3 + r2 * r3) * X - r1 * r2 * r3 := by
  ring

/-- **Newton power sums for three variables:** the second and third power
sums expressed in terms of the elementary symmetric polynomials. -/
theorem cubic_power_sums {R : Type*} [CommRing R] (r1 r2 r3 : R) :
    r1 ^ 2 + r2 ^ 2 + r3 ^ 2 =
        (r1 + r2 + r3) ^ 2 - 2 * (r1 * r2 + r1 * r3 + r2 * r3) ∧
      r1 ^ 3 + r2 ^ 3 + r3 ^ 3 =
        (r1 + r2 + r3) ^ 3 -
          3 * (r1 + r2 + r3) * (r1 * r2 + r1 * r3 + r2 * r3) +
          3 * (r1 * r2 * r3) := by
  constructor <;> ring

/-- **Synthetic division identity** for a monic cubic at a candidate root `r`. -/
theorem synthetic_division {R : Type*} [CommRing R]
    (a b c r X : R) :
    X ^ 3 + a * X ^ 2 + b * X + c =
      (X - r) * (X ^ 2 + (a + r) * X + (b + a * r + r ^ 2)) +
        (r ^ 3 + a * r ^ 2 + b * r + c) := by
  ring

/-- If `r` is a root of the monic cubic, the cubic factors as `(X-r)*Q(X)`
with explicit quadratic quotient. -/
theorem cubic_root_factor {R : Type*} [CommRing R]
    (a b c r X : R)
    (hroot : r ^ 3 + a * r ^ 2 + b * r + c = 0) :
    X ^ 3 + a * X ^ 2 + b * X + c =
      (X - r) * (X ^ 2 + (a + r) * X + (b + a * r + r ^ 2)) := by
  rw [synthetic_division a b c r X, hroot, add_zero]

end ECDLP.CubicAlgebra
