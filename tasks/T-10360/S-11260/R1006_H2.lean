import Mathlib

namespace ECDLP.R1006

/-- Exact fixed-point factorization for the G6-quotient doubling map
f_b(u) = u * (u - 8b)^3 / (64 * (u + b)^3).  It holds over any commutative ring. -/
theorem fixed_point_factorization (R : Type*) [CommRing R] (b u : R) :
    u * (u - 8 * b) ^ 3 - u * (64 * (u + b) ^ 3) =
      -9 * u * (u + 4 * b) * (7 * u ^ 2 - 4 * b * u + 16 * b ^ 2) := by
  ring

/-- Exact discriminant of the quadratic 7u^2 - 4bu + 16b^2. -/
theorem discriminant_identity (R : Type*) [CommRing R] (b : R) :
    (-4 * b) ^ 2 - 4 * 7 * (16 * b ^ 2) = -3 * (12 * b) ^ 2 := by
  ring

/-- Exact derivative numerator identity for f_b.  The extra denominator factor
(u + b)^2 is factored out; the remaining numerator is displayed in the statement. -/
theorem derivative_numerator_identity (R : Type*) [CommRing R] (b u : R) :
    ((u - 8 * b) ^ 3 + 3 * u * (u - 8 * b) ^ 2) * (u + b)
        - 3 * u * (u - 8 * b) ^ 3 =
      (u - 8 * b) ^ 2 * (u ^ 2 + 20 * b * u - 8 * b ^ 2) := by
  ring

/-- Combined statement of ECDLP.R1006.H2: all three polynomial identities. -/
theorem H2 (R : Type*) [CommRing R] (b u : R) :
    (u * (u - 8 * b) ^ 3 - u * (64 * (u + b) ^ 3) =
        -9 * u * (u + 4 * b) * (7 * u ^ 2 - 4 * b * u + 16 * b ^ 2)) ∧
      ((-4 * b) ^ 2 - 4 * 7 * (16 * b ^ 2) = -3 * (12 * b) ^ 2) ∧
      (((u - 8 * b) ^ 3 + 3 * u * (u - 8 * b) ^ 2) * (u + b)
          - 3 * u * (u - 8 * b) ^ 3 =
        (u - 8 * b) ^ 2 * (u ^ 2 + 20 * b * u - 8 * b ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

end ECDLP.R1006
