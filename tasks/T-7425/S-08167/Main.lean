import Mathlib

namespace ECDLP.R323

/-- H2: projective `a_24` doubling identity for Montgomery curves.

For any commutative ring `R`, coefficients `A, a24 : R` and projective
coordinates `X, Z : R`, if `4 * a24 = A + 2`, then with
`E = (X + Z)^2 - (X - Z)^2 = 4 * X * Z` we have
`E * ((X - Z)^2 + a24 * E) = 4 * X * Z * (X^2 + A * X * Z + Z^2)`.
This is the algebraic core of the `x`-only Montgomery doubling formula
`Z_{2P} = E * ((X - Z)^2 + a24 * E)` (with `a24 = (A + 2) / 4`), in
particular `a24 = 121666` for Curve25519 (`A = 486662`). -/
theorem H2 (R : Type*) [CommRing R] (A a24 X Z : R)
    (h : 4 * a24 = A + 2) :
    ((X + Z) ^ 2 - (X - Z) ^ 2) *
      ((X - Z) ^ 2 + a24 * ((X + Z) ^ 2 - (X - Z) ^ 2)) =
      4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) := by
  have hE : (X + Z) ^ 2 - (X - Z) ^ 2 = 4 * X * Z := by ring
  rw [hE]
  calc
    4 * X * Z * ((X - Z) ^ 2 + a24 * (4 * X * Z))
        = 4 * X * Z * (X - Z) ^ 2 + (4 * a24) * (4 * X ^ 2 * Z ^ 2) := by ring
    _ = 4 * X * Z * (X - Z) ^ 2 + (A + 2) * (4 * X ^ 2 * Z ^ 2) := by rw [h]
    _ = 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) := by ring

end ECDLP.R323
