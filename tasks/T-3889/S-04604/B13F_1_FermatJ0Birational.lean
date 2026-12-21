import Mathlib.Tactic.Ring

namespace B13F_1

/-- Forward birational map from the Fermat `j = 0` cubic `X^3 + Y^3 = b*Z^3` (the `d = 0`
    Hessian curve) to short Weierstrass `v^2 = u^3 - 432*b^2` via `u = 12*b*Z/(X+Y)`,
    `v = 36*b*(X-Y)/(X+Y)` in cleared-denominator projective form over ANY `CommRing R`. -/
theorem fermat_j0_to_weierstrass {R : Type*} [CommRing R] (b X Y Z : R)
    (h : X ^ 3 + Y ^ 3 = b * Z ^ 3) :
    (36 * b * (X - Y)) ^ 2 * (X + Y) = (12 * b * Z) ^ 3 - 432 * b ^ 2 * (X + Y) ^ 3 := by
  calc
    (36 * b * (X - Y)) ^ 2 * (X + Y)
        = 1728 * b ^ 2 * (X ^ 3 + Y ^ 3) - 432 * b ^ 2 * (X + Y) ^ 3 := by ring
    _ = 1728 * b ^ 2 * (b * Z ^ 3) - 432 * b ^ 2 * (X + Y) ^ 3 := by rw [h]
    _ = (12 * b * Z) ^ 3 - 432 * b ^ 2 * (X + Y) ^ 3 := by ring

/-- Exact inverse birational map from `v^2 = u^3 - 432*b^2` back onto the Fermat `j = 0` cubic
    `X^3 + Y^3 = b*Z^3` via `(X, Y, Z) = (36*b + v, 36*b - v, 6*u)`. -/
theorem weierstrass_to_fermat_j0 {R : Type*} [CommRing R] (b u v : R)
    (h : v ^ 2 = u ^ 3 - 432 * b ^ 2) :
    (36 * b + v) ^ 3 + (36 * b - v) ^ 3 = b * (6 * u) ^ 3 := by
  calc
    (36 * b + v) ^ 3 + (36 * b - v) ^ 3
        = 216 * b * (v ^ 2 + 432 * b ^ 2) := by ring
    _ = 216 * b * ((u ^ 3 - 432 * b ^ 2) + 432 * b ^ 2) := by rw [h]
    _ = b * (6 * u) ^ 3 := by ring

end B13F_1
