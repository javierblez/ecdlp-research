import Mathlib.Tactic.Ring

namespace B02A_1

/-- Division-free isomorphism from Montgomery curve `B*y^2 = x^3 + A*x^2 + x` to
    short Weierstrass curve `Y^2 = X^3 + a*X + b` via `X = 9*B*x + 3*A*B`, `Y = 27*B^2*y`. -/
theorem montgomery_to_weierstrass {R : Type*} [CommRing R] (A B x y : R)
    (h : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    let X := 9 * B * x + 3 * A * B
    let Y := 27 * B ^ 2 * y
    let a := 27 * (3 - A ^ 2) * B ^ 2
    let b := 27 * A * (2 * A ^ 2 - 9) * B ^ 3
    Y ^ 2 = X ^ 3 + a * X + b := by
  dsimp only
  calc
    (27 * B ^ 2 * y) ^ 2 = 729 * B ^ 3 * (B * y ^ 2) := by ring
    _ = 729 * B ^ 3 * (x ^ 3 + A * x ^ 2 + x) := by rw [h]
    _ = (9 * B * x + 3 * A * B) ^ 3 +
        27 * (3 - A ^ 2) * B ^ 2 * (9 * B * x + 3 * A * B) +
        27 * A * (2 * A ^ 2 - 9) * B ^ 3 := by ring

/-- Exact discriminant transfer: `4*a^3 + 27*b^2 = 27^4 * B^6 * (4 - A^2)`, showing
    short-Weierstrass smoothness matches Montgomery non-singularity `B ≠ 0 ∧ A^2 ≠ 4`. -/
theorem montgomery_weierstrass_disc {R : Type*} [CommRing R] (A B : R) :
    let a := 27 * (3 - A ^ 2) * B ^ 2
    let b := 27 * A * (2 * A ^ 2 - 9) * B ^ 3
    4 * a ^ 3 + 27 * b ^ 2 = 531441 * B ^ 6 * (4 - A ^ 2) := by
  dsimp only
  ring

end B02A_1
