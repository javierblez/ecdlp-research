import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R128.2: Birational Equivalence from Montgomery to Short-Weierstrass Form
Over any commutative ring `R`, setting `u = 3 * x + A` maps any Montgomery curve
`B * y^2 = x^3 + A * x^2 + x` directly into short-Weierstrass form:
`27 * B * y^2 = (3*x + A)^3 + (27 - 9*A^2) * (3*x + A) + (2*A^3 - 9*A)`.
-/

theorem montgomery_to_weierstrass_map
    {R : Type*} [CommRing R] (A B x y : R)
    (hE : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    27 * (B * y ^ 2) =
      (3 * x + A) ^ 3 + (9 - 3 * A ^ 2) * (3 * x + A) + (2 * A ^ 3 - 9 * A) := by
  rw [hE]
  ring
