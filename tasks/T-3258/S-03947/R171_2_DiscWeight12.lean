import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R171.2: Weight-12 Modular Transformation of Weierstrass Discriminant
Over any commutative ring `R`,
`-16 * (4*(u^4*a)^3 + 27*(u^6*b)^2) = u^12 * (-16 * (4*a^3 + 27*b^2))`.
-/

theorem weierstrass_disc_weight12 {R : Type*} [CommRing R] (a b u : R) :
    -16 * (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) =
    u ^ 12 * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  ring
