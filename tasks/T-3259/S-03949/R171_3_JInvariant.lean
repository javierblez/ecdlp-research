import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R171.3: Weight-0 j-Invariant Invariance Under Admissible Isomorphism
Over any commutative ring `R`,
`(1728 * (4*(u^4*a)^3)) * (4*a^3 + 27*b^2) = (1728 * (4*a^3)) * (4*(u^4*a)^3 + 27*(u^6*b)^2)`.
-/

theorem weierstrass_j_invariant_weight0 {R : Type*} [CommRing R] (a b u : R) :
    (1728 * (4 * (u ^ 4 * a) ^ 3)) * (4 * a ^ 3 + 27 * b ^ 2) =
    (1728 * (4 * a ^ 3)) * (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) := by
  ring
