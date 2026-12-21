import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R139_j0.3: Barreto-Naehrig Quadratic Twist Order Polynomial
Over any commutative ring `R`, `p(u) + 1 + t(u) = 36*u^4 + 36*u^3 + 30*u^2 + 6*u + 3`.
-/

theorem bn_quadratic_twist_order {R : Type*} [CommRing R] (u : R) :
    (36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) + 1 + (6 * u ^ 2 + 1) =
      36 * u ^ 4 + 36 * u ^ 3 + 30 * u ^ 2 + 6 * u + 3 := by
  ring
