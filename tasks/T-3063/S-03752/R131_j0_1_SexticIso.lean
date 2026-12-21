import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R131_j0.1: j=0 Sextic Isomorphism E_b -> E_{b*u^6}
Over any commutative ring `R`, `(x, y) ↦ (u^2 * x, u^3 * y)` maps every point
on `y^2 = x^3 + b` onto `Y^2 = X^3 + b * u^6`.
-/

theorem j0_sextic_isomorphism {R : Type*} [CommRing R] (b u x y : R)
    (h : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b * u ^ 6 := by
  calc (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
    _ = u ^ 6 * (x ^ 3 + b) := by rw [h]
    _ = (u ^ 2 * x) ^ 3 + b * u ^ 6 := by ring
