import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R171.1: Admissible Short-Weierstrass Isomorphism (x, y) -> (u^2*x, u^3*y)
Over any commutative ring `R`, if `y^2 = x^3 + a*x + b`, then
`(u^3*y)^2 = (u^2*x)^3 + (u^4*a)*(u^2*x) + (u^6*b)`.
-/

theorem weierstrass_admissible_iso {R : Type*} [CommRing R] (a b x y u : R)
    (hcur : y ^ 2 = x ^ 3 + a * x + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x) + (u ^ 6 * b) := by
  calc (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
    _ = u ^ 6 * (x ^ 3 + a * x + b) := by rw [hcur]
    _ = (u ^ 2 * x) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x) + (u ^ 6 * b) := by ring
