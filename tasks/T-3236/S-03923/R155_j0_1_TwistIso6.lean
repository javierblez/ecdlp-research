import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R155_j0.1: j=0 6th-Power Curve Isomorphism E_b ≅ E_{u^6 * b}
Over any commutative ring `R`, if `y^2 = x^3 + b`, then
`(u^3 * y)^2 = (u^2 * x)^3 + u^6 * b`.
-/

theorem j0_sixth_power_twist_iso {R : Type*} [CommRing R] (b x y u : R)
    (hcur : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by
  calc (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
    _ = u ^ 6 * (x ^ 3 + b) := by rw [hcur]
    _ = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by ring
