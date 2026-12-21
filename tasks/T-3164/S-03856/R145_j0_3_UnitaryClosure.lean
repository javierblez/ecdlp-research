import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R145_j0.3: Cyclotomic Unitary Subgroup Multiplicative Closure
Over any commutative ring `R`, if `a^2 - v*b^2 = 1` and `c^2 - v*d^2 = 1`, then
`(a*c + v*b*d)^2 - v*(a*d + b*c)^2 = 1`.
-/

theorem fp12_unitary_mul_closure {R : Type*} [CommRing R] (a b c d v : R)
    (hu1 : a ^ 2 - v * b ^ 2 = 1) (hu2 : c ^ 2 - v * d ^ 2 = 1) :
    (a * c + v * b * d) ^ 2 - v * (a * d + b * c) ^ 2 = 1 := by
  calc (a * c + v * b * d) ^ 2 - v * (a * d + b * c) ^ 2
      = (a ^ 2 - v * b ^ 2) * (c ^ 2 - v * d ^ 2) := by ring
    _ = 1 * 1 := by rw [hu1, hu2]
    _ = 1 := by ring
