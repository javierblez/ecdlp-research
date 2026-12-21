import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R152_j0.3: Cyclotomic Unitary Squaring Identity
Over any commutative ring `R`, if `w^2 = v` and `a^2 - v*b^2 = 1`, then
`(a + b*w)^2 = (2*a^2 - 1) + (2*a*b)*w`.
-/

theorem cyclotomic_unitary_square {R : Type*} [CommRing R] (a b w v : R)
    (hw : w ^ 2 = v) (hu : a ^ 2 - v * b ^ 2 = 1) :
    (a + b * w) ^ 2 = (2 * a ^ 2 - 1) + (2 * a * b) * w := by
  calc (a + b * w) ^ 2 = a ^ 2 + w ^ 2 * b ^ 2 + (2 * a * b) * w := by ring
    _ = a ^ 2 + v * b ^ 2 + (2 * a * b) * w := by rw [hw]
    _ = (2 * a ^ 2 - (a ^ 2 - v * b ^ 2)) + (2 * a * b) * w := by ring
    _ = (2 * a ^ 2 - 1) + (2 * a * b) * w := by rw [hu]
