import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R145_j0.2: Granger-Scott Cyclotomic Squaring Identity
Over any commutative ring `R`, if `a^2 - v*b^2 = 1` and `w^2 = v`, then
`(a + b*w)^2 = (2*a^2 - 1) + (2*a*b)*w`.
-/

theorem fp12_cyclotomic_square {R : Type*} [CommRing R] (a b v w : R)
    (hu : a ^ 2 - v * b ^ 2 = 1) (hw : w ^ 2 = v) :
    (a + b * w) ^ 2 = (2 * a ^ 2 - 1) + (2 * a * b) * w := by
  calc (a + b * w) ^ 2 = (a ^ 2 + w ^ 2 * b ^ 2) + (2 * a * b) * w := by ring
    _ = (a ^ 2 + v * b ^ 2) + (2 * a * b) * w := by rw [hw]
    _ = (2 * a ^ 2 - (a ^ 2 - v * b ^ 2)) + (2 * a * b) * w := by ring
    _ = (2 * a ^ 2 - 1) + (2 * a * b) * w := by rw [hu]
