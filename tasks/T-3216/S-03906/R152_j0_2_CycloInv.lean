import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R152_j0.2: Cyclotomic Unitary Free-Conjugation Inversion
Over any commutative ring `R`, if `w^2 = v` and `a^2 - v*b^2 = 1`, then
`(a + b*w) * (a - b*w) = 1`.
-/

theorem cyclotomic_unitary_conj_inv {R : Type*} [CommRing R] (a b w v : R)
    (hw : w ^ 2 = v) (hu : a ^ 2 - v * b ^ 2 = 1) :
    (a + b * w) * (a - b * w) = 1 := by
  calc (a + b * w) * (a - b * w) = a ^ 2 - w ^ 2 * b ^ 2 := by ring
    _ = a ^ 2 - v * b ^ 2 := by rw [hw]
    _ = 1 := hu
