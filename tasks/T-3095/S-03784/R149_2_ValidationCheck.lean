import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R149.2: On-Curve Validation Strictly Rejects Every Invalid Curve b' ≠ b
Over any commutative ring `R`, if `(x, y)` lies on `y^2 = x^3 + a*x + b'`
with `b' ≠ b`, then `y^2 ≠ x^3 + a*x + b`.
-/

theorem on_curve_validation_rejects_shift {R : Type*} [CommRing R]
    (a b b' x y : R)
    (hcur : y ^ 2 = x ^ 3 + a * x + b') (hne : b' ≠ b) :
    y ^ 2 ≠ x ^ 3 + a * x + b := by
  intro heq
  apply hne
  have h1 : x ^ 3 + a * x + b' = x ^ 3 + a * x + b := hcur.symm.trans heq
  exact add_left_cancel h1
