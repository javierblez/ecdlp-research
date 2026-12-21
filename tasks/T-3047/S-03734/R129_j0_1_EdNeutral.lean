import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R129.1: Twisted Edwards Identity (0, 1) & Negation (-x, y) Closure
Over any commutative ring `R`, `(0, 1)` lies on `a * x^2 + y^2 = 1 + d * x^2 * y^2`,
and if `(x, y)` lies on the curve then `(-x, y)` also lies on the curve.
-/

theorem edwards_neutral_negation
    {R : Type*} [CommRing R] (a d x y : R)
    (hE : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    a * 0 ^ 2 + 1 ^ 2 = 1 + d * 0 ^ 2 * 1 ^ 2 ∧
    a * (-x) ^ 2 + y ^ 2 = 1 + d * (-x) ^ 2 * y ^ 2 := by
  constructor
  · ring
  · calc a * (-x) ^ 2 + y ^ 2 = a * x ^ 2 + y ^ 2 := by ring
      _ = 1 + d * x ^ 2 * y ^ 2 := hE
      _ = 1 + d * (-x) ^ 2 * y ^ 2 := by ring
