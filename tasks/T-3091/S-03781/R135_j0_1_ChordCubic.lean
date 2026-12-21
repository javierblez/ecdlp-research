import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R135_j0.1: j=0 Chord Vieta Sum & Secant Factorization Identity
Over any commutative ring `R`, for two points `(x1, y1), (x2, y2)` on `y^2 = x^3 + b`,
`(x2 - x1) * (x1^2 + x1*x2 + x2^2) = (y2 - y1) * (y2 + y1)` and `x1 + x2 + (lam^2 - x1 - x2) = lam^2`.
-/

theorem j0_chord_vieta_sum {R : Type*} [CommRing R] (b x1 y1 x2 y2 lam : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    ((x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2) = (y2 - y1) * (y2 + y1)) ∧
    (x1 + x2 + (lam ^ 2 - x1 - x2) = lam ^ 2) := by
  constructor
  · calc (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2)
        = (x2 ^ 3 + b) - (x1 ^ 3 + b) := by ring
      _ = y2 ^ 2 - y1 ^ 2 := by rw [← h2, ← h1]
      _ = (y2 - y1) * (y2 + y1) := by ring
  · ring
