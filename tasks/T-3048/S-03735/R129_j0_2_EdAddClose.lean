import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R129.2: Twisted Edwards Brahmagupta-Fibonacci Norm Composition Law
Over any commutative ring `R`, if `(x1, y1)` and `(x2, y2)` lie on `a*x^2 + y^2 = 1 + d*x^2*y^2`,
then the unified Edwards addition numerators `Nx = x1*y2 + y1*x2`, `Ny = y1*y2 - a*x1*x2`
satisfy `a * Nx^2 + Ny^2 = (1 + d * x1^2 * y1^2) * (1 + d * x2^2 * y2^2)`.
-/

theorem edwards_brahmagupta_norm
    {R : Type*} [CommRing R] (a d x1 y1 x2 y2 : R)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    a * (x1 * y2 + y1 * x2) ^ 2 + (y1 * y2 - a * x1 * x2) ^ 2 =
      (1 + d * x1 ^ 2 * y1 ^ 2) * (1 + d * x2 ^ 2 * y2 ^ 2) := by
  calc a * (x1 * y2 + y1 * x2) ^ 2 + (y1 * y2 - a * x1 * x2) ^ 2
      = (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) := by ring
    _ = (1 + d * x1 ^ 2 * y1 ^ 2) * (1 + d * x2 ^ 2 * y2 ^ 2) := by rw [h1, h2]
