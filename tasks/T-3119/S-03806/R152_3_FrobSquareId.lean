import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R152.3: Cubic Frobenius Characteristic Reduction
Over any commutative ring `R`, if `pi^2 = t*pi - p`, then
`pi^3 = (t^2 - p)*pi - t*p`.
-/

theorem frobenius_cubic_reduction {R : Type*} [CommRing R] (pi t p : R)
    (h : pi ^ 2 = t * pi - p) :
    pi ^ 3 = (t ^ 2 - p) * pi - t * p := by
  calc pi ^ 3 = pi * pi ^ 2 := by ring
    _ = pi * (t * pi - p) := by rw [h]
    _ = t * pi ^ 2 - p * pi := by ring
    _ = t * (t * pi - p) - p * pi := by rw [h]
    _ = (t ^ 2 - p) * pi - t * p := by ring
