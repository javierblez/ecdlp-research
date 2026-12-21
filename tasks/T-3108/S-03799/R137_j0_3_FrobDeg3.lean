import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R137_j0.3: Degree-3 Frobenius Trace Identity pi1^3 + pi2^3 = t^3 - 3*p*t
Over any commutative ring `R`, if `pi1 + pi2 = t` and `pi1 * pi2 = p`, then
`pi1^3 + pi2^3 = t^3 - 3*p*t`.
-/

theorem frobenius_deg3_trace {R : Type*} [CommRing R] (pi1 pi2 t p : R)
    (ht : pi1 + pi2 = t) (hp : pi1 * pi2 = p) :
    pi1 ^ 3 + pi2 ^ 3 = t ^ 3 - 3 * p * t := by
  calc pi1 ^ 3 + pi2 ^ 3
      = (pi1 + pi2) ^ 3 - 3 * (pi1 * pi2) * (pi1 + pi2) := by ring
    _ = t ^ 3 - 3 * p * t := by rw [ht, hp]
