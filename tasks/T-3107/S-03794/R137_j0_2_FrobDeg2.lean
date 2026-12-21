import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R137_j0.2: Frobenius Degree-2 Weil Extension Law #E(F_{p^2}) = #E(F_p) * #E'(F_p)
Over any commutative ring `R`, if `pi1 + pi2 = t` and `pi1 * pi2 = p`, then
`(pi1^2 - 1) * (pi2^2 - 1) = (p + 1 - t) * (p + 1 + t)`.
-/

theorem frobenius_deg2_norm {R : Type*} [CommRing R] (pi1 pi2 t p : R)
    (ht : pi1 + pi2 = t) (hp : pi1 * pi2 = p) :
    (pi1 ^ 2 - 1) * (pi2 ^ 2 - 1) = (p + 1 - t) * (p + 1 + t) := by
  calc (pi1 ^ 2 - 1) * (pi2 ^ 2 - 1)
      = (pi1 * pi2 + 1 - (pi1 + pi2)) * (pi1 * pi2 + 1 + (pi1 + pi2)) := by ring
    _ = (p + 1 - t) * (p + 1 + t) := by rw [hp, ht]
