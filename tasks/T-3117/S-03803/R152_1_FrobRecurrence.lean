import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R152.1: Universal Weil Frobenius Trace Recurrence
Over any commutative ring `R`, if `pi1 + pi2 = t` and `pi1 * pi2 = p`, then
`pi1^(n+2) + pi2^(n+2) = t * (pi1^(n+1) + pi2^(n+1)) - p * (pi1^n + pi2^n)`.
-/

theorem frobenius_trace_recurrence {R : Type*} [CommRing R] (pi1 pi2 t p : R) (n : ℕ)
    (ht : pi1 + pi2 = t) (hp : pi1 * pi2 = p) :
    pi1 ^ (n + 2) + pi2 ^ (n + 2) =
      t * (pi1 ^ (n + 1) + pi2 ^ (n + 1)) - p * (pi1 ^ n + pi2 ^ n) := by
  rw [← ht, ← hp]
  ring
