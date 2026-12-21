import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R132_j0.3: Eisenstein Conjugate Trace (a + b*lam) + (a + b*lam^2) = 2*a - b
Over any commutative ring `R` with `lam^2 + lam + 1 = 0`, the trace of the
endomorphism `a + b*lam` equals `2*a - b`.
-/

theorem eisenstein_conjugate_trace {R : Type*} [CommRing R] (lam a b : R)
    (h : lam ^ 2 + lam + 1 = 0) :
    (a + b * lam) + (a + b * lam ^ 2) = 2 * a - b := by
  calc (a + b * lam) + (a + b * lam ^ 2)
      = 2 * a - b + b * (lam ^ 2 + lam + 1) := by ring
    _ = 2 * a - b + b * 0 := by rw [h]
    _ = 2 * a - b := by ring
