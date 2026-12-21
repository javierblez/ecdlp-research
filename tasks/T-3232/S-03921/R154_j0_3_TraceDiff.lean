import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R154_j0.3: Trace-Frobenius Difference Identity (BW6-761)
Over any commutative ring `R`, `(t^2 - t + 1) - (p^2 - p + 1) = (t - p) * (t + p - 1)`.
-/

theorem bw6_trace_frob_diff {R : Type*} [CommRing R] (p t : R) :
    (t ^ 2 - t + 1) - (p ^ 2 - p + 1) = (t - p) * (t + p - 1) := by
  ring
