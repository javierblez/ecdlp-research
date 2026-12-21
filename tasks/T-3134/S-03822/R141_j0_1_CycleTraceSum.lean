import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R141_j0.1: Pasta 2-Cycle Frobenius Trace Sum tP + tV = 2
Over any commutative ring `R`, if `q = p + 1 - tP` and `p = q + 1 - tV`,
then `tP + tV = 2`.
-/

theorem pasta_2cycle_trace_sum {R : Type*} [CommRing R] (p q tP tV : R)
    (hq : q = p + 1 - tP) (hp : p = q + 1 - tV) :
    tP + tV = 2 := by
  calc tP + tV = (p + 1 - q) + (q + 1 - p) - (p + 1 - tP - q) - (q + 1 - tV - p) := by ring
    _ = (p + 1 - q) + (q + 1 - p) - (p + 1 - tP - (p + 1 - tP)) -
          (q + 1 - tV - (q + 1 - tV)) := by rw [← hq, ← hp]
    _ = 2 := by ring
