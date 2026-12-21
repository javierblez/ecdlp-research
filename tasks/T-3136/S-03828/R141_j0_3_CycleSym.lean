import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R141_j0.3: Pasta 2-Cycle Trace Symmetry Around 1
Over any commutative ring `R`, if `q = p + 1 - tP` and `p = q + 1 - tV`, then
`tP = 1 + (p - q)` and `tV = 1 - (p - q)`.
-/

theorem pasta_2cycle_trace_symmetry {R : Type*} [CommRing R] (p q tP tV : R)
    (hq : q = p + 1 - tP) (hp : p = q + 1 - tV) :
    tP = 1 + (p - q) ∧ tV = 1 - (p - q) := by
  constructor
  · calc tP = 1 + (p - (p + 1 - tP)) := by ring
      _ = 1 + (p - q) := by rw [← hq]
  · calc tV = 1 - ((q + 1 - tV) - q) := by ring
      _ = 1 - (p - q) := by rw [← hp]
