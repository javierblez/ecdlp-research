import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R129_j0.3: Complete Twisted Edwards Unified Addition Commutativity
Over any commutative ring `R`, the unified Twisted Edwards addition numerators
`x1*y2 + y1*x2`, `y1*y2 - a*x1*x2` and denominator shift `d*x1*x2*y1*y2` are
strictly symmetric under `(x1, y1) <-> (x2, y2)`.
-/

theorem edwards_addition_commutativity {R : Type*} [CommRing R]
    (a d x1 y1 x2 y2 : R) :
    (x1 * y2 + y1 * x2 = x2 * y1 + y2 * x1) ∧
    (y1 * y2 - a * x1 * x2 = y2 * y1 - a * x2 * x1) ∧
    (d * x1 * x2 * y1 * y2 = d * x2 * x1 * y2 * y1) := by
  exact ⟨by ring, by ring, by ring⟩
