import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R150_j0.2: Sparse Miller-Loop Chord Line & Endpoint Vanishing
Over any commutative ring `R`, the sparse chord line
`(x2 - x1)*yQ - (y2 - y1)*xQ + (x1*y2 - x2*y1)` equals the point-slope form
and vanishes identically at both `(x1, y1)` and `(x2, y2)`.
-/

theorem ate_miller_sparse_chord {R : Type*} [CommRing R] (x1 y1 x2 y2 xQ yQ : R) :
    ((x2 - x1) * (yQ - y1) - (y2 - y1) * (xQ - x1) =
     (x2 - x1) * yQ - (y2 - y1) * xQ + (x1 * y2 - x2 * y1)) ∧
    ((x2 - x1) * y1 - (y2 - y1) * x1 + (x1 * y2 - x2 * y1) = 0) ∧
    ((x2 - x1) * y2 - (y2 - y1) * x2 + (x1 * y2 - x2 * y1) = 0) := by
  refine ⟨by ring, by ring, by ring⟩
