import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R164_j0.1: Miller Tangent Line-Function Evaluation & Zero-at-Tangency
Proves over any `CommRing R` that the Miller tangent line function
`l_{P,P}(Q) = (yQ - yP) - lam * (xQ - xP)` separates into
`(yQ - lam * xQ) - (yP - lam * xP)` and vanishes identically at `Q = P`.
-/

theorem miller_tangent_line_eval {R : Type*} [CommRing R] (xP yP xQ yQ lam : R) :
    ((yQ - yP) - lam * (xQ - xP) = (yQ - lam * xQ) - (yP - lam * xP)) ∧
    ((yP - yP) - lam * (xP - xP) = 0) := by
  constructor <;> ring
