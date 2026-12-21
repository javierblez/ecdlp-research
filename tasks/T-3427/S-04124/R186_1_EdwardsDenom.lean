import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R186.1: Twisted Edwards Completeness Denominator Product Identity
Proves over any `CommRing R` that
`(1 + d*x1*x2*y1*y2) * (1 - d*x1*x2*y1*y2) = 1 - d^2 * (x1*x2*y1*y2)^2`.
-/

theorem twisted_edwards_denom_prod {R : Type*} [CommRing R] (d x1 y1 x2 y2 : R) :
    (1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2) =
      1 - d ^ 2 * (x1 * x2 * y1 * y2) ^ 2 := by
  ring
