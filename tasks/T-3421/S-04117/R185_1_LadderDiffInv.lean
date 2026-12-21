import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R185.1: Montgomery Ladder Constant-Difference Invariant
Proves over any `CommRing R` that both bit-0 (`2k, 2k+1`) and bit-1 (`2k+1, 2k+2`)
Montgomery ladder steps preserve unit difference `(R1 - R0 = P)`.
-/

theorem montgomery_ladder_diff_inv {R : Type*} [CommRing R] (k : R) :
    ((2 * k + 1) - (2 * k) = 1) ∧ ((2 * k + 2) - (2 * k + 1) = 1) := by
  constructor <;> ring
