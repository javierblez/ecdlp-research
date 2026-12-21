import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# R125.3: Eisenstein Lattice Norm Upper Bound <= 3*B^2
Over `ℤ`, if `a^2 <= B^2` and `b^2 <= B^2`, then the j = 0 Eisenstein norm satisfies
`a^2 - a * b + b^2 <= 3 * B^2`.
-/

theorem glv_eisenstein_norm_bound
    (a b B : ℤ) (ha : a ^ 2 ≤ B ^ 2) (hb : b ^ 2 ≤ B ^ 2) :
    a ^ 2 - a * b + b ^ 2 ≤ 3 * B ^ 2 := by
  have hsq : 0 ≤ (a + b) ^ 2 := sq_nonneg (a + b)
  have h1 : 2 * (a ^ 2 - a * b + b ^ 2) = 3 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 := by ring
  linarith
