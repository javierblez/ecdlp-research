import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# R125.2: Positive-Definiteness of the j = 0 CM Eisenstein Lattice Norm
Over `ℤ`, the Eisenstein norm `N(a + b*w) = a^2 - a*b + b^2` satisfies
`4 * (a^2 - a*b + b^2) = (2*a - b)^2 + 3 * b^2`, and hence `0 <= a^2 - a*b + b^2`.
-/

theorem glv_cm_norm_pos_def (a b : ℤ) :
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 ∧
    0 ≤ a ^ 2 - a * b + b ^ 2 := by
  have hid : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  refine ⟨hid, ?_⟩
  have h1 : 0 ≤ (2 * a - b) ^ 2 := sq_nonneg (2 * a - b)
  have h2 : 0 ≤ b ^ 2 := sq_nonneg b
  linarith
