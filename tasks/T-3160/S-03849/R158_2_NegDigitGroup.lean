import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

/-!
# R158.2: Signed-Digit Double-and-Add/Subtract Group Step
Over any `AddCommGroup G`, `(2 * m + d) • P = 2 • (m • P) + d • P`.
-/

theorem signed_digit_group_step {G : Type*} [AddCommGroup G]
    (P : G) (m d : ℤ) :
    (2 * m + d) • P = 2 • (m • P) + d • P := by
  have h2 : 2 * m = m + m := by ring
  rw [h2, add_zsmul, add_zsmul, two_nsmul]
