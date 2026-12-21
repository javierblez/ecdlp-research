import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

/-!
# R145.3: Pollard Kangaroo Additive Walk-Step Preservation
Over any `AddCommGroup G`, consecutive Kangaroo jumps of sizes `s1, s2` from
`X0` preserve the walk invariant `(X0 + s1 • P) + s2 • P = X0 + (s1 + s2) • P`.
-/

theorem kangaroo_walk_step_preservation {G : Type*} [AddCommGroup G]
    (X0 P : G) (s1 s2 : ℤ) :
    (X0 + s1 • P) + s2 • P = X0 + (s1 + s2) • P := by
  rw [add_zsmul]
  abel
