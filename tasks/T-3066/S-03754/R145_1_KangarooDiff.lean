import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

/-!
# R145.1: Exact Pollard Kangaroo Tame-Wild Collision Recovery
Over any `AddCommGroup G`, if a tame kangaroo at `dT • P` collides with a wild
kangaroo at `Q + dW • P`, then `Q = (dT - dW) • P`.
-/

theorem kangaroo_tame_wild_recovery {G : Type*} [AddCommGroup G]
    (P Q : G) (dT dW : ℤ)
    (hcol : dT • P = Q + dW • P) :
    Q = (dT - dW) • P := by
  rw [sub_zsmul, hcol]
  abel
