import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

/-!
# R144.1: Exact Baby-Step Giant-Step Collision Reconstruction
Over any `AddCommGroup G`, if giant step `Q - i • (m • P)` collides with
baby step `j • P`, then `Q = (i * m + j) • P`.
-/

theorem bsgs_collision_reconstruction {G : Type*} [AddCommGroup G]
    (P Q : G) (i j m : ℤ)
    (hcol : Q - i • (m • P) = j • P) :
    Q = (i * m + j) • P := by
  have h1 : Q = j • P + i • (m • P) := eq_add_of_sub_eq hcol
  rw [h1, ← mul_zsmul, add_comm (j • P), ← add_zsmul]
