import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# R148.3: Prime-Order r-Subgroup Preservation Under Cofactor Clearing
Over any `AddCommGroup G`, if `(h * r) • P = 0`, then `r • (h • P) = 0`.
-/

theorem cofactor_prime_order_preservation {G : Type*} [AddCommGroup G]
    (P : G) (h r : ℤ)
    (hhr : (h * r) • P = 0) :
    r • (h • P) = 0 := by
  rw [← mul_zsmul, mul_comm r h, hhr]
