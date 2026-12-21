import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# R148.2: Cofactor Clearing Annihilates Injected Small-Subgroup Torsion
Over any `AddCommGroup G`, if `Q = k • P + T` where `h • T = 0`, then
`h • Q = k • (h • P)`.
-/

theorem cofactor_clearing_kills_torsion {G : Type*} [AddCommGroup G]
    (P Q T : G) (k h : ℤ)
    (hQ : Q = k • P + T) (hT : h • T = 0) :
    h • Q = k • (h • P) := by
  rw [hQ, zsmul_add, hT, add_zero, ← mul_zsmul, mul_comm h k, mul_zsmul]
