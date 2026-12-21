import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# R148.1: Small-Subgroup Confinement Residue Invariance
Over any `AddCommGroup G`, if `P` has small order dividing `h` (`h • P = 0`)
and `Q = k • P`, then `(k + m * h) • P = Q` for every integer `m`.
-/

theorem small_subgroup_projection_leak {G : Type*} [AddCommGroup G]
    (P Q : G) (k m h : ℤ)
    (hQ : Q = k • P) (hP : h • P = 0) :
    (k + m * h) • P = Q := by
  rw [add_zsmul, mul_zsmul, hP, zsmul_zero, add_zero, hQ]
