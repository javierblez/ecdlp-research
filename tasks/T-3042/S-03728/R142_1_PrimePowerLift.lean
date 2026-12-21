import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R142.1: Pohlig-Hellman Prime-Power (p^2) Subgroup Digit Lifting
In any AddCommGroup where `P` has order dividing `p^2` (`(p * p) • P = 0`) and
`Q = (d0 + p * d1) • P`, both `p • Q = d0 • (p • P)` (isolating `d0 mod p`) and
`Q - d0 • P = d1 • (p • P)` (lifting to `d1 mod p` in the same prime-order subgroup).
-/

theorem pohlig_prime_power_lift
    {G : Type*} [AddCommGroup G]
    (P Q : G) (p d0 d1 : ℤ)
    (hord : (p * p) • P = 0)
    (hQ : Q = (d0 + p * d1) • P) :
    p • Q = d0 • (p • P) ∧ Q - d0 • P = d1 • (p • P) := by
  constructor
  · rw [hQ, add_zsmul, smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have hzero : (p * (p * d1)) • P = 0 := by
      have : p * (p * d1) = d1 * (p * p) := by ring
      rw [this, mul_zsmul, hord, smul_zero]
    rw [hzero, add_zero, mul_comm p d0]
  · rw [hQ, add_zsmul, ← mul_zsmul, mul_comm p d1]
    abel
