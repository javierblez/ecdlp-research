import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R219_1

/-- Pohlig-Hellman subgroup projection: if (p*q)•G0 = 0 and k = kp + m*p,
    then q•(k•G0) = kp•(q•G0) over any AddCommGroup. -/
theorem pohlig_subgroup_proj {G : Type*} [AddCommGroup G] (G0 : G) (k kp p q m : ℤ)
    (hord : (p * q) • G0 = 0) (hk : k = kp + m * p) :
    q • (k • G0) = kp • (q • G0) := by
  have hmul : q * k = kp * q + m * (p * q) := by
    rw [hk]; ring
  have hm : (m * (p * q)) • G0 = 0 := by
    rw [mul_zsmul, hord, zsmul_zero]
  rw [← mul_zsmul, ← mul_zsmul, hmul, add_zsmul, hm, add_zero]

end R219_1
