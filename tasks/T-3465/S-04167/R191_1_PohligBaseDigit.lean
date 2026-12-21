import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace R191_1

/-- Base-digit projection in Pohlig-Hellman: if x = d0 + q*p and (m*p)•G = 0,
    then m • (x • G) = d0 • (m • G), isolating d0 = x mod p in the order-p subgroup. -/
theorem pohlig_base_digit_projection {G : Type*} [AddCommGroup G] (G0 : G) (x d0 q m p : ℤ)
    (hx : x = d0 + q * p) (hord : (m * p) • G0 = 0) :
    m • (x • G0) = d0 • (m • G0) := by
  have hq : (q * (m * p)) • G0 = 0 := by
    rw [mul_zsmul, hord, zsmul_zero]
  rw [hx, ← mul_zsmul, ← mul_zsmul]
  have h1 : m * (d0 + q * p) = d0 * m + q * (m * p) := by ring
  rw [h1, add_zsmul, hq, add_zero]

end R191_1
