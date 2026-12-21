import Mathlib

namespace T0001_R123_1

/-- Finite-order scalar reduction in any `AddCommGroup`:
if `r • P = 0`, then `(q * r + m) • P = m • P` for all integers `q, m`. -/
theorem zsmul_mod_order {G : Type*} [AddCommGroup G] (P : G) (r q m : ℤ)
    (hr : r • P = 0) :
    (q * r + m) • P = m • P := by
  rw [add_zsmul, mul_zsmul, hr, smul_zero, zero_add]

/-- Negation via order complement: if `r • P = 0`, then `(r - k) • P = -(k • P)`. -/
theorem zsmul_order_complement {G : Type*} [AddCommGroup G] (P : G) (r k : ℤ)
    (hr : r • P = 0) :
    (r - k) • P = -(k • P) := by
  rw [sub_zsmul, hr]
  abel

end T0001_R123_1
