import Mathlib.Tactic

namespace KZGOpeningCheck

theorem kzg_opening_check {G : Type*} [AddCommGroup G]
    (ps y s z qs : ℤ) (G0 : G) (h : ps = y + (s - z) * qs) :
    ps • G0 - y • G0 = (s - z) • (qs • G0) := by
  rw [h, add_zsmul, mul_zsmul]
  abel

end KZGOpeningCheck
