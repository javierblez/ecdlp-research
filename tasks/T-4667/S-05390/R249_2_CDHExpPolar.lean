import Mathlib.Tactic

namespace CDHExpPolar

theorem cdh_exp_polarization {G : Type*} [AddCommGroup G] (x y : ℤ) (G0 : G) :
    ((x + y) ^ 2) • G0 - (x ^ 2) • G0 - (y ^ 2) • G0 = (2 * (x * y)) • G0 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_zsmul, ← neg_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring

end CDHExpPolar
