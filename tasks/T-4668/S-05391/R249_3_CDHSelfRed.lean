import Mathlib.Tactic

namespace CDHSelfRed

theorem cdh_random_self_red {G : Type*} [AddCommGroup G]
    (x y r1 r2 : ℤ) (G0 : G) :
    ((x + r1) * (y + r2)) • G0 - r2 • (x • G0) - r1 • (y • G0) - (r1 * r2) • G0 =
    (x * y) • G0 := by
  rw [← mul_zsmul, ← mul_zsmul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  rw [← neg_zsmul, ← neg_zsmul, ← neg_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring

end CDHSelfRed
