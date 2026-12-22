import Mathlib.Tactic

namespace BSGSShiftedTarget

theorem bsgs_shifted_target {G : Type*} [AddCommGroup G]
    (x d i m : ℤ) (G0 : G) :
    (x + d) • G0 - i • (m • G0) = (x + d - i * m) • G0 := by
  rw [← mul_zsmul, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg]

end BSGSShiftedTarget
