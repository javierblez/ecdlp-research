import Mathlib.Tactic

namespace OkamotoWI

theorem okamoto_wi_shift {G : Type*} [AddCommGroup G]
    (x1 x2 d a : ℤ) (G0 : G) :
    (x1 - d * a) • G0 + (x2 + d) • (a • G0) = x1 • G0 + x2 • (a • G0) := by
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring

end OkamotoWI
