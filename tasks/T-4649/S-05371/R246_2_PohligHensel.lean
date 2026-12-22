import Mathlib.Tactic

namespace PohligHenselLift

theorem pohlig_hensel_lift {G : Type*} [AddCommGroup G]
    (x0 x1 p : ℤ) (G0 : G) :
    (x0 + p * x1) • G0 - x0 • G0 = x1 • (p • G0) := by
  rw [add_zsmul, ← mul_zsmul, mul_comm p x1]
  abel

end PohligHenselLift
