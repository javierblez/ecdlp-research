import Mathlib.Tactic

namespace OkamotoComplete

theorem okamoto_completeness {G : Type*} [AddCommGroup G]
    (k1 k2 c x1 x2 : ℤ) (G0 H0 : G) :
    (k1 + c * x1) • G0 + (k2 + c * x2) • H0 =
    (k1 • G0 + k2 • H0) + c • (x1 • G0 + x2 • H0) := by
  rw [add_zsmul, add_zsmul, zsmul_add, mul_zsmul, mul_zsmul]
  abel

end OkamotoComplete
