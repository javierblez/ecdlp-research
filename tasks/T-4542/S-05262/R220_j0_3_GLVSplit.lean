import Mathlib.Tactic

namespace J0GLVSplit

theorem glv_2d_scalar_split {G : Type*} [AddCommGroup G]
    (k1 k2 lam : ℤ) (G0 : G) :
    (k1 + k2 * lam) • G0 = k1 • G0 + k2 • (lam • G0) := by
  rw [add_zsmul, mul_zsmul]

end J0GLVSplit
