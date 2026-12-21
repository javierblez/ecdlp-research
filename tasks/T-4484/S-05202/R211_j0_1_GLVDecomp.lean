import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R211_j0_1

/-- GLV 2D scalar decomposition over any AddCommGroup:
    if n•G0 = 0 and k = k1 + k2*lam + m*n, then k•G0 = k1•G0 + k2•(lam•G0). -/
theorem glv_2d_decomp {G : Type*} [AddCommGroup G] (G0 : G) (k k1 k2 lam n m : ℤ)
    (hord : n • G0 = 0) (hk : k = k1 + k2 * lam + m * n) :
    k • G0 = k1 • G0 + k2 • (lam • G0) := by
  have hm : (m * n) • G0 = 0 := by rw [mul_zsmul, hord, zsmul_zero]
  rw [hk, add_zsmul, add_zsmul, hm, add_zero, mul_zsmul]

end R211_j0_1
