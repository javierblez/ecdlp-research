import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R175_j0_2

/-- 2D GLV scalar decomposition identity: if k - (k1 + k2 * lam) = q * n and n • P = 0,
    then k • P = k1 • P + k2 • (lam • P). -/
theorem j0_glv_2d_decomp {G : Type*} [AddCommGroup G] (P : G) (k k1 k2 lam q n : ℤ)
    (hord : n • P = 0) (hdecomp : k - (k1 + k2 * lam) = q * n) :
    k • P = k1 • P + k2 • (lam • P) := by
  have hk : k = k1 + k2 * lam + q * n := by
    have := congrArg (· + (k1 + k2 * lam)) hdecomp
    linarith
  rw [hk, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, hord, zsmul_zero, add_zero]

end R175_j0_2
