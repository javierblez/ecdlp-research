import Mathlib.Tactic

namespace ECDLP.R268J0

/-- 4-dimensional GLV/GLS base-u Frobenius scalar multiplication identity (BLS12-381 G_2):
    given `psi1 = u • Q`, `psi2 = u^2 • Q`, `psi3 = u^3 • Q`,
    and `k = k0 + k1 * u + k2 * u^2 + k3 * u^3`,
    we have `k • Q = k0 • Q + k1 • psi1 + k2 • psi2 + k3 • psi3`. -/
theorem glv4_frobenius_decomp {G : Type*} [AddCommGroup G]
    (Q psi1 psi2 psi3 : G) (k k0 k1 k2 k3 u : ℤ)
    (h1 : psi1 = u • Q)
    (h2 : psi2 = u ^ 2 • Q)
    (h3 : psi3 = u ^ 3 • Q)
    (hk : k = k0 + k1 * u + k2 * u ^ 2 + k3 * u ^ 3) :
    k • Q = k0 • Q + k1 • psi1 + k2 • psi2 + k3 • psi3 := by
  rw [h1, h2, h3, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul, hk]

end ECDLP.R268J0
