import Mathlib.Tactic

namespace ECDLP.R333J0

/-- Exact `j = 0` GLV endomorphism quadratic relation `(lam^2) • P + lam • P + P = 0` on `E[n]`. -/
theorem j0_glv_endo_quad {G : Type*} [AddCommGroup G] (P : G) (n lam q : ℤ)
    (hord : n • P = 0) (hlam : lam ^ 2 + lam + 1 = q * n) :
    (lam ^ 2) • P + lam • P + P = 0 := by
  have h1 : (lam ^ 2) • P + lam • P + P = (lam ^ 2 + lam + 1) • P := by
    rw [add_zsmul, add_zsmul, one_zsmul]
  rw [h1, hlam, mul_zsmul, hord, smul_zero]

end ECDLP.R333J0
