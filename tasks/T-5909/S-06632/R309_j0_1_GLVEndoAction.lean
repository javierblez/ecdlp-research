import Mathlib.Tactic

namespace ECDLP.R309J0

/-- Exact 2D GLV endomorphism scalar decomposition action `k • P = k1 • P + k2 • phi(P)`. -/
theorem j0_glv_endo_action {G : Type*} [AddCommGroup G]
    (P PhiP : G) (k k1 k2 lam : ℤ)
    (hphi : PhiP = lam • P) (hk : k = k1 + k2 * lam) :
    k • P = k1 • P + k2 • PhiP := by
  rw [hk, hphi, add_zsmul, ← mul_zsmul]

end ECDLP.R309J0
