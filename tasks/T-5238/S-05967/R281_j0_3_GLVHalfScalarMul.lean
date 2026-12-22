import Mathlib.Tactic

namespace ECDLP.R281J0

/-- GLV split scalar multiplication identity:
    if `phiP = lam • P` and `(k1 + k2 * lam) • P = k • P`, then `k1 • P + k2 • phiP = k • P`. -/
theorem j0_glv_half_scalarmul {G : Type*} [AddCommGroup G]
    (P phiP : G) (k k1 k2 lam : ℤ)
    (hphi : phiP = lam • P)
    (hcong : (k1 + k2 * lam) • P = k • P) :
    k1 • P + k2 • phiP = k • P := by
  rw [hphi, ← mul_zsmul, ← add_zsmul]
  exact hcong

end ECDLP.R281J0
