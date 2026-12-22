import Mathlib.Tactic

namespace ECDLP.R333J0

/-- Exact GLV 2D scalar recombination `k • P = k1 • P + k2 • phi(P)` modulo group order `n`. -/
theorem j0_glv_recombine {G : Type*} [AddCommGroup G] (P phiP : G) (n k k1 k2 lam m : ℤ)
    (hord : n • P = 0) (hphi : phiP = lam • P) (hk : k = k1 + k2 * lam + m * n) :
    k • P = k1 • P + k2 • phiP := by
  subst hphi hk
  rw [add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, hord, smul_zero, add_zero]

end ECDLP.R333J0
