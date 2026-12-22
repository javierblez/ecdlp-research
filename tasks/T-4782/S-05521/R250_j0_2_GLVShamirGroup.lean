import Mathlib.Tactic

namespace ECDLP.R250J0

/-- GLV Shamir double-scalar group identity in any AddCommGroup G:
    if `n • P = 0`, `phiP = lam • P`, and `k1 + k2 * lam - k = m * n`,
    then `k1 • P + k2 • phiP = k • P`. -/
theorem glv_shamir_group_eq {G : Type*} [AddCommGroup G]
    (P phiP : G) (k k1 k2 lam m n : ℤ)
    (hord : n • P = 0)
    (hphi : phiP = lam • P)
    (hcong : k1 + k2 * lam - k = m * n) :
    k1 • P + k2 • phiP = k • P := by
  rw [hphi, ← mul_zsmul, ← add_zsmul]
  have h1 : k1 + k2 * lam = k + m * n := by linear_combination hcong
  rw [h1, add_zsmul, mul_zsmul, hord, smul_zero, add_zero]

end ECDLP.R250J0
