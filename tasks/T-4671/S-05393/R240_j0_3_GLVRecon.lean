import Mathlib.Tactic

namespace J0GLVRecon

theorem glv_two_scalar_recon {G : Type*} [AddCommGroup G]
    (k k1 k2 lam : ℤ) (G0 : G) (h : k1 + k2 * lam = k) :
    k1 • G0 + k2 • (lam • G0) = k • G0 := by
  rw [← mul_zsmul, ← add_zsmul, h]

end J0GLVRecon
