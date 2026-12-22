import Mathlib.Tactic

namespace ECDLP.R309J0

/-- Characteristic polynomial `phi^2(P) + phi(P) + P = 0` and order-3 cube identity `phi^3(P) = P` on `j = 0`. -/
theorem j0_glv_charpoly_zero {G : Type*} [AddCommGroup G]
    (P PhiP Phi2P : G) (lam : ℤ)
    (h1 : PhiP = lam • P)
    (h2 : Phi2P = (lam ^ 2) • P)
    (hchar : (lam ^ 2 + lam + 1) • P = 0) :
    (Phi2P + PhiP + P = 0) ∧ (lam • Phi2P = P) := by
  subst h1 h2
  constructor
  · calc (lam ^ 2) • P + lam • P + P
        = (lam ^ 2 + lam + 1) • P := by rw [add_zsmul, add_zsmul, one_zsmul]
      _ = 0 := hchar
  · have hcube : (lam ^ 3 - 1) • P = 0 := by
      calc (lam ^ 3 - 1) • P = ((lam - 1) * (lam ^ 2 + lam + 1)) • P := by congr 1; ring
        _ = (lam - 1) • ((lam ^ 2 + lam + 1) • P) := by rw [mul_zsmul]
        _ = (lam - 1) • (0 : G) := by rw [hchar]
        _ = 0 := smul_zero (lam - 1)
    have hpow : lam * lam ^ 2 = lam ^ 3 := by ring
    rw [← mul_zsmul, hpow]
    apply sub_eq_zero.mp
    calc (lam ^ 3) • P - P = (lam ^ 3 - 1) • P := by rw [sub_zsmul, one_zsmul]; abel
      _ = 0 := hcube

end ECDLP.R309J0
