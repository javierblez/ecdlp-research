import Mathlib.Tactic

namespace ECDLP.R298

/-- Exact EC-ElGamal ciphertext re-randomization invariance `(C2 + s • Y) - x • (C1 + s • G0) = M`. -/
theorem elgamal_rerand {G : Type*} [AddCommGroup G]
    (G0 Y C1 C2 M : G) (x r s : ℤ)
    (hY : Y = x • G0) (hC1 : C1 = r • G0) (hC2 : C2 = M + r • Y) :
    (C2 + s • Y) - x • (C1 + s • G0) = M := by
  subst hY hC1 hC2
  rw [smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm r x, mul_comm s x]
  abel

end ECDLP.R298
