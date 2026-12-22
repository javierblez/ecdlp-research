import Mathlib.Tactic

namespace ECDLP.R298

/-- Exact EC-ElGamal decryption correctness `C2 - x • C1 = M` over any `AddCommGroup`. -/
theorem elgamal_decrypt {G : Type*} [AddCommGroup G]
    (G0 Y C1 C2 M : G) (x r : ℤ)
    (hY : Y = x • G0) (hC1 : C1 = r • G0) (hC2 : C2 = M + r • Y) :
    C2 - x • C1 = M := by
  subst hY hC1 hC2
  rw [← mul_zsmul, ← mul_zsmul, mul_comm r x]
  abel

end ECDLP.R298
