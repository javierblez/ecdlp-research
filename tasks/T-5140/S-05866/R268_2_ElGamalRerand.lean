import Mathlib.Tactic

namespace ECDLP.R268

/-- EC-ElGamal ciphertext re-randomization invariance:
    adding `(r • P, r • Q)` to `(C1, C2)` preserves decryption `M`. -/
theorem elgamal_rerandomize {G : Type*} [AddCommGroup G]
    (P Q M C1 C2 : G) (d r : ℤ)
    (hQ : Q = d • P) (hdec : C2 - d • C1 = M) :
    (C2 + r • Q) - d • (C1 + r • P) = M := by
  rw [hQ, smul_add, ← mul_zsmul, ← mul_zsmul, mul_comm r d]
  have hre : (C2 + (d * r) • P) - (d • C1 + (d * r) • P) = C2 - d • C1 := by abel
  exact hre.trans hdec

end ECDLP.R268
