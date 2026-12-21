import Mathlib

namespace T0104_R109_2

/-- EC-ElGamal ciphertext rerandomization preserves decryption in any `AddCommGroup`:
adding `(r • P, r • Q)` to any ciphertext `(C1, C2)` yields the exact same plaintext `C2 - d • C1`. -/
theorem elgamal_rerandomize_decrypt {G : Type*} [AddCommGroup G] (P Q C1 C2 : G) (d r : ℤ)
    (hQ : Q = d • P) :
    (C2 + r • Q) - d • (C1 + r • P) = C2 - d • C1 := by
  rw [hQ, smul_add, ← mul_zsmul, ← mul_zsmul, mul_comm r d]
  abel

end T0104_R109_2
