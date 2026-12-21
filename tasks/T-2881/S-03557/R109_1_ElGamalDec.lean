import Mathlib

namespace T0104_R109_1

/-- Elliptic-Curve ElGamal decryption correctness in any `AddCommGroup`:
for public key `Q = d • P` and ciphertext `(k • P, M + k • Q)`,
decrypting via `C2 - d • C1` recovers `M` identically. -/
theorem elgamal_decryption_correct {G : Type*} [AddCommGroup G] (P Q M : G) (d k : ℤ)
    (hQ : Q = d • P) :
    (M + k • Q) - d • (k • P) = M := by
  rw [hQ, ← mul_zsmul, ← mul_zsmul, mul_comm k d]
  abel

/-- Additive homomorphism of EC-ElGamal ciphertexts:
componentwise sum `(k1 • P + k2 • P, (M1 + k1 • Q) + (M2 + k2 • Q))` decrypts to `M1 + M2`. -/
theorem elgamal_homomorphic_add {G : Type*} [AddCommGroup G] (P Q M1 M2 : G) (d k1 k2 : ℤ)
    (hQ : Q = d • P) :
    ((M1 + k1 • Q) + (M2 + k2 • Q)) - d • (k1 • P + k2 • P) = M1 + M2 := by
  rw [hQ, smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      mul_comm k1 d, mul_comm k2 d]
  abel

end T0104_R109_1
