import Mathlib.Tactic

namespace ECDLP.R268

/-- EC-ElGamal decryption correctness:
    if `Q = d • P`, `C1 = k • P`, and `C2 = M + k • Q`, then `C2 - d • C1 = M`. -/
theorem elgamal_decrypt {G : Type*} [AddCommGroup G]
    (P Q M C1 C2 : G) (d k : ℤ)
    (hQ : Q = d • P) (h1 : C1 = k • P) (h2 : C2 = M + k • Q) :
    C2 - d • C1 = M := by
  rw [h2, h1, hQ, ← mul_zsmul, ← mul_zsmul, mul_comm k d]
  abel

end ECDLP.R268
