import Mathlib

namespace T0104_R109_3

/-- 2-of-2 threshold EC-ElGamal decryption correctness in any `AddCommGroup`:
Given shared public key `Q = (d1 + d2) • P`, partial decryptions `D1 = d1 • C1` and
`D2 = d2 • C1` where `C1 = k • P` and `C2 = M + k • Q`, combining `C2 - (D1 + D2)` recovers `M`. -/
theorem elgamal_threshold_decrypt {G : Type*} [AddCommGroup G]
    (P Q M C1 C2 D1 D2 : G) (d1 d2 k : ℤ)
    (hQ : Q = (d1 + d2) • P) (hC1 : C1 = k • P) (hC2 : C2 = M + k • Q)
    (hD1 : D1 = d1 • C1) (hD2 : D2 = d2 • C1) :
    C2 - (D1 + D2) = M := by
  rw [hC2, hQ, hD1, hD2, hC1, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul]
  have hsc : k * (d1 + d2) = d1 * k + d2 * k := by ring
  rw [hsc]
  abel

end T0104_R109_3
