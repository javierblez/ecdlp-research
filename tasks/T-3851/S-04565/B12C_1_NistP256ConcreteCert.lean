import Mathlib.Tactic.NormNum

namespace B12C_1

def p256 : ℤ := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
def n256 : ℤ := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
def b256 : ℤ := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
def Gx256 : ℤ := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
def Gy256 : ℤ := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- Machine-checked FIPS 186-4 `NIST P-256` (`secp256r1`) parameter and base-point certificate. -/
theorem nist_p256_concrete_cert :
    p256 % 4 = 3 ∧
    (p256 + 1 - n256) ^ 2 < 4 * p256 ∧
    (0 < Gx256 ∧ Gx256 < p256 ∧ 0 < Gy256 ∧ Gy256 < p256) ∧
    (Gy256 ^ 2 - (Gx256 ^ 3 - 3 * Gx256 + b256)) % p256 = 0 := by
  unfold p256 n256 b256 Gx256 Gy256
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact divisibility form `p256 ∣ (Gy256^2 - (Gx256^3 - 3*Gx256 + b256))`. -/
theorem nist_p256_p_dvd_gen_eq : p256 ∣ (Gy256 ^ 2 - (Gx256 ^ 3 - 3 * Gx256 + b256)) :=
  Int.dvd_of_emod_eq_zero nist_p256_concrete_cert.2.2.2

end B12C_1
