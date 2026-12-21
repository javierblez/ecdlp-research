import Mathlib.Tactic.NormNum

namespace B13A_1

def p384 : ℤ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff
def n384 : ℤ := 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
def b384 : ℤ := 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
def Gx384 : ℤ := 0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7
def Gy384 : ℤ := 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f

/-- Machine-checked FIPS 186-4 `NIST P-384` (`secp384r1`) prime, Hasse bound, and base-point certificate. -/
theorem nist_p384_concrete_cert :
    p384 % 4 = 3 ∧
    (p384 + 1 - n384) ^ 2 < 4 * p384 ∧
    (0 < Gx384 ∧ Gx384 < p384 ∧ 0 < Gy384 ∧ Gy384 < p384) ∧
    (Gy384 ^ 2 - (Gx384 ^ 3 - 3 * Gx384 + b384)) % p384 = 0 := by
  unfold p384 n384 b384 Gx384 Gy384
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact divisibility form `p384 ∣ (Gy384^2 - (Gx384^3 - 3*Gx384 + b384))`. -/
theorem nist_p384_p_dvd_gen_eq : p384 ∣ (Gy384 ^ 2 - (Gx384 ^ 3 - 3 * Gx384 + b384)) :=
  Int.dvd_of_emod_eq_zero nist_p384_concrete_cert.2.2.2

end B13A_1
