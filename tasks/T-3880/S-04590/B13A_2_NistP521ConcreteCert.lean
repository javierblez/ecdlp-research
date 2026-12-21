import Mathlib.Tactic.NormNum

namespace B13A_2

/-- Mersenne prime `p521 = 2^521 - 1` factored cleanly for fast kernel `norm_num`. -/
def p521 : ℤ := (2 ^ 256) * (2 ^ 256) * (2 ^ 9) - 1
def n521 : ℤ := 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
def b521 : ℤ := 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
def Gx521 : ℤ := 0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
def Gy521 : ℤ := 0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650

/-- Machine-checked FIPS 186-4 `NIST P-521` (`secp521r1`, Mersenne `2^521 - 1`) certificate. -/
theorem nist_p521_concrete_cert :
    p521 % 4 = 3 ∧
    p521 % 3 = 1 ∧
    (p521 + 1 - n521) ^ 2 < 4 * p521 ∧
    (0 < Gx521 ∧ Gx521 < p521 ∧ 0 < Gy521 ∧ Gy521 < p521) ∧
    (Gy521 ^ 2 - (Gx521 ^ 3 - 3 * Gx521 + b521)) % p521 = 0 := by
  unfold p521 n521 b521 Gx521 Gy521
  refine ⟨by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact divisibility form `p521 ∣ (Gy521^2 - (Gx521^3 - 3*Gx521 + b521))`. -/
theorem nist_p521_p_dvd_gen_eq : p521 ∣ (Gy521 ^ 2 - (Gx521 ^ 3 - 3 * Gx521 + b521)) :=
  Int.dvd_of_emod_eq_zero nist_p521_concrete_cert.2.2.2.2

end B13A_2
