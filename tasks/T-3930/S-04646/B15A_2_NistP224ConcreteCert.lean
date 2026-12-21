import Mathlib.Tactic.NormNum

namespace B15A_2

def p224 : ℤ := 2 ^ 224 - 2 ^ 96 + 1
def n224 : ℤ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFF16A2E0B8F03E13DD29455C5C2A3D
def b224 : ℤ := 0xB4050A850C04B3ABF54132565044B0B7D7BFD8BA270B39432355FFB4
def Gx224 : ℤ := 0xB70E0CBD6BB4BF7F321390B94A03C1D356C21122343280D6115C1D21
def Gy224 : ℤ := 0xBD376388B5F723FB4C22DFE6CD4375A05A07476444D5819985007E34

/-- Machine-checked FIPS 186-4 `NIST P-224` (`secp224r1`, Solinas `2^224 - 2^96 + 1`) certificate. -/
theorem nist_p224_concrete_cert :
    (p224 - 1) % (2 ^ 96) = 0 ∧
    p224 % 3 = 1 ∧
    (p224 + 1 - n224) ^ 2 < 4 * p224 ∧
    (0 < Gx224 ∧ Gx224 < p224 ∧ 0 < Gy224 ∧ Gy224 < p224) ∧
    (Gy224 ^ 2 - (Gx224 ^ 3 - 3 * Gx224 + b224)) % p224 = 0 := by
  unfold p224 n224 b224 Gx224 Gy224
  refine ⟨by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact divisibility form `p224 ∣ (Gy224^2 - (Gx224^3 - 3*Gx224 + b224))`. -/
theorem nist_p224_p_dvd_gen_eq : p224 ∣ (Gy224 ^ 2 - (Gx224 ^ 3 - 3 * Gx224 + b224)) :=
  Int.dvd_of_emod_eq_zero nist_p224_concrete_cert.2.2.2.2

end B15A_2
