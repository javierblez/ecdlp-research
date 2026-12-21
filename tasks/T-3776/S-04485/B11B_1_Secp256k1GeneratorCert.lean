import Mathlib.Tactic.NormNum

namespace B11B_1

def pSecp : ℤ := 2 ^ 256 - 2 ^ 32 - 977
def GxSecp : ℤ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
def GySecp : ℤ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
def betaSecp : ℤ := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee

/-- Machine-checked `secp256k1` (`j = 0`, `y^2 = x^3 + 7`) generator `G` and CM endomorphism
    image `φ(G) = (β*Gx mod p, Gy)` exact on-curve membership certificate. -/
theorem secp256k1_generator_and_phi_on_curve :
    (0 < GxSecp ∧ GxSecp < pSecp) ∧
    (0 < GySecp ∧ GySecp < pSecp) ∧
    (GySecp ^ 2 - (GxSecp ^ 3 + 7)) % pSecp = 0 ∧
    (GySecp ^ 2 - (((betaSecp * GxSecp) % pSecp) ^ 3 + 7)) % pSecp = 0 := by
  unfold pSecp GxSecp GySecp betaSecp
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Exact divisibility formulation confirming `pSecp ∣ (Gy^2 - Gx^3 - 7)` for `secp256k1`. -/
theorem secp256k1_p_dvd_gen_eq : pSecp ∣ (GySecp ^ 2 - (GxSecp ^ 3 + 7)) :=
  Int.dvd_of_emod_eq_zero secp256k1_generator_and_phi_on_curve.2.2.1

end B11B_1
