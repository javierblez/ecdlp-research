import Mathlib.Tactic.NormNum

namespace B11D_1

def uBLS : ℤ := -0xd201000000010000
def rBLS : ℤ := uBLS ^ 4 - uBLS ^ 2 + 1
def pBLS : ℤ := ((uBLS - 1) ^ 2 * rBLS) / 3 + uBLS

/-- Standard IETF / Zcash / Ethereum 2.0 `BLS12-381` `G1` generator on `y^2 = x^3 + 4`. -/
def G1xBLS : ℤ := 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
def G1yBLS : ℤ := 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

/-- Machine-checked `BLS12-381` `G1` generator on-curve certificate:
    `0 < G1x, G1y < pBLS`, `(G1y^2 - (G1x^3 + 4)) % pBLS = 0`, and `(pBLS - 1) % 3 = 0`. -/
theorem bls12_381_G1_on_curve :
    (0 < G1xBLS ∧ G1xBLS < pBLS) ∧
    (0 < G1yBLS ∧ G1yBLS < pBLS) ∧
    (G1yBLS ^ 2 - (G1xBLS ^ 3 + 4)) % pBLS = 0 ∧
    (pBLS - 1) % 3 = 0 := by
  unfold pBLS rBLS uBLS G1xBLS G1yBLS
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Exact divisibility form `pBLS ∣ (G1yBLS^2 - (G1xBLS^3 + 4))`. -/
theorem bls12_381_p_dvd_G1_eq : pBLS ∣ (G1yBLS ^ 2 - (G1xBLS ^ 3 + 4)) :=
  Int.dvd_of_emod_eq_zero bls12_381_G1_on_curve.2.2.1

end B11D_1
