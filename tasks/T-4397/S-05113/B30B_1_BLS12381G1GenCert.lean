import Mathlib.Tactic.NormNum

namespace B30B_1

def u381 : ℤ := -(0xd201000000010000)
def r381 : ℤ := u381 ^ 4 - u381 ^ 2 + 1
def p381 : ℤ := ((u381 - 1) ^ 2 * r381) / 3 + u381
def h1_381 : ℤ := (u381 - 1) ^ 2 / 3
def g1x : ℤ := 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
def g1y : ℤ := 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
def beta381 : ℤ := 0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe

/-- Machine-checked Official IETF/Ethereum `BLS12-381 G_1` Generator (`y^2 = x^3 + 4`), CM Image
    `φ(G_1)`, Exact Cofactor `h_1`, and Bowe Fast Subgroup Check Certificate. -/
theorem bls12_381_g1_generator_cert :
    ((g1y ^ 2 - (g1x ^ 3 + 4)) % p381 = 0) ∧
    ((beta381 ^ 2 + beta381 + 1) % p381 = 0 ∧ (g1y ^ 2 - ((beta381 * g1x) ^ 3 + 4)) % p381 = 0) ∧
    ((u381 - 1) ^ 2 % 3 = 0 ∧ h1_381 * r381 = p381 + 1 - (u381 + 1)) ∧
    ((-u381 ^ 2) ^ 2 + (-u381 ^ 2) + 1 = r381) := by
  dsimp only [u381, r381, p381, h1_381, g1x, g1y, beta381]
  norm_num

end B30B_1
