import Mathlib.Tactic.NormNum

namespace B13B_2

def uBLS : ℤ := -0xd201000000010000
def rBLS : ℤ := uBLS ^ 4 - uBLS ^ 2 + 1
def pBLS : ℤ := ((uBLS - 1) ^ 2 * rBLS) / 3 + uBLS

/-- Standard IETF / Zcash / Ethereum 2.0 `BLS12-381` `G2` generator `(X2, Y2) ∈ F_{p^2}^2`
    on the M-type sextic twist `E'(F_{p^2}) : Y^2 = X^3 + 4*(1 + u)` where `u^2 = -1`. -/
def X2_0 : ℤ := 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
def X2_1 : ℤ := 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e
def Y2_0 : ℤ := 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801
def Y2_1 : ℤ := 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be

/-- Machine-checked `BLS12-381` `G2` generator exact membership on `Y^2 = X^3 + 4*(1 + u)` over `F_{p^2}`. -/
theorem bls12_381_G2_on_twist_curve :
    (0 < X2_0 ∧ X2_0 < pBLS ∧ 0 < X2_1 ∧ X2_1 < pBLS) ∧
    (0 < Y2_0 ∧ Y2_0 < pBLS ∧ 0 < Y2_1 ∧ Y2_1 < pBLS) ∧
    ((Y2_0 ^ 2 - Y2_1 ^ 2) - (X2_0 ^ 3 - 3 * X2_0 * X2_1 ^ 2 + 4)) % pBLS = 0 ∧
    ((2 * Y2_0 * Y2_1) - (3 * X2_0 ^ 2 * X2_1 - X2_1 ^ 3 + 4)) % pBLS = 0 := by
  unfold pBLS rBLS uBLS X2_0 X2_1 Y2_0 Y2_1
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Exact divisibility form for both `F_{p^2}` components of the `BLS12-381` `G2` generator. -/
theorem bls12_381_G2_dvd_eq :
    pBLS ∣ ((Y2_0 ^ 2 - Y2_1 ^ 2) - (X2_0 ^ 3 - 3 * X2_0 * X2_1 ^ 2 + 4)) ∧
    pBLS ∣ ((2 * Y2_0 * Y2_1) - (3 * X2_0 ^ 2 * X2_1 - X2_1 ^ 3 + 4)) :=
  ⟨Int.dvd_of_emod_eq_zero bls12_381_G2_on_twist_curve.2.2.1,
   Int.dvd_of_emod_eq_zero bls12_381_G2_on_twist_curve.2.2.2⟩

end B13B_2
