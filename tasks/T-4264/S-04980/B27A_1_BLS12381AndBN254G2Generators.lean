import Mathlib.Tactic.NormNum

namespace B27A_1

def u381 : ℤ := -(0xd201000000010000)
def p381 : ℤ := ((u381 - 1) ^ 2 * (u381 ^ 4 - u381 ^ 2 + 1)) / 3 + u381
def g2_381_x : ℤ × ℤ :=
  (0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
   0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e)
def g2_381_y : ℤ × ℤ :=
  (0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
   0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be)
def beta381 : ℤ := 0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe

def u254 : ℤ := 4965661367192848881
def p254 : ℤ := 36 * u254 ^ 4 + 36 * u254 ^ 3 + 24 * u254 ^ 2 + 6 * u254 + 1
def g2_254_x : ℤ × ℤ :=
  (10857046999023057135944570762232829481370756359578518086990519993285655852781,
   11559732032986387107991004021392285783925812861821192530917403151452391805634)
def g2_254_y : ℤ × ℤ :=
  (8495653923123431417604973247489272438418190587263600148770280649306958101930,
   4082367875863433681332203403145435568316851327593401208105741076214120093531)
def beta254 : ℤ := 2203960485148121921418603742825762020974279258880205651966

def fp2MulZ (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def fp2SubZ (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)
def fp2CubeZ (a : ℤ × ℤ) : ℤ × ℤ := fp2MulZ (fp2MulZ a a) a

/-- Machine-checked Official `BLS12-381 G_2` & Ethereum EIP-197 `BN254 G_2` Generator Certificate:
    verifies both generators satisfy their exact `F_{p^2}` sextic-twist equations AND that both
    curves' closed-form CM cube roots `β` satisfy `β^2 + β + 1 ≡ 0 (mod p)`. -/
theorem bls12381_and_bn254_g2_generators_cert :
    let d381 := fp2SubZ (fp2MulZ g2_381_y g2_381_y) (fp2CubeZ g2_381_x)
    let d254 := fp2MulZ (9, 1) (fp2SubZ (fp2MulZ g2_254_y g2_254_y) (fp2CubeZ g2_254_x))
    ((d381.1 - 4) % p381 = 0 ∧ (d381.2 - 4) % p381 = 0 ∧
     (beta381 ^ 2 + beta381 + 1) % p381 = 0) ∧
    ((d254.1 - 3) % p254 = 0 ∧ d254.2 % p254 = 0 ∧
     (beta254 ^ 2 + beta254 + 1) % p254 = 0) := by
  dsimp only [fp2CubeZ, fp2SubZ, fp2MulZ, u381, p381, g2_381_x, g2_381_y, beta381,
              u254, p254, g2_254_x, g2_254_y, beta254]
  norm_num

end B27A_1
