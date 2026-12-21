import Mathlib.Tactic.NormNum

namespace B14B_1

def uBN : ℤ := 4965661367192848881
def pBN : ℤ := 36 * uBN ^ 4 + 36 * uBN ^ 3 + 24 * uBN ^ 2 + 6 * uBN + 1

/-- Standard Ethereum EIP-197 `BN254` (`alt_bn128`) `G2` generator `(X2, Y2) ∈ F_{p^2}^2`
    on the D-type sextic twist `Y^2 = X^3 + 3 / (9 + u)` (`F_{p^2} = F_p[u]/(u^2 + 1)`). -/
def X2_0 : ℤ := 10857046999023057135944570762232829481370756359578518086990519993285655852781
def X2_1 : ℤ := 11559732032986387107991004021392285783925812861821192530917403151452391805634
def Y2_0 : ℤ := 8495653923123431417604973247489272438418190587263600148770280649306958101930
def Y2_1 : ℤ := 4082367875863433681332203403145435568316851327593401208105741076214120093531

/-- Machine-checked Ethereum EIP-197 `BN254` `G2` generator exact cleared-denominator twist certificate:
    `(9 + u) * (Y2^2 - X2^3) ≡ (3, 0) (mod pBN)` in `F_{p^2}`. -/
theorem bn254_G2_eip197_cert :
    let d0 := (Y2_0 ^ 2 - Y2_1 ^ 2) - (X2_0 ^ 3 - 3 * X2_0 * X2_1 ^ 2)
    let d1 := (2 * Y2_0 * Y2_1) - (3 * X2_0 ^ 2 * X2_1 - X2_1 ^ 3)
    (0 < X2_0 ∧ X2_0 < pBN ∧ 0 < X2_1 ∧ X2_1 < pBN) ∧
    (0 < Y2_0 ∧ Y2_0 < pBN ∧ 0 < Y2_1 ∧ Y2_1 < pBN) ∧
    (9 * d0 - d1 - 3) % pBN = 0 ∧
    (9 * d1 + d0) % pBN = 0 := by
  dsimp only
  unfold pBN uBN X2_0 X2_1 Y2_0 Y2_1
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

end B14B_1
