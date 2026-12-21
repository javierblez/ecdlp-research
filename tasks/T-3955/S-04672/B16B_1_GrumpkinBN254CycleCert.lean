import Mathlib.Tactic.NormNum

namespace B16B_1

def uBN : ℤ := 4965661367192848881
def pBN : ℤ := 36 * uBN ^ 4 + 36 * uBN ^ 3 + 24 * uBN ^ 2 + 6 * uBN + 1
def rBN : ℤ := 36 * uBN ^ 4 + 36 * uBN ^ 3 + 18 * uBN ^ 2 + 6 * uBN + 1
def tBN : ℤ := 6 * uBN ^ 2 + 1

-- Grumpkin swaps base field and scalar field of Ethereum BN254:
def pGr : ℤ := rBN
def nGr : ℤ := pBN
def tGr : ℤ := 2 - tBN
def yGr : ℤ := 0x6f4d8248eeb859fd0be4e1541221250b
def GyGr : ℤ := 0x2cf135e7506a45d632d270d45f1181294833fc48d823f272c
def betaGr : ℤ := 0xb3c4d79d41a917585bfc41088d8daaa78b17ea66b99c90dd
def lamGr : ℤ := 0x30644e72e131a0295e6dd9e7e0acccb0c28f069fbb966e3de4bd44e5607cfd48

/-- Machine-checked Aztec/Noir `Grumpkin` (`y^2 = x^3 - 17`) exact `j = 0` 2-cycle certificate
    with Ethereum `BN254`: exact order swap, Cornacchia norm `4*p_Gr = t_Gr^2 + 3*y_Gr^2`,
    generator `(1, Gy)`, field cube root `β`, and scalar GLV eigenvalue `λ`. -/
theorem grumpkin_bn254_cycle_cert :
    (pBN + 1 - tBN = rBN ∧ pGr + 1 - tGr = nGr ∧ tBN + tGr = 2) ∧
    pGr % 12 = 1 ∧
    4 * pGr = tGr ^ 2 + 3 * yGr ^ 2 ∧
    (GyGr ^ 2 - (1 ^ 3 - 17)) % pGr = 0 ∧
    (1 < betaGr ∧ betaGr < pGr ∧ (betaGr ^ 2 + betaGr + 1) % pGr = 0) ∧
    (1 < lamGr ∧ lamGr < nGr ∧ (lamGr ^ 2 + lamGr + 1) % nGr = 0) := by
  unfold pGr nGr tGr pBN rBN tBN uBN yGr GyGr betaGr lamGr
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩

end B16B_1
