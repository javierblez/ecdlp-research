import Mathlib.Tactic.NormNum

namespace B23A_1

def uBN256 : ℤ := 1868033 ^ 3
def pBN256 : ℤ := 36 * uBN256 ^ 4 + 36 * uBN256 ^ 3 + 24 * uBN256 ^ 2 + 6 * uBN256 + 1
def rBN256 : ℤ := 36 * uBN256 ^ 4 + 36 * uBN256 ^ 3 + 18 * uBN256 ^ 2 + 6 * uBN256 + 1
def tBN256 : ℤ := 6 * uBN256 ^ 2 + 1
def yBN256 : ℤ := 6 * uBN256 ^ 2 + 4 * uBN256 + 1
def betaBN256 : ℤ := 18 * uBN256 ^ 3 + 18 * uBN256 ^ 2 + 9 * uBN256 + 1
def lamBN256 : ℤ := 36 * uBN256 ^ 3 + 18 * uBN256 ^ 2 + 6 * uBN256 + 1

/-- Machine-checked ISO/IEC 15946-5 / Go-crypto / CloudFlare `BN256` (`u = 1868033^3`, `y^2 = x^3 + 3`)
    certificate: `p % 12 = 7`, Cornacchia `4*p = t^2 + 3*y^2`, cofactor-1 order `p + 1 - t = r`,
    generator `(1, 2)`, and closed-form CM cube roots `β_BN(u)` mod `p` and `λ_BN(u)` mod `r`. -/
theorem go_bn256_concrete_cert :
    uBN256 = 6518589491078791937 ∧
    pBN256 % 12 = 7 ∧
    4 * pBN256 = tBN256 ^ 2 + 3 * yBN256 ^ 2 ∧
    pBN256 + 1 - tBN256 = rBN256 ∧
    (2 : ℤ) ^ 2 = 1 ^ 3 + 3 ∧
    (betaBN256 ^ 2 + betaBN256 + 1) % pBN256 = 0 ∧
    (lamBN256 ^ 2 + lamBN256 + 1) % rBN256 = 0 := by
  unfold pBN256 rBN256 tBN256 yBN256 betaBN256 lamBN256 uBN256
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B23A_1
