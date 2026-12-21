import Mathlib.Tactic.NormNum

namespace B22B_1

def u315 : ℤ := -0xbfcfffff
def r315 : ℤ := u315 ^ 8 - u315 ^ 4 + 1
def p315 : ℤ := ((u315 - 1) ^ 2 * r315) / 3 + u315
def t315 : ℤ := u315 + 1
def y315 : ℤ := ((u315 - 1) * (2 * u315 ^ 4 - 1)) / 3
def beta315 : ℤ :=
  -(u315 ^ 9 - 3 * u315 ^ 8 + 4 * u315 ^ 7 - 4 * u315 ^ 6 + 3 * u315 ^ 5 -
    2 * u315 ^ 3 + 2 * u315 ^ 2 - u315 + 2)

/-- Machine-checked gnark 315-bit `BLS24-315` (`k = 24, j = 0, y^2 = x^3 + 1`) certificate:
    `p % 12 = 1`, `2^22 ∣ (r - 1)` SNARK 2-adicity, Cornacchia `4*p = t^2 + 3*y^2`,
    `r ∣ (p + 1 - t)`, point `(2, 3)` on `y^2 = x^3 + 1`, and CM cube roots `β(u)` and `-u^4`. -/
theorem bls24_315_concrete_cert :
    ((u315 - 1) ^ 2 * r315) % 3 = 0 ∧
    p315 % 12 = 1 ∧
    (r315 - 1) % (2 ^ 22) = 0 ∧
    4 * p315 = t315 ^ 2 + 3 * y315 ^ 2 ∧
    (p315 + 1 - t315) % r315 = 0 ∧
    (3 : ℤ) ^ 2 = 2 ^ 3 + 1 ∧
    (beta315 ^ 2 + beta315 + 1) % p315 = 0 ∧
    ((-u315 ^ 4) ^ 2 + (-u315 ^ 4) + 1) = r315 := by
  unfold p315 r315 t315 y315 beta315 u315
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B22B_1
