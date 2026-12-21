import Mathlib.Tactic.NormNum

namespace B23G_2

def u254 : ℤ := 4965661367192848881
def p254 : ℤ := 36 * u254 ^ 4 + 36 * u254 ^ 3 + 24 * u254 ^ 2 + 6 * u254 + 1
def r254 : ℤ := 36 * u254 ^ 4 + 36 * u254 ^ 3 + 18 * u254 ^ 2 + 6 * u254 + 1

/-- Machine-checked Ethereum EIP-197 `BN254` (`alt_bn128`) Optimal-Ate & Final-Exponentiation Certificate:
    exact `p - r = 6*u^2`, loop constant `6*u + 2 = 29793968203157093288`, Vercauteren Optimal-Ate
    `r ∣ ((6*u + 2) + p - p^2 + p^3)`, `r ∣ (p^4 - p^2 + 1)`, and `r ∣ (p^6 + 1)`. -/
theorem ethereum_bn254_optimal_ate_cert :
    p254 - r254 = 6 * u254 ^ 2 ∧
    6 * u254 + 2 = 29793968203157093288 ∧
    ((6 * u254 + 2) + p254 - p254 ^ 2 + p254 ^ 3) % r254 = 0 ∧
    (p254 ^ 4 - p254 ^ 2 + 1) % r254 = 0 ∧
    (p254 ^ 6 + 1) % r254 = 0 := by
  unfold p254 r254 u254
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B23G_2
