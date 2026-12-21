import Mathlib.Tactic.NormNum

namespace B24A_2

def u254 : ℤ := 4965661367192848881
def p254 : ℤ := 36 * u254 ^ 4 + 36 * u254 ^ 3 + 24 * u254 ^ 2 + 6 * u254 + 1
def r254 : ℤ := 36 * u254 ^ 4 + 36 * u254 ^ 3 + 18 * u254 ^ 2 + 6 * u254 + 1
def t254 : ℤ := 6 * u254 ^ 2 + 1
def y254 : ℤ := 6 * u254 ^ 2 + 4 * u254 + 1
def t2_254 : ℤ := t254 ^ 2 - 2 * p254
def y2_254 : ℤ := t254 * y254

/-- Machine-checked Ethereum EIP-197 `BN254` `F_{p^2}` `G_2` Sextic-Twist Order & Cofactor Certificate:
    exact `4*p^2 = t_2^2 + 3*y_2^2`, `#E'(F_{p^2}) = r * (2*p - r)`, and `(2*p - r) - r = 12*u^2`. -/
theorem ethereum_bn254_g2_cofactor_cert :
    4 * p254 ^ 2 = t2_254 ^ 2 + 3 * y2_254 ^ 2 ∧
    (t2_254 + 3 * y2_254) % 2 = 0 ∧
    p254 ^ 2 + 1 - (t2_254 + 3 * y2_254) / 2 = r254 * (2 * p254 - r254) ∧
    (2 * p254 - r254) - r254 = 12 * u254 ^ 2 := by
  unfold t2_254 y2_254 p254 r254 t254 y254 u254
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end B24A_2
