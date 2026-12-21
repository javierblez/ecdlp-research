import Mathlib.Tactic.NormNum

namespace B24A_1

def u381 : ℤ := -0xd201000000010000
def r381 : ℤ := u381 ^ 4 - u381 ^ 2 + 1
def p381 : ℤ := ((u381 - 1) ^ 2 * r381) / 3 + u381
def t381 : ℤ := u381 + 1
def y381 : ℤ := ((u381 - 1) * (2 * u381 ^ 2 - 1)) / 3
def h1_381 : ℤ := (u381 - 1) ^ 2 / 3
def t2_381 : ℤ := t381 ^ 2 - 2 * p381
def y2_381 : ℤ := t381 * y381
def h2_381 : ℤ :=
  (u381 ^ 8 - 4 * u381 ^ 7 + 5 * u381 ^ 6 - 4 * u381 ^ 4 + 6 * u381 ^ 3 - 4 * u381 ^ 2 -
    4 * u381 + 13) / 9

/-- Machine-checked concrete `BLS12-381` `G_1`/`G_2` Exact Orders & Budroni-Pintore `G_2` Cofactor
    Certificate: `h_1 * r = #E(F_p)`, `4*p^2 = t_2^2 + 3*y_2^2`, `#E'(F_{p^2}) = r * h_2`, and
    `3 * h_2 = (u - 1)^2 * p + (u^3 - u^2 - u + 4)`. -/
theorem bls12_381_g2_cofactor_cert :
    (u381 - 1) ^ 2 % 3 = 0 ∧
    p381 + 1 - t381 = h1_381 * r381 ∧
    4 * p381 ^ 2 = t2_381 ^ 2 + 3 * y2_381 ^ 2 ∧
    (t2_381 - 3 * y2_381) % 2 = 0 ∧
    p381 ^ 2 + 1 - (t2_381 - 3 * y2_381) / 2 = r381 * h2_381 ∧
    3 * h2_381 = (u381 - 1) ^ 2 * p381 + (u381 ^ 3 - u381 ^ 2 - u381 + 4) := by
  unfold h2_381 t2_381 y2_381 h1_381 p381 t381 y381 r381 u381
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B24A_1
