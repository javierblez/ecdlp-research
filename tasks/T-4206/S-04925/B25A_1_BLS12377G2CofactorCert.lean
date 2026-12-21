import Mathlib.Tactic.NormNum

namespace B25A_1

def u377 : ℤ := 0x8508c00000000001
def r377 : ℤ := u377 ^ 4 - u377 ^ 2 + 1
def p377 : ℤ := ((u377 - 1) ^ 2 * r377) / 3 + u377
def t377 : ℤ := u377 + 1
def y377 : ℤ := ((u377 - 1) * (2 * u377 ^ 2 - 1)) / 3
def t2_377 : ℤ := t377 ^ 2 - 2 * p377
def y2_377 : ℤ := t377 * y377
def h2_377 : ℤ :=
  (u377 ^ 8 - 4 * u377 ^ 7 + 5 * u377 ^ 6 - 4 * u377 ^ 4 + 6 * u377 ^ 3 - 4 * u377 ^ 2 -
    4 * u377 + 13) / 9

/-- Machine-checked Zexe / Aleo `BLS12-377` FFT 2-Adicity & `G_2` Sextic-Twist Cofactor Certificate:
    `2^47 ∣ (r - 1)`, `2^46 ∣ (p - 1)`, `4*p^2 = t_2^2 + 3*y_2^2`, `#E'(F_{p^2}) = r * h_2`,
    and Budroni-Pintore `3 * h_2 = (u - 1)^2 * p + (u^3 - u^2 - u + 4)`. -/
theorem bls12_377_g2_cofactor_cert :
    (r377 - 1) % (2 ^ 47) = 0 ∧
    (p377 - 1) % (2 ^ 46) = 0 ∧
    4 * p377 ^ 2 = t2_377 ^ 2 + 3 * y2_377 ^ 2 ∧
    (t2_377 - 3 * y2_377) % 2 = 0 ∧
    p377 ^ 2 + 1 - (t2_377 - 3 * y2_377) / 2 = r377 * h2_377 ∧
    3 * h2_377 = (u377 - 1) ^ 2 * p377 + (u377 ^ 3 - u377 ^ 2 - u377 + 4) := by
  unfold h2_377 t2_377 y2_377 p377 t377 y377 r377 u377
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B25A_1
