import Mathlib.Tactic.NormNum

namespace B21B_2

def u581 : ℤ := -0x140000381
def r581 : ℤ := u581 ^ 16 - u581 ^ 8 + 1
def p581 : ℤ := ((u581 - 1) ^ 2 * r581) / 3 + u581
def t581 : ℤ := u581 + 1
def y581 : ℤ := ((u581 - 1) * (2 * u581 ^ 8 - 1)) / 3
def beta581 : ℤ :=
  -(u581 ^ 17 - 3 * u581 ^ 16 + 4 * u581 ^ 15 - 4 * u581 ^ 14 + 4 * u581 ^ 13 - 4 * u581 ^ 12 +
    4 * u581 ^ 11 - 4 * u581 ^ 10 + 3 * u581 ^ 9 - 2 * u581 ^ 7 + 2 * u581 ^ 6 - 2 * u581 ^ 5 +
    2 * u581 ^ 4 - 2 * u581 ^ 3 + 2 * u581 ^ 2 - u581 + 2)

/-- Machine-checked 581-bit `BLS48-581` (`k = 48, j = 0, y^2 = x^3 + 1`) concrete certificate:
    exact `p % 12 = 7`, Cornacchia `4*p = t^2 + 3*y^2`, `r ∣ (p + 1 - t)`, point `(2, 3)` on
    `y^2 = x^3 + 1`, and concrete CM cube root `β_BLS48(u)` mod `p`. -/
theorem bls48_581_concrete_cert :
    ((u581 - 1) ^ 2 * r581) % 3 = 0 ∧
    p581 % 12 = 7 ∧
    4 * p581 = t581 ^ 2 + 3 * y581 ^ 2 ∧
    (p581 + 1 - t581) % r581 = 0 ∧
    (3 : ℤ) ^ 2 = 2 ^ 3 + 1 ∧
    (beta581 ^ 2 + beta581 + 1) % p581 = 0 ∧
    ((-u581 ^ 8) ^ 2 + (-u581 ^ 8) + 1) = r581 := by
  unfold p581 r581 t581 y581 beta581 u581
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B21B_2
