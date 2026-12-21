import Mathlib.Tactic.NormNum

namespace B20B_1

def u509 : ℤ := -(2 ^ 51) - 2 ^ 28 + 2 ^ 11 - 1
def r509 : ℤ := u509 ^ 8 - u509 ^ 4 + 1
def p509 : ℤ := ((u509 - 1) ^ 2 * r509) / 3 + u509
def t509 : ℤ := u509 + 1
def y509 : ℤ := ((u509 - 1) * (2 * u509 ^ 4 - 1)) / 3
def beta509 : ℤ := -(u509 ^ 9 - 3 * u509 ^ 8 + 4 * u509 ^ 7 - 4 * u509 ^ 6 + 3 * u509 ^ 5 -
  2 * u509 ^ 3 + 2 * u509 ^ 2 - u509 + 2)

/-- Machine-checked 509-bit `BLS24-509` (`k = 24, j = 0, y^2 = x^3 + 1`) certificate:
    exact `p % 12 = 7`, Cornacchia `4*p = t^2 + 3*y^2`, `r ∣ (p + 1 - t)`, point `(2, 3)` on
    `y^2 = x^3 + 1`, and closed-form CM cube roots `β(u)` mod `p` and `-u^4` mod `r`. -/
theorem bls24_509_concrete_cert :
    ((u509 - 1) ^ 2 * r509) % 3 = 0 ∧
    p509 % 12 = 7 ∧
    4 * p509 = t509 ^ 2 + 3 * y509 ^ 2 ∧
    (p509 + 1 - t509) % r509 = 0 ∧
    (3 : ℤ) ^ 2 = 2 ^ 3 + 1 ∧
    (beta509 ^ 2 + beta509 + 1) % p509 = 0 ∧
    ((-u509 ^ 4) ^ 2 + (-u509 ^ 4) + 1) = r509 := by
  unfold p509 r509 t509 y509 beta509 u509
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B20B_1
