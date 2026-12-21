import Mathlib.Tactic.NormNum

namespace B22B_2

def u382 : ℤ := -0x400011000000000000000001
def p382 : ℤ := 36 * u382 ^ 4 + 36 * u382 ^ 3 + 24 * u382 ^ 2 + 6 * u382 + 1
def r382 : ℤ := 36 * u382 ^ 4 + 36 * u382 ^ 3 + 18 * u382 ^ 2 + 6 * u382 + 1
def t382 : ℤ := 6 * u382 ^ 2 + 1
def y382 : ℤ := 6 * u382 ^ 2 + 4 * u382 + 1
def beta382 : ℤ := 18 * u382 ^ 3 + 18 * u382 ^ 2 + 9 * u382 + 1
def lam382 : ℤ := 36 * u382 ^ 3 + 18 * u382 ^ 2 + 6 * u382 + 1

/-- Machine-checked arkworks / Zexe 382-bit `BN382` (`k = 12, j = 0, y^2 = x^3 + 2`) certificate:
    `p % 12 = 7`, Cornacchia `4*p = t^2 + 3*y^2`, cofactor-1 order `p + 1 - t = r`,
    generator `(-1, 1)` on `y^2 = x^3 + 2`, and closed-form CM cube roots `β_BN(u)` and `λ_BN(u)`. -/
theorem bn382_concrete_cert :
    p382 % 12 = 7 ∧
    4 * p382 = t382 ^ 2 + 3 * y382 ^ 2 ∧
    p382 + 1 - t382 = r382 ∧
    (1 : ℤ) ^ 2 = (-1 : ℤ) ^ 3 + 2 ∧
    (beta382 ^ 2 + beta382 + 1) % p382 = 0 ∧
    (lam382 ^ 2 + lam382 + 1) % r382 = 0 := by
  unfold p382 r382 t382 y382 beta382 lam382 u382
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B22B_2
