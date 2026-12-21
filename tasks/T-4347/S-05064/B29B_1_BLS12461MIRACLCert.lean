import Mathlib.Tactic.NormNum

namespace B29B_1

def u461 : ℤ := -(2 ^ 77) + 2 ^ 50 + 2 ^ 33
def r461 : ℤ := u461 ^ 4 - u461 ^ 2 + 1
def p461 : ℤ := ((u461 - 1) ^ 2 * r461) / 3 + u461
def t461 : ℤ := u461 + 1
def y461 : ℤ := ((u461 - 1) * (2 * u461 ^ 2 - 1)) / 3
def beta461 : ℤ := 0x1fffffebfff605000502613f0e89875433cf4777115796db7bcc6047200c47f0fff6fffe7ffffe00000040001fffffffe

/-- Machine-checked MIRACL 461-bit `BLS12-461` (`k = 12, j = 0`) Certificate:
    certifies `p % 12 = 7`, base & quadratic Cornacchia norms, `G_1` & `F_{p^2}` `G_2` subgroup
    divisibilities, and exact CM cube roots `β_461` and `-u^2`! -/
theorem bls12_461_miracl_cert :
    let t2 := t461 ^ 2 - 2 * p461
    let y2 := t461 * y461
    let ordG2 := p461 ^ 2 + 1 - (t2 - 3 * y2) / 2
    (p461 % 12 = 7 ∧ 4 * p461 = t461 ^ 2 + 3 * y461 ^ 2 ∧ 4 * p461 ^ 2 = t2 ^ 2 + 3 * y2 ^ 2) ∧
    ((p461 + 1 - t461) % r461 = 0 ∧ (t2 - 3 * y2) % 2 = 0 ∧ ordG2 % r461 = 0) ∧
    ((beta461 ^ 2 + beta461 + 1) % p461 = 0 ∧ (-u461 ^ 2) ^ 2 + (-u461 ^ 2) + 1 = r461) := by
  dsimp only [u461, r461, p461, t461, y461, beta461]
  norm_num

end B29B_1
