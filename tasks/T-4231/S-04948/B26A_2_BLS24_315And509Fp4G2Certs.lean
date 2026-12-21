import Mathlib.Tactic.NormNum

namespace B26A_2

def u315 : ℤ := -(0xbfcfffff)
def r315 : ℤ := u315 ^ 8 - u315 ^ 4 + 1
def p315 : ℤ := ((u315 - 1) ^ 2 * r315) / 3 + u315
def t315 : ℤ := u315 + 1
def y315 : ℤ := ((u315 - 1) * (2 * u315 ^ 4 - 1)) / 3

def u509 : ℤ := -(2 ^ 51) - 2 ^ 28 + 2 ^ 11 - 1
def r509 : ℤ := u509 ^ 8 - u509 ^ 4 + 1
def p509 : ℤ := ((u509 - 1) ^ 2 * r509) / 3 + u509
def t509 : ℤ := u509 + 1
def y509 : ℤ := ((u509 - 1) * (2 * u509 ^ 4 - 1)) / 3

/-- Machine-checked `BLS24-315` (1258-bit `F_{p^4}` order) & `BLS24-509` (2034-bit `F_{p^4}` order)
    `G_2` Sextic-Twist Certificates:
    verifies exact quartic Cornacchia norms `4*p^4 = t_4^2 + 3*y_4^2`, evenness `2 ∣ (t_4 - 3*y_4)`,
    and exact `G_2` subgroup divisibility `r ∣ (p^4 + 1 - (t_4 - 3*y_4)/2)` for both curves! -/
theorem bls24_315_and_509_fp4_g2_certs :
    let t2_315 := t315 ^ 2 - 2 * p315
    let y2_315 := t315 * y315
    let t4_315 := t2_315 ^ 2 - 2 * p315 ^ 2
    let y4_315 := t2_315 * y2_315
    let ordG2_315 := p315 ^ 4 + 1 - (t4_315 - 3 * y4_315) / 2
    let t2_509 := t509 ^ 2 - 2 * p509
    let y2_509 := t509 * y509
    let t4_509 := t2_509 ^ 2 - 2 * p509 ^ 2
    let y4_509 := t2_509 * y2_509
    let ordG2_509 := p509 ^ 4 + 1 - (t4_509 - 3 * y4_509) / 2
    (4 * p315 ^ 4 = t4_315 ^ 2 + 3 * y4_315 ^ 2 ∧ (t4_315 - 3 * y4_315) % 2 = 0 ∧ ordG2_315 % r315 = 0) ∧
    (4 * p509 ^ 4 = t4_509 ^ 2 + 3 * y4_509 ^ 2 ∧ (t4_509 - 3 * y4_509) % 2 = 0 ∧ ordG2_509 % r509 = 0) := by
  dsimp only [u315, r315, p315, t315, y315, u509, r509, p509, t509, y509]
  norm_num

end B26A_2
