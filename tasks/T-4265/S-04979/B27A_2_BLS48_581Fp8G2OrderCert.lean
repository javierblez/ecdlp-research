import Mathlib.Tactic.NormNum

namespace B27A_2

def u581 : ℤ := -(0x140000381)
def r581 : ℤ := u581 ^ 16 - u581 ^ 8 + 1
def p581 : ℤ := ((u581 - 1) ^ 2 * r581) / 3 + u581
def t581 : ℤ := u581 + 1
def y581 : ℤ := ((u581 - 1) * (2 * u581 ^ 8 - 1)) / 3

/-- Machine-checked 4,642-bit `BLS48-581` (`k = 48, j = 0`) `F_{p^8}` `G_2` Sextic-Twist Order Certificate:
    certifies the complete Cornacchia Frobenius tower `p → p^2 → p^4 → p^8` and exact `G_2` subgroup
    divisibility `r_581 ∣ (p^8 + 1 - (t_8 - 3*y_8)/2)`! -/
theorem bls48_581_fp8_g2_order_cert :
    let t2 := t581 ^ 2 - 2 * p581
    let y2 := t581 * y581
    let t4 := t2 ^ 2 - 2 * p581 ^ 2
    let y4 := t2 * y2
    let t8 := t4 ^ 2 - 2 * p581 ^ 4
    let y8 := t4 * y4
    let ordG2 := p581 ^ 8 + 1 - (t8 - 3 * y8) / 2
    (4 * p581 = t581 ^ 2 + 3 * y581 ^ 2) ∧
    (4 * p581 ^ 2 = t2 ^ 2 + 3 * y2 ^ 2) ∧
    (4 * p581 ^ 4 = t4 ^ 2 + 3 * y4 ^ 2) ∧
    (4 * p581 ^ 8 = t8 ^ 2 + 3 * y8 ^ 2) ∧
    ((t8 - 3 * y8) % 2 = 0 ∧ ordG2 % r581 = 0) := by
  dsimp only [u581, r581, p581, t581, y581]
  norm_num

end B27A_2
