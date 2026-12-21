import Mathlib.Tactic.NormNum

namespace B25A_2

def u761 : ℤ := 0x8508c00000000001
def r761 : ℤ := ((u761 - 1) ^ 2 * (u761 ^ 4 - u761 ^ 2 + 1)) / 3 + u761
def t0_761 : ℤ := u761 ^ 5 - 3 * u761 ^ 4 + 3 * u761 ^ 3 - u761 + 3
def tBW6 : ℤ := t0_761 + 13 * r761
def yBW6 : ℤ := t0_761 / 3 + 9 * r761
def pBW6 : ℤ := (tBW6 ^ 2 + 3 * yBW6 ^ 2) / 4

/-- Machine-checked 761-bit `BW6-761` (`k = 6, j = 0`) Dual `F_p` `G_1`/`G_2` Sextic-Twist Certificate:
    BOTH `E(F_p)` (`G_1`, trace `t`) AND its distinct sextic twist `E'(F_p)` (`G_2`, trace `(t + 3*y)/2`,
    defined over `F_p` itself!) have orders divisible by `r_761 = p_BLS12-377`, with `#E - #E' = 7 * r_761`. -/
theorem bw6_761_dual_fp_g1_g2_cert :
    (tBW6 + 3 * yBW6) % 2 = 0 ∧
    (pBW6 + 1 - tBW6) % r761 = 0 ∧
    (pBW6 + 1 - (tBW6 + 3 * yBW6) / 2) % r761 = 0 ∧
    (pBW6 + 1 - tBW6) - (pBW6 + 1 - (tBW6 + 3 * yBW6) / 2) = 7 * r761 ∧
    0 < (pBW6 + 1 - (tBW6 + 3 * yBW6) / 2) / r761 := by
  unfold pBW6 tBW6 yBW6 t0_761 r761 u761
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B25A_2
