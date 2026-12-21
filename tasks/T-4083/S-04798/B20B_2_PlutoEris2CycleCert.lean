import Mathlib.Tactic.NormNum

namespace B20B_2

def pPluto : ℤ := 0x24000000000024000130e0000d7f70e4a803ca76f439266f443f9a5cda8a6c7be4a7a5fe8fadffd6a2a7e8c30006b9459ffffcd300000001
def qEris : ℤ := 0x24000000000024000130e0000d7f70e4a803ca76f439266f443f9a5c7a8a6c7be4a775fe8e177fd69ca7e85d60050af41ffffcd300000001
def yPluto : ℤ := 0x60000000000030000196800005ff0065a001ae513ffffde200000001

/-- Machine-checked Hopwood (2020) 446-bit `Pluto` / `Eris` `j = 0` 2-cycle (`y^2 = x^3 + 57`):
    both base fields satisfy `p ≡ q ≡ 1 (mod 12)` and `2^32 ∣ (p - 1), 2^32 ∣ (q - 1)`,
    exact 2-cycle traces `t_Pl + t_Er = 2`, shared Cornacchia `4*p = t_Pl^2 + 3*y^2` and
    `4*q = t_Er^2 + 3*y^2`, and universal generator `(-2, 7)` on `y^2 = x^3 + 57`. -/
theorem pluto_eris_2cycle_cert :
    let tPl := pPluto + 1 - qEris
    let tEr := qEris + 1 - pPluto
    pPluto % 12 = 1 ∧ qEris % 12 = 1 ∧
    (pPluto - 1) % (2 ^ 32) = 0 ∧ (qEris - 1) % (2 ^ 32) = 0 ∧
    tPl + tEr = 2 ∧
    4 * pPluto = tPl ^ 2 + 3 * yPluto ^ 2 ∧
    4 * qEris = tEr ^ 2 + 3 * yPluto ^ 2 ∧
    (7 : ℤ) ^ 2 = (-2 : ℤ) ^ 3 + 57 := by
  dsimp only
  unfold pPluto qEris yPluto
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B20B_2
