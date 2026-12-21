import Mathlib.Tactic.NormNum

namespace B30B_2

def u315 : ℤ := -(0xbfcfffff)
def r315 : ℤ := u315 ^ 8 - u315 ^ 4 + 1
def p315 : ℤ := ((u315 - 1) ^ 2 * r315) / 3 + u315
def beta315 : ℤ := 0x130dab75e66410d74163012df52170eb98f15488f36333295b4150f8208fee00bfcffffe

def u581 : ℤ := -(0x140000381)
def r581 : ℤ := u581 ^ 16 - u581 ^ 8 + 1
def p581 : ℤ := ((u581 - 1) ^ 2 * r581) / 3 + u581
def beta581 : ℤ := 0x2c68b75055dd5d1f4e2096384f2afa56583d66c1e5fcbed6ff46a846b5fa6aa73422b5fb82f4316694b9b60db5d62ab21f74f7421a205cd8e3f88e5de824de9ac5e1c79b90

/-- Machine-checked `BLS24-315` & `BLS48-581` Concrete CM Cube Root `β`, `G_1` Cofactor, and
    `BLS24-315` Hayashida Final-Exponentiation Certificate. -/
theorem bls24_315_and_bls48_581_cm_beta_certs :
    ((beta315 ^ 2 + beta315 + 1) % p315 = 0 ∧
     (-u315 ^ 4) ^ 2 + (-u315 ^ 4) + 1 = r315 ∧
     ((u315 - 1) ^ 2 / 3) * r315 = p315 + 1 - (u315 + 1) ∧
     r315 * ((u315 - 1) ^ 2 * (u315 + p315) * (u315 ^ 2 + p315 ^ 2) * (u315 ^ 4 + p315 ^ 4 - 1) + 3) =
       3 * (p315 ^ 8 - p315 ^ 4 + 1)) ∧
    ((beta581 ^ 2 + beta581 + 1) % p581 = 0 ∧
     (-u581 ^ 8) ^ 2 + (-u581 ^ 8) + 1 = r581 ∧
     ((u581 - 1) ^ 2 / 3) * r581 = p581 + 1 - (u581 + 1)) := by
  dsimp only [u315, r315, p315, beta315, u581, r581, p581, beta581]
  norm_num

end B30B_2
