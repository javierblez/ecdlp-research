import Mathlib.Tactic.NormNum

namespace B15B_2

def p192k : ℤ := 2 ^ 192 - 2 ^ 32 - 4553
def n192k : ℤ := 0xFFFFFFFFFFFFFFFFFFFFFFFE26F2FC170F69466A74DEFD8D
def Gx192k : ℤ := 0xDB4FF10EC057E9AE26B07D0280B7F4341DA5D1B1EAE06C7D
def Gy192k : ℤ := 0x9B2F2F6D9C5628A7844163D015BE86344082AA88D95E2F9D
def t192k : ℤ := 0x1d90d03e8f096b9948b20f0ab
def y192k : ℤ := 0x71169be7330b3038edb025f1
def beta192k : ℤ := 0x447a96e6c647963e2f7809feaab46947f34b0aa3ca0bba74

/-- Machine-checked SEC2 `secp192k1` (`j = 0`, `y^2 = x^3 + 3`) generator, CM cube root `β`,
    and exact Cornacchia `4*p = t^2 + 3*y^2` certificate. -/
theorem secp192k1_concrete_cert :
    p192k % 12 = 7 ∧
    p192k + 1 - n192k = t192k ∧
    4 * p192k = t192k ^ 2 + 3 * y192k ^ 2 ∧
    (Gy192k ^ 2 - (Gx192k ^ 3 + 3)) % p192k = 0 ∧
    (1 < beta192k ∧ beta192k < p192k) ∧
    (beta192k ^ 2 + beta192k + 1) % p192k = 0 := by
  unfold p192k n192k Gx192k Gy192k t192k y192k beta192k
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩

end B15B_2
