import Mathlib.Tactic.NormNum

namespace B15B_1

def p224k : ℤ := 2 ^ 224 - 2 ^ 32 - 6803
def n224k : ℤ := 0x010000000000000000000000000001DCE8D2EC6184CAF0A971769FB1F7
def Gx224k : ℤ := 0xA1455B334DF099DF30FC28A169A467E9E47075A90F7E650EB6B7A45C
def Gy224k : ℤ := 0x7E089FED7FBA344282CAFBD6F7E319F7C0B0BD59E2CA4BDB556D61A5
def t224k : ℤ := -0x1dce8d2ec6184caf0a972769fcc89
def y224k : ℤ := 0x6b8cf07d4ca75c88957d9d670591
def beta224k : ℤ := 0x1f178ffa4b17c89e6f73aece2aad57af4c0a748b63c830947b27e04

/-- Machine-checked SEC2 `secp224k1` (`j = 0`, `y^2 = x^3 + 5`) generator, CM cube root `β`,
    and exact Cornacchia `4*p = t^2 + 3*y^2` certificate. -/
theorem secp224k1_concrete_cert :
    p224k % 12 = 1 ∧
    p224k + 1 - n224k = t224k ∧
    4 * p224k = t224k ^ 2 + 3 * y224k ^ 2 ∧
    (Gy224k ^ 2 - (Gx224k ^ 3 + 5)) % p224k = 0 ∧
    (1 < beta224k ∧ beta224k < p224k) ∧
    (beta224k ^ 2 + beta224k + 1) % p224k = 0 := by
  unfold p224k n224k Gx224k Gy224k t224k y224k beta224k
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩

end B15B_1
