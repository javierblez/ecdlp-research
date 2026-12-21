import Mathlib.Tactic.NormNum

namespace B14B_2

def u377 : ℤ := 9586122913090633729
def r377 : ℤ := u377 ^ 4 - u377 ^ 2 + 1
def p377 : ℤ := ((u377 - 1) ^ 2 * r377) / 3 + u377
def G1x377 : ℤ := 0x8848defe740a67c8fc6225bf87ff5485951e2caa9d41bb188282c8bd37cb5cd5481512ffcd394eeab9b16eb21be9ef
def G1y377 : ℤ := 0x1914a69c5102eff1f674f5d30afeec4bd7fb348ca3e52d96d182ad44fb82305c2fe3d3634a9591afd82de55559c8ea6
def beta377 : ℤ := 0x1ae3a4617c510eabc8756ba8f8c524eb8882a75cc9bc8e359064ee822fb5bffd1e945779fffffffffffffffffffffff
def lam377 : ℤ := 0x12ab655e9a2ca55660b44d1e5c37b00114885f32400000000000000000000000

/-- Machine-checked `BLS12-377` (`y^2 = x^3 + 1`) `G1` generator and CM endomorphism constants. -/
theorem bls12_377_G1_and_endo_cert :
    (0 < G1x377 ∧ G1x377 < p377 ∧ 0 < G1y377 ∧ G1y377 < p377) ∧
    (G1y377 ^ 2 - (G1x377 ^ 3 + 1)) % p377 = 0 ∧
    (1 < beta377 ∧ beta377 < p377) ∧
    (beta377 ^ 2 + beta377 + 1) % p377 = 0 ∧
    (lam377 + u377 ^ 2) % r377 = 0 ∧
    (lam377 ^ 2 + lam377 + 1) % r377 = 0 := by
  unfold p377 r377 u377 G1x377 G1y377 beta377 lam377
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

end B14B_2
