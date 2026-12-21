import Mathlib.Tactic.NormNum

namespace B12B_2

def pPallas : ℤ := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
def pVesta : ℤ := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
def tPallas : ℤ := -0x47afc1f319ba33ffffffff
def tVesta : ℤ := 0x47afc1f319ba3400000001
def yPasta : ℤ := 0x93cd3a2c8198e2690c7c095a00000001
def zetaP : ℤ := 0x2d33357cb532458ed3552a23a8554e5005270d29d19fc7d27b7fd22f0201b547
def zetaQ : ℤ := 0x6819a58283e528e511db4d81cf70f5a0fed467d47c033af2aa9d2e050aa0e4f

/-- Machine-checked shared `j = 0` Cornacchia CM norm equations and universal generator `(-1, 2)`
    for both Halo 2 `Pallas` and `Vesta` (`y^2 = x^3 + 5`). -/
theorem pasta_shared_cornacchia_and_gen :
    4 * pPallas = tPallas ^ 2 + 3 * yPasta ^ 2 ∧
    4 * pVesta = tVesta ^ 2 + 3 * yPasta ^ 2 ∧
    (2 : ℤ) ^ 2 = (-1 : ℤ) ^ 3 + 5 := by
  unfold pPallas pVesta tPallas tVesta yPasta
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Machine-checked `Pallas` and `Vesta` non-trivial `j = 0` CM cube-root endomorphism constants
    `ζ_P ∈ F_{pPallas}` and `ζ_Q ∈ F_{pVesta}` certifying `φ(x, y) = (ζ*x, y)` on both curves. -/
theorem pasta_cm_cuberoot_certs :
    (1 < zetaP ∧ zetaP < pPallas) ∧
    (zetaP ^ 2 + zetaP + 1) % pPallas = 0 ∧
    (1 < zetaQ ∧ zetaQ < pVesta) ∧
    (zetaQ ^ 2 + zetaQ + 1) % pVesta = 0 := by
  unfold pPallas pVesta zetaP zetaQ
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩

end B12B_2
