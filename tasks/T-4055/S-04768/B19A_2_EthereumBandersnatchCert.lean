import Mathlib.Tactic.NormNum

namespace B19A_2

def u381 : ℤ := -0xd201000000010000
def qBS : ℤ := u381 ^ 4 - u381 ^ 2 + 1
def rBS : ℤ := 0x1cfb69d4ca675f520cce760202687600ff8f87007419047174fd06b52876e7e1
def dNumBS : ℤ := 138827208126141220649022263972958607803
def dDenBS : ℤ := 171449701953573178309673572579671231137
def dBS : ℤ := 0x6389c12633c267cbc66e3bf86be3b6d8cb66677177e54f92b369f2f5188d58e7
def GxBS : ℤ := 0x29c132cc2c0b34c5743711777bbe42f32b79c022ad998465e1e71866a252ae18
def GyBS : ℤ := 0x2a6c669eda123e0f157d8b50badcd586358cad81eee464605e3167b6cc974166
def vBS : ℤ := 0x102967ddcabd1ebbf1c4b23447ac3e88
def lamBS : ℤ := 0x13b4f3dc4a39a493edf849562b38c72bcfc49db970a5056ed13d21408783df05

/-- Machine-checked Ethereum Verkle Trees `Bandersnatch` certificate (Masson-Sanso-Zhang 2021):
    exact `d = dNum / dDen (mod q)`, official generator on `-5*x^2 + y^2 = 1 + d*x^2*y^2`,
    exact `D = -8` Cornacchia CM norm `4*q = (q + 1 - 4*r)^2 + 8*v^2`, and GLV root `λ^2 + 2 ≡ 0 (mod r)`. -/
theorem ethereum_bandersnatch_cert :
    (dDenBS * dBS - dNumBS) % qBS = 0 ∧
    (-5 * GxBS ^ 2 + GyBS ^ 2 - (1 + dBS * GxBS ^ 2 * GyBS ^ 2)) % qBS = 0 ∧
    4 * qBS = (qBS + 1 - 4 * rBS) ^ 2 + 8 * vBS ^ 2 ∧
    (0 < lamBS ∧ lamBS < rBS ∧ (lamBS ^ 2 + 2) % rBS = 0) := by
  unfold qBS u381 rBS dNumBS dDenBS dBS GxBS GyBS vBS lamBS
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩⟩

end B19A_2
