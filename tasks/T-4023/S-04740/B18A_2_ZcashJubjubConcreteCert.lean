import Mathlib.Tactic.NormNum

namespace B18A_2

def u381 : ℤ := -0xd201000000010000
def qJub : ℤ := u381 ^ 4 - u381 ^ 2 + 1
def rJub : ℤ := 0x0e7db4ea6533afa906673b0101343b00a6682093ccc81082d0970e5ed6f72cb7
def dJub : ℤ := 0x2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1
def GxJub : ℤ := 0x11dafe5d23e1218086a365b99fbf3d3be72f6afd7d1f72623e6b071492d1122b
def GyJub : ℤ := 0x1d523cf1ddab1a1793132e78c866c0c33e26ba5cc220fed7cc3f870e59d292aa

/-- Machine-checked Zcash Sapling `Jubjub` Twisted Edwards curve certificate over `F_{r_BLS12-381}`:
    `d ≡ -10240 / 10241 (mod q)`, official generator `(Gx, Gy)` on `-u^2 + v^2 = 1 + d*u^2*v^2`,
    and exact cofactor-8 group order satisfying `(q + 1 - 8*r_Jub)^2 < 4*q`. -/
theorem zcash_jubjub_concrete_cert :
    qJub % 4 = 1 ∧
    (10241 * dJub + 10240) % qJub = 0 ∧
    (-GxJub ^ 2 + GyJub ^ 2 - (1 + dJub * GxJub ^ 2 * GyJub ^ 2)) % qJub = 0 ∧
    (10241 * (GyJub ^ 2 - GxJub ^ 2 - 1) + 10240 * GxJub ^ 2 * GyJub ^ 2) % qJub = 0 ∧
    (qJub + 1 - 8 * rJub) ^ 2 < 4 * qJub := by
  unfold qJub u381 rJub dJub GxJub GyJub
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B18A_2
