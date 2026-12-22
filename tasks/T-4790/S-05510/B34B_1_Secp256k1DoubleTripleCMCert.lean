import Mathlib.Tactic.NormNum

namespace B34B_1

def pSecp : ℤ := 2 ^ 256 - 2 ^ 32 - 977
def GxSecp : ℤ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
def GySecp : ℤ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
def betaSecp : ℤ := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
def l2Secp : ℤ := 91914383230618135761690975197207778399550061809281766160147273830617914855857
def dxSecp : ℤ := 89565891926547004231252920425935692360644145829622209833684329913297188986597
def dySecp : ℤ := 12158399299693830322967808612713398636155367887041628176798871954788371653930
def l3Secp : ℤ := 23578750110654438173404407907450265080473019639451825850605815020978465167024
def txSecp : ℤ := 112711660439710606056748659173929673102114977341539408544630613555209775888121
def tySecp : ℤ := 25583027980570883691656905877401976406448868254816295069919888960541586679410

/-- Concrete Official Bitcoin / SEC2 `secp256k1` (`y^2 = x^3 + 7`) Generator `G` Doubling `[2]G`,
    Tripling `[3]G` & GLV CM Orbit Cancellation `G + φ(G) = -φ^2(G)` Certificate. -/
theorem secp256k1_double_triple_and_cm_cert :
    (GySecp ^ 2 % pSecp = (GxSecp ^ 3 + 7) % pSecp) ∧
    ((2 * GySecp * l2Secp) % pSecp = (3 * GxSecp ^ 2) % pSecp ∧
     dxSecp = (l2Secp ^ 2 - 2 * GxSecp) % pSecp ∧
     dySecp = (l2Secp * (GxSecp - dxSecp) - GySecp) % pSecp ∧
     dySecp ^ 2 % pSecp = (dxSecp ^ 3 + 7) % pSecp) ∧
    (((dxSecp - GxSecp) * l3Secp) % pSecp = (dySecp - GySecp) % pSecp ∧
     txSecp = (l3Secp ^ 2 - GxSecp - dxSecp) % pSecp ∧
     tySecp = (l3Secp * (GxSecp - txSecp) - GySecp) % pSecp ∧
     tySecp ^ 2 % pSecp = (txSecp ^ 3 + 7) % pSecp) ∧
    ((betaSecp ^ 2 + betaSecp + 1) % pSecp = 0 ∧
     (-GxSecp - betaSecp * GxSecp) % pSecp = (betaSecp ^ 2 * GxSecp) % pSecp) := by
  unfold pSecp GxSecp GySecp betaSecp l2Secp dxSecp dySecp l3Secp txSecp tySecp
  norm_num

end B34B_1
