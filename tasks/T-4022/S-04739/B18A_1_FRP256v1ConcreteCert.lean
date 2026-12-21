import Mathlib.Tactic.NormNum

namespace B18A_1

def pFRP : ℤ := 0xF1FD178C0B3AD58F10126DE8CE42435B3961ADBCABC8CA6DE8FCF353D86E9C03
def aFRP : ℤ := 0xF1FD178C0B3AD58F10126DE8CE42435B3961ADBCABC8CA6DE8FCF353D86E9C00
def bFRP : ℤ := 0xEE353FCA5428A9300D4ABA754A44C00FDFEC0C9AE4B1A1803075ED967B7BB73F
def GxFRP : ℤ := 0xB6B3D4C356C139EB31183D4749D423958C27D2DCAF98B70164C97A2DD98F5CFF
def GyFRP : ℤ := 0x6142E0F7C8B204911F9271F0F3ECEF8C2701C307E8E4C9E183115A1554062CFB
def nFRP : ℤ := 0xF1FD178C0B3AD58F10126DE8CE42435B53DC67E140D2BF941FFDD459C6D655E1

/-- Machine-checked ANSSI `FRP256v1` curve certificate: `a = p - 3`, `p % 12 = 11`, generator `G`
    on `y^2 = x^3 - 3*x + b (mod p)`, non-singular discriminant, and strict Hasse bound. -/
theorem frp256v1_concrete_cert :
    aFRP = pFRP - 3 ∧
    pFRP % 12 = 11 ∧
    (GyFRP ^ 2 - (GxFRP ^ 3 - 3 * GxFRP + bFRP)) % pFRP = 0 ∧
    (4 * (-3 : ℤ) ^ 3 + 27 * bFRP ^ 2) % pFRP ≠ 0 ∧
    (pFRP + 1 - nFRP) ^ 2 < 4 * pFRP := by
  unfold pFRP aFRP bFRP GxFRP GyFRP nFRP
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B18A_1
