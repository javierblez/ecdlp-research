import Mathlib.Tactic.NormNum

namespace B11B_2

def pSecp : ℤ := 2 ^ 256 - 2 ^ 32 - 977
def nSecp : ℤ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def tSecp : ℤ := 0x14551231950b75fc4402da1722fc9baef
def ySecp : ℤ := 0xe4437ed6010e88286f547fa90abfe4c3
def cSecp : ℤ := 0x114ca50f7a8e2f3f657c1108d9d44cfd9
def dSecp : ℤ := 0xe4437ed6010e88286f547fa90abfe4c3

/-- Machine-checked `secp256k1` Frobenius trace, Hasse bound, and Cornacchia `j = 0` CM norm
    certificate: `t = p + 1 - n`, `t^2 < 4*p`, and `4*p = t^2 + 3*y^2`. -/
theorem secp256k1_hasse_cornacchia_cert :
    pSecp + 1 - nSecp = tSecp ∧
    tSecp ^ 2 < 4 * pSecp ∧
    4 * pSecp = tSecp ^ 2 + 3 * ySecp ^ 2 := by
  unfold pSecp nSecp tSecp ySecp
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Machine-checked `secp256k1` exact Eisenstein Frobenius `π = c + d*ω` splitting:
    `p = N(π) = c^2 - c*d + d^2`, `n = N(π - 1) = (c - 1)^2 - (c - 1)*d + d^2`, and `Tr(π) = 2c - d = t`. -/
theorem secp256k1_eisenstein_frobenius_cert :
    cSecp ^ 2 - cSecp * dSecp + dSecp ^ 2 = pSecp ∧
    (cSecp - 1) ^ 2 - (cSecp - 1) * dSecp + dSecp ^ 2 = nSecp ∧
    2 * cSecp - dSecp = tSecp := by
  unfold pSecp nSecp tSecp cSecp dSecp
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end B11B_2
