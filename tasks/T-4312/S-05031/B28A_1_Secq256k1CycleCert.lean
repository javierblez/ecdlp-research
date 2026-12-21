import Mathlib.Tactic.NormNum

namespace B28A_1

def pSecp : ℤ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
def nSecp : ℤ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def tSecq : ℤ := -432420386565659656852420866390673177325
def ySecq : ℤ := 303414439467246543595250775667605759171
def yPt : ℤ := 0xc7c97045a2074634909abdf82c9bd0248916189041f2af0c1b800d1ffc278c0
def lamSecp : ℤ := 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72
def betaSecp : ℤ := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee

/-- Machine-checked Nova/Halo 2 `secq256k1` (`secp256k1` `j = 0` 2-cycle partner, `y^2 = x^3 + 7`)
    Certificate: verifies exact Cornacchia norm, on-curve point `(1, yPt)`, and dual CM cube-root swap! -/
theorem secq256k1_cycle_cert :
    (nSecp + 1 - tSecq = pSecp) ∧
    (4 * nSecp = tSecq ^ 2 + 3 * ySecq ^ 2) ∧
    ((yPt ^ 2 - (1 ^ 3 + 7)) % nSecp = 0) ∧
    ((lamSecp ^ 2 + lamSecp + 1) % nSecp = 0) ∧
    ((betaSecp ^ 2 + betaSecp + 1) % pSecp = 0) := by
  dsimp only [pSecp, nSecp, tSecq, ySecq, yPt, lamSecp, betaSecp]
  norm_num

end B28A_1
