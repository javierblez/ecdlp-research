import Mathlib.Tactic.NormNum

namespace B09B_2

/-- Exact `secp256k1` prime group order `n`. -/
def nSecp : ℤ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Exact `secp256k1` GLV endomorphism scalar eigenvalue `λ` (`φ(P) = λ • P`). -/
def lamSecp : ℤ := 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72

/-- Production `libsecp256k1` short GLV lattice basis `v1 = (a1, b1)`, `v2 = (a2, b2)`. -/
def a1Secp : ℤ :=  0x3086d221a7d46bcde86c90e49284eb15
def b1Secp : ℤ := -0xe4437ed6010e88286f547fa90abfe4c3
def a2Secp : ℤ :=  0x114ca50f7a8e2f3f657c1108d9d44cfd8
def b2Secp : ℤ :=  0x3086d221a7d46bcde86c90e49284eb15

/-- Machine-checked `secp256k1` GLV eigenvalue certificate: `λ^2 + λ + 1 ≡ 0 (mod n)` and `λ^3 ≡ 1 (mod n)`. -/
theorem secp256k1_lambda_cert :
    (1 < lamSecp ∧ lamSecp < nSecp) ∧
    (lamSecp ^ 2 + lamSecp + 1) % nSecp = 0 ∧
    (lamSecp ^ 3) % nSecp = 1 := by
  unfold nSecp lamSecp
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Machine-checked `libsecp256k1` short GLV basis certificate: both `v1, v2` lie in the exact
    GLV kernel `{(x, y) : x + λ*y ≡ 0 (mod n)}`, span the full lattice (`det = n`), and satisfy
    `|a1|, |b1|, |a2|, |b2| < 2^129` (half-bitlength scalar splitting). -/
theorem secp256k1_glv_basis_cert :
    (a1Secp + lamSecp * b1Secp) % nSecp = 0 ∧
    (a2Secp + lamSecp * b2Secp) % nSecp = 0 ∧
    a1Secp * b2Secp - a2Secp * b1Secp = nSecp ∧
    a1Secp ^ 2 + b1Secp ^ 2 < 2 * (2 ^ 256) ∧
    a2Secp ^ 2 + b2Secp ^ 2 < 2 * (2 ^ 256) := by
  unfold nSecp lamSecp a1Secp b1Secp a2Secp b2Secp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B09B_2
