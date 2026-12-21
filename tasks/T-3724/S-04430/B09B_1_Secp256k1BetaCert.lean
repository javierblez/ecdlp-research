import Mathlib.Tactic.NormNum

namespace B09B_1

/-- Exact `secp256k1` (`j = 0`, `y^2 = x^3 + 7`) prime modulus `p = 2^256 - 2^32 - 977`. -/
def pSecp : ℤ := 2 ^ 256 - 2 ^ 32 - 977

/-- Standard `secp256k1` non-trivial cube root of unity `β ∈ F_p` defining `φ(x, y) = (β*x, y)`. -/
def betaSecp : ℤ := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee

/-- Machine-checked `secp256k1` base-field CM endomorphism certificate:
    `1 < β < p`, `β^2 + β + 1 ≡ 0 (mod p)`, `β^3 ≡ 1 (mod p)`, `p ≡ 1 (mod 3)`, `p ≡ 3 (mod 4)`. -/
theorem secp256k1_beta_cm_cert :
    (1 < betaSecp ∧ betaSecp < pSecp) ∧
    (betaSecp ^ 2 + betaSecp + 1) % pSecp = 0 ∧
    (betaSecp ^ 3) % pSecp = 1 ∧
    pSecp % 3 = 1 ∧
    pSecp % 4 = 3 := by
  unfold pSecp betaSecp
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact divisibility form `pSecp ∣ (betaSecp ^ 2 + betaSecp + 1)` certifying `φ` on `secp256k1`. -/
theorem secp256k1_p_dvd_beta_cyclotomic : pSecp ∣ (betaSecp ^ 2 + betaSecp + 1) := by
  have h := secp256k1_beta_cm_cert.2.1
  exact Int.dvd_of_emod_eq_zero h

end B09B_1
