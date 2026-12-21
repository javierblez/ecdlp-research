import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B09D_2

/-- Exact `BN254` (`alt_bn128`, Ethereum EIP-196/197, `j = 0`, `y^2 = x^3 + 3`) seed `u`. -/
def uBN : ℤ := 4965661367192848881
def pBN : ℤ := 36 * uBN ^ 4 + 36 * uBN ^ 3 + 24 * uBN ^ 2 + 6 * uBN + 1
def nBN : ℤ := 36 * uBN ^ 4 + 36 * uBN ^ 3 + 18 * uBN ^ 2 + 6 * uBN + 1
def tBN : ℤ := 6 * uBN ^ 2 + 1
def yBN : ℤ := 6 * uBN ^ 2 + 4 * uBN + 1

/-- Machine-checked `BN254` concrete parameter certificate: prime-order curve `#E(F_p) = nBN`,
    exact CM norm `4*p = t^2 + 3*y^2`, `p ≡ 7 (mod 12)`, and `p = n + 6*u^2`. -/
theorem bn254_concrete_cert :
    pBN + 1 - tBN = nBN ∧
    4 * pBN = tBN ^ 2 + 3 * yBN ^ 2 ∧
    pBN % 12 = 7 ∧
    pBN = nBN + 6 * uBN ^ 2 := by
  unfold pBN nBN tBN yBN uBN
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact `k = 12` embedding-degree divisibility `nBN ∣ (pBN^4 - pBN^2 + 1)` for `BN254`. -/
theorem bn254_n_dvd_phi12 : nBN ∣ (pBN ^ 4 - pBN ^ 2 + 1) := by
  have hp : pBN = 6 * uBN ^ 2 + nBN := by
    have := bn254_concrete_cert.2.2.2
    rw [this]; ring
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (by unfold nBN uBN; norm_num :
    ((6 * uBN ^ 2) ^ 4 - (6 * uBN ^ 2) ^ 2 + 1) % nBN = 0)
  rw [hp]
  refine ⟨q + (4 * (6 * uBN ^ 2) ^ 3 - 2 * (6 * uBN ^ 2) +
      nBN * (6 * (6 * uBN ^ 2) ^ 2 - 1) + 4 * (6 * uBN ^ 2) * nBN ^ 2 + nBN ^ 3), ?_⟩
  calc (6 * uBN ^ 2 + nBN) ^ 4 - (6 * uBN ^ 2 + nBN) ^ 2 + 1
      = ((6 * uBN ^ 2) ^ 4 - (6 * uBN ^ 2) ^ 2 + 1) +
        nBN * (4 * (6 * uBN ^ 2) ^ 3 - 2 * (6 * uBN ^ 2) +
          nBN * (6 * (6 * uBN ^ 2) ^ 2 - 1) + 4 * (6 * uBN ^ 2) * nBN ^ 2 + nBN ^ 3) := by ring
    _ = nBN * q + nBN * (4 * (6 * uBN ^ 2) ^ 3 - 2 * (6 * uBN ^ 2) +
          nBN * (6 * (6 * uBN ^ 2) ^ 2 - 1) + 4 * (6 * uBN ^ 2) * nBN ^ 2 + nBN ^ 3) := by rw [hq]
    _ = nBN * (q + (4 * (6 * uBN ^ 2) ^ 3 - 2 * (6 * uBN ^ 2) +
          nBN * (6 * (6 * uBN ^ 2) ^ 2 - 1) + 4 * (6 * uBN ^ 2) * nBN ^ 2 + nBN ^ 3)) := by ring

end B09D_2
