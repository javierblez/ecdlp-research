import Mathlib.Tactic.NormNum

namespace B13B_1

def uBLS : ℤ := -0xd201000000010000
def rBLS : ℤ := uBLS ^ 4 - uBLS ^ 2 + 1
def pBLS : ℤ := ((uBLS - 1) ^ 2 * rBLS) / 3 + uBLS
def beta381 : ℤ := 0x1a0111ea397fe699ec02408663d4de85aa0d857d89759ad4897d29650fb85f9b409427eb4f49fffd8bfd00000000aaac
def lam381 : ℤ := 0x73eda753299d7d483339d80809a1d804a7780001fffcb7fcfffffffe00000001

/-- Machine-checked `BLS12-381` base-field CM cube root `β_381` and scalar eigenvalue `λ_381 ≡ -u^2 (mod r)`. -/
theorem bls12_381_endo_beta_lambda_cert :
    (1 < beta381 ∧ beta381 < pBLS) ∧
    (beta381 ^ 2 + beta381 + 1) % pBLS = 0 ∧
    (beta381 ^ 3) % pBLS = 1 ∧
    (1 < lam381 ∧ lam381 < rBLS) ∧
    (lam381 + uBLS ^ 2) % rBLS = 0 ∧
    (lam381 ^ 2 + lam381 + 1) % rBLS = 0 := by
  unfold pBLS rBLS uBLS beta381 lam381
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Exact divisibility form certifying both `pBLS ∣ (β^2 + β + 1)` and `rBLS ∣ (λ^2 + λ + 1)`. -/
theorem bls12_381_endo_dvd_certs :
    pBLS ∣ (beta381 ^ 2 + beta381 + 1) ∧ rBLS ∣ (lam381 ^ 2 + lam381 + 1) :=
  ⟨Int.dvd_of_emod_eq_zero bls12_381_endo_beta_lambda_cert.2.1,
   Int.dvd_of_emod_eq_zero bls12_381_endo_beta_lambda_cert.2.2.2.2.2⟩

end B13B_1
