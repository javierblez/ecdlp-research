import Mathlib.Tactic.Ring

namespace B04B_1

def bls_r (m : ℕ) (u : ℤ) : ℤ := u ^ (2 * m) - u ^ m + 1
def bls_t (u : ℤ) : ℤ := u + 1
def bls_3p (m : ℕ) (u : ℤ) : ℤ := (u - 1) ^ 2 * bls_r m u + 3 * u

/-- Unified BLS-`6m` cofactor identity for every `m : ℕ` (covering BLS6, BLS12, BLS24, BLS48, ...):
    `3 * (p_m(u) + 1 - t(u)) = (u - 1)^2 * r_m(u)`. -/
theorem bls6m_cofactor_order (m : ℕ) (u : ℤ) :
    bls_3p m u + 3 - 3 * bls_t u = (u - 1) ^ 2 * bls_r m u := by
  unfold bls_3p bls_t bls_r
  ring

/-- Unified BLS-`6m` `D = 3` (`j = 0`) CM discriminant identity for every `m : ℕ`:
    `4 * (3 * p_m(u)) - 3 * t(u)^2 = ((u - 1) * (2*u^m - 1))^2`. -/
theorem bls6m_cm_discriminant_D3 (m : ℕ) (u : ℤ) :
    4 * bls_3p m u - 3 * (bls_t u) ^ 2 = ((u - 1) * (2 * u ^ m - 1)) ^ 2 := by
  unfold bls_3p bls_t bls_r
  have hpow : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow]
  ring

/-- Unified cyclotomic final-exponentiation factorization for every `k = 6m` over any `CommRing R`:
    `(p^(3m) - 1) * (p^m + 1) * (p^(2m) - p^m + 1) = p^(6m) - 1`. -/
theorem final_exp_6m_factor {R : Type*} [CommRing R] (p : R) (m : ℕ) :
    (p ^ (3 * m) - 1) * (p ^ m + 1) * (p ^ (2 * m) - p ^ m + 1) = p ^ (6 * m) - 1 := by
  have h2 : p ^ (2 * m) = (p ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have h3 : p ^ (3 * m) = (p ^ m) ^ 3 := by rw [mul_comm, pow_mul]
  have h6 : p ^ (6 * m) = (p ^ m) ^ 6 := by rw [mul_comm, pow_mul]
  rw [h2, h3, h6]
  ring

end B04B_1
