import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B02D_2

/-- Final-exponentiation easy/hard cyclotomic factorization for `k = 12` (`BN`, `BLS12`). -/
theorem final_exp_k12_factor {R : Type*} [CommRing R] (p : R) :
    (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) = p ^ 12 - 1 := by
  ring

/-- Final-exponentiation easy/hard cyclotomic factorization for `k = 24` (`BLS24`). -/
theorem final_exp_k24_factor {R : Type*} [CommRing R] (p : R) :
    (p ^ 12 - 1) * (p ^ 4 + 1) * (p ^ 8 - p ^ 4 + 1) = p ^ 24 - 1 := by
  ring

def bls24_r (u : ℤ) : ℤ := u ^ 8 - u ^ 4 + 1
def bls24_t (u : ℤ) : ℤ := u + 1
def bls24_3p (u : ℤ) : ℤ := (u - 1) ^ 2 * bls24_r u + 3 * u

/-- Exact BLS24 group-order cofactor identity: `3 * (p(u) + 1 - t(u)) = (u - 1)^2 * r(u)`. -/
theorem bls24_cofactor_order (u : ℤ) :
    bls24_3p u + 3 - 3 * bls24_t u = (u - 1) ^ 2 * bls24_r u := by
  unfold bls24_3p bls24_t bls24_r
  ring

/-- Exact `D = 3` (`j = 0`) CM discriminant identity for BLS24:
    `4 * (3 * p(u)) - 3 * t(u)^2 = ((u - 1) * (2*u^4 - 1))^2`. -/
theorem bls24_cm_discriminant_D3 (u : ℤ) :
    4 * bls24_3p u - 3 * (bls24_t u) ^ 2 = ((u - 1) * (2 * u ^ 4 - 1)) ^ 2 := by
  unfold bls24_3p bls24_t bls24_r
  ring

/-- Embedding degree `k = 24` divisibility: `r(u) ∣ (3*p(u))^8 - 81*(3*p(u))^4 + 6561`. -/
theorem bls24_embedding_deg_24 (u : ℤ) :
    bls24_r u ∣ (bls24_3p u) ^ 8 - 81 * (bls24_3p u) ^ 4 + 6561 := by
  have h1 : bls24_r u ∣ bls24_3p u - 3 * u := ⟨(u - 1) ^ 2, by unfold bls24_3p; ring⟩
  have h2 : bls24_r u ∣ (bls24_3p u) ^ 8 - (3 * u) ^ 8 := by
    rcases h1 with ⟨k, hk⟩
    have hpow : (bls24_3p u) ^ 8 - (3 * u) ^ 8 =
        (bls24_3p u - 3 * u) *
        ((bls24_3p u) ^ 7 + (bls24_3p u) ^ 6 * (3 * u) + (bls24_3p u) ^ 5 * (3 * u) ^ 2 +
         (bls24_3p u) ^ 4 * (3 * u) ^ 3 + (bls24_3p u) ^ 3 * (3 * u) ^ 4 +
         (bls24_3p u) ^ 2 * (3 * u) ^ 5 + (bls24_3p u) * (3 * u) ^ 6 + (3 * u) ^ 7) := by ring
    rw [hpow, hk]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h3 : bls24_r u ∣ (bls24_3p u) ^ 4 - (3 * u) ^ 4 := by
    rcases h1 with ⟨k, hk⟩
    have hpow : (bls24_3p u) ^ 4 - (3 * u) ^ 4 =
        (bls24_3p u - 3 * u) *
        ((bls24_3p u) ^ 3 + (bls24_3p u) ^ 2 * (3 * u) +
         (bls24_3p u) * (3 * u) ^ 2 + (3 * u) ^ 3) := by ring
    rw [hpow, hk]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h4 : bls24_r u ∣ (3 * u) ^ 8 - 81 * (3 * u) ^ 4 + 6561 := by
    refine ⟨6561, ?_⟩
    unfold bls24_r
    ring
  rcases h2 with ⟨q2, hq2⟩
  rcases h3 with ⟨q3, hq3⟩
  rcases h4 with ⟨q4, hq4⟩
  refine ⟨q2 - 81 * q3 + q4, ?_⟩
  linarith

end B02D_2
