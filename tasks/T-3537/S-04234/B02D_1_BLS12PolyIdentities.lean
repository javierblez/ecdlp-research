import Mathlib.Tactic.Ring

namespace B02D_1

def bls12_r (u : ℤ) : ℤ := u ^ 4 - u ^ 2 + 1
def bls12_t (u : ℤ) : ℤ := u + 1
def bls12_3p (u : ℤ) : ℤ := (u - 1) ^ 2 * bls12_r u + 3 * u

/-- Exact BLS12 group-order cofactor identity: `3 * (p(u) + 1 - t(u)) = (u - 1)^2 * r(u)`. -/
theorem bls12_cofactor_order (u : ℤ) :
    bls12_3p u + 3 - 3 * bls12_t u = (u - 1) ^ 2 * bls12_r u := by
  unfold bls12_3p bls12_t bls12_r
  ring

/-- Exact `D = 3` (`j = 0`) CM discriminant identity for BLS12:
    `4 * (3 * p(u)) - 3 * t(u)^2 = ((u - 1) * (2*u^2 - 1))^2`, i.e., `4*p - t^2 = 3*y^2`. -/
theorem bls12_cm_discriminant_D3 (u : ℤ) :
    4 * bls12_3p u - 3 * (bls12_t u) ^ 2 = ((u - 1) * (2 * u ^ 2 - 1)) ^ 2 := by
  unfold bls12_3p bls12_t bls12_r
  ring

/-- Embedding degree `k = 12` divisibility: `r(u) ∣ (3*p(u))^4 - 9*(3*p(u))^2 + 81`,
    corresponding to `r(u) ∣ Φ_12(p(u)) = p(u)^4 - p(u)^2 + 1`. -/
theorem bls12_embedding_deg_12 (u : ℤ) :
    bls12_r u ∣ (bls12_3p u) ^ 4 - 9 * (bls12_3p u) ^ 2 + 81 := by
  have hcong : bls12_3p u = (u - 1) ^ 2 * bls12_r u + 3 * u := rfl
  set q := (u - 1) ^ 2
  set r := bls12_r u
  refine ⟨q ^ 4 * r ^ 3 + 12 * q ^ 3 * u * r ^ 2 + 54 * q ^ 2 * u ^ 2 * r +
          108 * q * u ^ 3 - 9 * q ^ 2 * r - 54 * q * u + 81, ?_⟩
  rw [hcong]
  have hr : r = u ^ 4 - u ^ 2 + 1 := rfl
  calc
    (q * r + 3 * u) ^ 4 - 9 * (q * r + 3 * u) ^ 2 + 81
        = r * (q ^ 4 * r ^ 3 + 12 * q ^ 3 * u * r ^ 2 + 54 * q ^ 2 * u ^ 2 * r +
            108 * q * u ^ 3 - 9 * q ^ 2 * r - 54 * q * u) + 81 * (u ^ 4 - u ^ 2 + 1) := by ring
    _ = r * (q ^ 4 * r ^ 3 + 12 * q ^ 3 * u * r ^ 2 + 54 * q ^ 2 * u ^ 2 * r +
            108 * q * u ^ 3 - 9 * q ^ 2 * r - 54 * q * u + 81) := by rw [← hr]; ring

end B02D_1
