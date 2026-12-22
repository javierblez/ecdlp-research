import Mathlib.Tactic

namespace ECDLP.R246J0

/-- Quadratic non-residue negation theorem for primes `p = 4*k + 3`:
    if `a^(2*k + 1) = -1`, then `(-a)^(2*k + 1) = 1` and `((-a)^(k + 1))^2 = -a`. -/
theorem nonres_neg_sqrt_mod4 {R : Type*} [CommRing R]
    (a : R) (k : ℕ)
    (hnqr : a ^ (2 * k + 1) = -1) :
    ((-a) ^ (2 * k + 1) = 1) ∧ (((-a) ^ (k + 1)) ^ 2 = -a) := by
  have hneg : (-a) ^ (2 * k + 1) = 1 := by
    rw [neg_eq_neg_one_mul, mul_pow]
    have hodd : (-1 : R) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd, hnqr]
    ring
  refine ⟨hneg, ?_⟩
  have hexp : ((-a) ^ (k + 1)) ^ 2 = (-a) ^ (2 * k + 1) * (-a) := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  rw [hexp, hneg, one_mul]

end ECDLP.R246J0
