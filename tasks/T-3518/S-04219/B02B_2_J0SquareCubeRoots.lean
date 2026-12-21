import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Defs

namespace B02B_2

/-- Explicit `p = 4m + 3` square-root decompression law (as used on secp256k1):
    if `y = z^2` and `z^(4m + 2) = 1`, then `(y^(m + 1))^2 = y`. -/
theorem mod4_eq3_sqrt_correct {M : Type*} [CommMonoid M] (y z : M) (m : ℕ)
    (hy : y = z ^ 2) (hflt : z ^ (4 * m + 2) = 1) :
    (y ^ (m + 1)) ^ 2 = y := by
  rw [hy, ← pow_mul, ← pow_mul]
  have hexp : 2 * ((m + 1) * 2) = (4 * m + 2) + 2 := by ring
  rw [hexp, pow_add, hflt, one_mul]

/-- Euler-criterion form: if `y^(2m + 1) = 1`, then `(y^(m + 1))^2 = y`. -/
theorem mod4_eq3_sqrt_from_euler {M : Type*} [CommMonoid M] (y : M) (m : ℕ)
    (heuler : y ^ (2 * m + 1) = 1) :
    (y ^ (m + 1)) ^ 2 = y := by
  rw [← pow_mul]
  have hexp : (m + 1) * 2 = (2 * m + 1) + 1 := by ring
  rw [hexp, pow_add, heuler, one_mul, pow_one]

/-- Construction of the `j = 0` CM cube root of unity for `p = 3k + 1`:
    if `g^(3k) = 1` and `w = g^k` satisfies `w ≠ 1` in an integral domain, then `w^2 + w + 1 = 0`. -/
theorem j0_cm_cube_root_minimal_poly {R : Type*} [CommRing R] [IsDomain R] (g : R) (k : ℕ)
    (hflt : g ^ (3 * k) = 1) (hne : g ^ k ≠ 1) :
    (g ^ k) ^ 2 + g ^ k + 1 = 0 := by
  have hcube : (g ^ k) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, hflt]
  have hfac : (g ^ k - 1) * ((g ^ k) ^ 2 + g ^ k + 1) = 0 := by
    calc
      (g ^ k - 1) * ((g ^ k) ^ 2 + g ^ k + 1) = (g ^ k) ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [hcube]
      _ = 0 := sub_self 1
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hne
  · exact h0

end B02B_2
