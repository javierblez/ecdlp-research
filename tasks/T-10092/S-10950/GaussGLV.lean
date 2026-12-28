import Mathlib

namespace ECDLP.GLV

/-- Four times the Eisenstein norm is a sum of two squares. -/
theorem eis_norm_identity (u v : ℤ) :
    4 * (u ^ 2 - u * v + v ^ 2) = (2 * u - v) ^ 2 + 3 * v ^ 2 := by
  ring

/-- The Eisenstein norm is nonnegative on integer pairs. -/
theorem eis_norm_nonneg (u v : ℤ) : 0 <= u ^ 2 - u * v + v ^ 2 := by
  have h := eis_norm_identity u v
  nlinarith [sq_nonneg (2 * u - v), sq_nonneg v]

/-- A vector of Eisenstein norm `r` satisfies the Euclidean lower bound. -/
theorem euclid_sq_lower (u v r : ℤ) (h : u ^ 2 - u * v + v ^ 2 = r) :
    2 * r <= 3 * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (u + v), h]

/-- A vector of Eisenstein norm `r` satisfies the Euclidean upper bound. -/
theorem euclid_sq_upper (u v r : ℤ) (h : u ^ 2 - u * v + v ^ 2 = r) :
    u ^ 2 + v ^ 2 <= 2 * r := by
  nlinarith [sq_nonneg (u - v), h]

/-- The two-by-two Gram/determinant entry for the GLV basis is `r`. -/
theorem glv_det (r lam : ℤ) :
    r * 1 - 0 * (-lam) = r := by
  ring

/-- Every lattice vector of `L = {(u,v): u + v*lam == 0 mod r}` has Eisenstein
norm divisible by `r` when `lam^2 + lam + 1 == 0 mod r`. -/
theorem eis_norm_dvd_of_lattice (r u v lam : ℤ)
    (hlam : r ∣ lam ^ 2 + lam + 1) (hu : r ∣ u + v * lam) :
    r ∣ u ^ 2 - u * v + v ^ 2 := by
  rcases hlam with ⟨k, hk⟩
  rcases hu with ⟨m, hm⟩
  refine ⟨m * (u - v - v * lam) + v ^ 2 * k, ?_⟩
  calc
    u ^ 2 - u * v + v ^ 2
        = (u + v * lam) * (u - v - v * lam)
            + v ^ 2 * (lam ^ 2 + lam + 1) := by ring
    _ = (r * m) * (u - v - v * lam) + v ^ 2 * (r * k) := by rw [hm, hk]
    _ = r * (m * (u - v - v * lam) + v ^ 2 * k) := by ring

end ECDLP.GLV
