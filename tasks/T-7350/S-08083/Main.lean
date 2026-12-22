import Mathlib

namespace ECDLP.R351J0

/-- Cleared-denominator Vélu 3-isogeny curve identity for `E_b : y^2 = x^3 + b`
mapping to `E_{-27b}`. -/
theorem H1 {R : Type*} [CommRing R] (b x y : R) (h : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b)) ^ 2 * x ^ 3 =
      (x * (x ^ 3 + 4 * b)) ^ 3 - 27 * b * (x ^ 3) ^ 3 := by
  have hy : y ^ 2 = x ^ 3 + b := h
  calc
    (y * (x ^ 3 - 8 * b)) ^ 2 * x ^ 3
        = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 * x ^ 3 := by ring
    _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 * x ^ 3 := by rw [hy]
    _ = (x * (x ^ 3 + 4 * b)) ^ 3 - 27 * b * (x ^ 3) ^ 3 := by ring

end ECDLP.R351J0
