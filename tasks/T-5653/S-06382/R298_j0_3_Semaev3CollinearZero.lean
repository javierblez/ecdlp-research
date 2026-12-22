import Mathlib.Tactic

namespace ECDLP.R298J0

def f3 {R : Type*} [CommRing R] (x1 x2 x3 b : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

/-- Exact vanishing `(x2 - x1)^2 * f_3(x1, x2, lam^2 - x1 - x2, b) = 0` for any chord-sum triple on `y^2 = x^3 + b`. -/
theorem j0_semaev3_collinear_zero {R : Type*} [CommRing R]
    (x1 y1 x2 y2 b lam : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (hs : y2 - y1 = lam * (x2 - x1)) :
    (x2 - x1) ^ 2 * f3 x1 x2 (lam ^ 2 - x1 - x2) b = 0 := by
  unfold f3
  have hsq : (x2 - x1) ^ 2 * lam ^ 2 = (y2 - y1) ^ 2 := by
    linear_combination -(y2 - y1 + lam * (x2 - x1)) * hs
  have hsum : x1 ^ 3 + x2 ^ 3 + 2 * b = y1 ^ 2 + y2 ^ 2 := by
    linear_combination -h1 - h2
  have hdiff : x2 ^ 3 - x1 ^ 3 = y2 ^ 2 - y1 ^ 2 := by
    linear_combination h1 - h2
  calc (x2 - x1) ^ 2 *
       ((x1 - x2) ^ 2 * (lam ^ 2 - x1 - x2) ^ 2 -
        2 * ((x1 + x2) * x1 * x2 + 2 * b) * (lam ^ 2 - x1 - x2) +
        ((x1 * x2) ^ 2 - 4 * b * (x1 + x2)))
      = ((x2 - x1) ^ 2 * lam ^ 2) ^ 2
        - 2 * (x1 ^ 3 + x2 ^ 3 + 2 * b) * ((x2 - x1) ^ 2 * lam ^ 2)
        + (x2 ^ 3 - x1 ^ 3) ^ 2 := by ring
    _ = ((y2 - y1) ^ 2) ^ 2 - 2 * (y1 ^ 2 + y2 ^ 2) * (y2 - y1) ^ 2 + (y2 ^ 2 - y1 ^ 2) ^ 2 := by
        rw [hsq, hsum, hdiff]
    _ = 0 := by ring

end ECDLP.R298J0
