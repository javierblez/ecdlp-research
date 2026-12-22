import Mathlib.Tactic

namespace ECDLP.R251J0

/-- Exact factorization of Semaev's 3rd summation polynomial `f_3(x1, x2, x3)` on j=0 curves `y^2 = x^3 + b`:
    `(x1 - x2)^2 * f_3(x1, x2, x3)` factors into the product of the `P1 + P2` and `P1 - P2` chord-sum terms. -/
theorem semaev_f3_j0_chord_factor {R : Type*} [CommRing R]
    (x1 y1 x2 y2 x3 b : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    (x1 - x2) ^ 2 *
      ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
        (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))) =
    ((x1 - x2) ^ 2 * (x1 + x2 + x3) - (y2 - y1) ^ 2) *
      ((x1 - x2) ^ 2 * (x1 + x2 + x3) - (y2 + y1) ^ 2) := by
  have hexp :
      ((x1 - x2) ^ 2 * (x1 + x2 + x3) - (y2 - y1) ^ 2) *
        ((x1 - x2) ^ 2 * (x1 + x2 + x3) - (y2 + y1) ^ 2) =
      ((x1 - x2) ^ 2 * (x1 + x2 + x3)) ^ 2 -
        2 * (y1 ^ 2 + y2 ^ 2) * ((x1 - x2) ^ 2 * (x1 + x2 + x3)) +
        (y2 ^ 2 - y1 ^ 2) ^ 2 := by ring
  rw [hexp, h1, h2]
  ring

end ECDLP.R251J0
