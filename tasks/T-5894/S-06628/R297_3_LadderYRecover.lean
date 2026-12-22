import Mathlib.Tactic

namespace ECDLP.R297

/-- Okeya-Sakurai `y`-coordinate recovery identity for `x`-only Montgomery ladder on `y^2 = x^3 + b`. -/
theorem mont_ladder_okeya_sakurai {R : Type*} [CommRing R]
    (x0 y0 x1 y1 b lam : R)
    (h0 : y0 ^ 2 = x0 ^ 3 + b)
    (h1 : y1 ^ 2 = x1 ^ 3 + b)
    (hs : y1 - y0 = lam * (x1 - x0)) :
    2 * y0 * y1 = x0 * x1 * (x0 + x1) + 2 * b - (lam ^ 2 - x0 - x1) * (x1 - x0) ^ 2 := by
  linear_combination h0 + h1 - (y1 - y0 + lam * (x1 - x0)) * hs

end ECDLP.R297
