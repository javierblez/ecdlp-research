import Mathlib.Tactic

namespace ECDLP.R299J0

/-- Exact Miller secant-line divisor factorization on `j = 0`: `div(L_{P,Q}) = (P) + (Q) + (-(P+Q)) - 3(O)`. -/
theorem j0_miller_secant_factor {R : Type*} [CommRing R]
    (x x1 y1 x2 y2 b lam : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (hs : y2 - y1 = lam * (x2 - x1)) :
    (x2 - x1) * ((lam * (x - x1) + y1) ^ 2 - (x ^ 3 + b)) =
      -(x2 - x1) * (x - x1) * (x - x2) * (x - (lam ^ 2 - x1 - x2)) := by
  linear_combination (x2 - x) * h1 + (x - x1) * h2 - (x - x1) * (y2 + y1 + lam * (x2 - x1)) * hs

end ECDLP.R299J0
