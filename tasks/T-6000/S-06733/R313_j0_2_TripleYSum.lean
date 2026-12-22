import Mathlib.Tactic

namespace ECDLP.R313J0

/-- Exact `j = 0` point-tripling `y`-sum identity `8 * y^3 * (y_{2P} + y) = 9 * x^3 * (x^3 + 4 * b)`. -/
theorem j0_triple_y_sum {R : Type*} [CommRing R]
    (x y b lam x2 y2 : R)
    (hcur : y ^ 2 = x ^ 3 + b)
    (hlam : 2 * y * lam = 3 * x ^ 2)
    (hx2 : x2 = lam ^ 2 - 2 * x)
    (hy2 : y2 = lam * (x - x2) - y) :
    8 * y ^ 3 * (y2 + y) = 9 * x ^ 3 * (x ^ 3 + 4 * b) := by
  have hd : 4 * y ^ 2 * (x - x2) = 3 * x * (x ^ 3 + 4 * b) := by
    linear_combination 12 * x * hcur - (2 * y * lam + 3 * x ^ 2) * hlam - 4 * y ^ 2 * hx2
  calc 8 * y ^ 3 * (y2 + y) = (2 * y * lam) * (4 * y ^ 2 * (x - x2)) := by
        rw [hy2]; ring
    _ = (3 * x ^ 2) * (3 * x * (x ^ 3 + 4 * b)) := by rw [hlam, hd]
    _ = 9 * x ^ 3 * (x ^ 3 + 4 * b) := by ring

end ECDLP.R313J0
