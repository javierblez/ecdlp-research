import Mathlib.Tactic

namespace ECDLP.R312J0

def res22 {R : Type*} [CommRing R] (a1 b1 c1 a2 b2 c2 : R) : R :=
  (a1 * c2 - a2 * c1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)

/-- Exact `mu_3` CM invariance of Semaev's 4th summation polynomial `f_4(w*x1, w*x2, w*x3, w*x4) = f_4(x1, x2, x3, x4)` on `j = 0`. -/
theorem j0_semaev_f4_cm_invariance {R : Type*} [CommRing R]
    (a1 b1 c1 a2 b2 c2 w : R) (hw : w ^ 3 = 1) :
    res22 (w ^ 2 * a1) b1 (w * c1) (w ^ 2 * a2) b2 (w * c2) = res22 a1 b1 c1 a2 b2 c2 := by
  unfold res22
  linear_combination
    ((a1 * c2 - a2 * c1) ^ 2 * (w ^ 3 + 1) - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)) * hw

end ECDLP.R312J0
