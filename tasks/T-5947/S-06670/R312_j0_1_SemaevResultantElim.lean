import Mathlib.Tactic

namespace ECDLP.R312J0

def res22 {R : Type*} [CommRing R] (a1 b1 c1 a2 b2 c2 : R) : R :=
  (a1 * c2 - a2 * c1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)

/-- Exact Sylvester resultant vanishing for two quadratics (`f_3(x1,x2,X)=0, f_3(x3,x4,X)=0 => f_4(x1,x2,x3,x4)=0`). -/
theorem j0_semaev_f4_resultant {R : Type*} [CommRing R]
    (a1 b1 c1 a2 b2 c2 X : R)
    (h1 : a1 * X ^ 2 + b1 * X + c1 = 0)
    (h2 : a2 * X ^ 2 + b2 * X + c2 = 0) :
    res22 a1 b1 c1 a2 b2 c2 = 0 := by
  unfold res22
  linear_combination
    ((a1 * b2 - a2 * b1) * (a2 * X + b2) - (a1 * c2 - a2 * c1) * a2) * h1 +
    ((a1 * c2 - a2 * c1) * a1 - (a1 * b2 - a2 * b1) * (a1 * X + b1)) * h2

end ECDLP.R312J0
