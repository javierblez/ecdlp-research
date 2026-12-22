import Mathlib.Tactic

namespace ECDLP.R298J0

def f3 {R : Type*} [CommRing R] (x1 x2 x3 b : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

/-- Full `S_3` permutation symmetry of Semaev's 3rd summation polynomial `f_3` on `j = 0` curves `y^2 = x^3 + b`. -/
theorem j0_semaev3_sym {R : Type*} [CommRing R] (x1 x2 x3 b : R) :
    f3 x1 x2 x3 b = f3 x2 x1 x3 b ∧ f3 x1 x2 x3 b = f3 x1 x3 x2 b := by
  constructor <;> (unfold f3; ring)

end ECDLP.R298J0
