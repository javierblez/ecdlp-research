import Mathlib.Tactic.Ring

namespace R208_j0_2

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
  (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- Cyclic S3 symmetry f3(x1, x2, x3) = f3(x2, x3, x1) of the j=0 Semaev 3rd summation
    polynomial over any CommRing. -/
theorem semaev_f3_cyclic {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x2 x3 x1 := by
  unfold f3
  ring

end R208_j0_2
