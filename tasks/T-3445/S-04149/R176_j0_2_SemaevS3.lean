import Mathlib.Tactic.Ring

namespace R176_j0_2

def f3_j0 (b x1 x2 x3 : ℤ) : ℤ :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

/-- Full S3 permutation symmetry of the j=0 Semaev 3rd summation polynomial f3_j0. -/
theorem semaev_f3_j0_s3_symmetry (b x1 x2 x3 : ℤ) :
    f3_j0 b x1 x2 x3 = f3_j0 b x2 x1 x3 ∧ f3_j0 b x1 x2 x3 = f3_j0 b x1 x3 x2 := by
  unfold f3_j0
  constructor <;> ring

end R176_j0_2
