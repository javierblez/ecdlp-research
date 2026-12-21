import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace R176_j0_1

def f3_j0 (b x1 x2 x3 : ℤ) : ℤ :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

/-- For any commutative ring element w with w^3 = 1 (here integers / quotients),
    f3_j0(w*x1, w*x2, w*x3) - w * f3_j0(x1, x2, x3) is divisible by (w^3 - 1). -/
theorem semaev_f3_j0_cm_equivariance_exact (b w x1 x2 x3 : ℤ) :
    f3_j0 b (w * x1) (w * x2) (w * x3) - w * f3_j0 b x1 x2 x3 =
      (w ^ 3 - 1) * w *
        ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * x1 * x2 * x3 + (x1 * x2) ^ 2) := by
  unfold f3_j0
  ring

theorem semaev_f3_j0_cm_equivariance (b w x1 x2 x3 : ℤ) (hw : w ^ 3 = 1) :
    f3_j0 b (w * x1) (w * x2) (w * x3) = w * f3_j0 b x1 x2 x3 := by
  have h := semaev_f3_j0_cm_equivariance_exact b w x1 x2 x3
  rw [hw] at h
  linarith [h]

end R176_j0_1
