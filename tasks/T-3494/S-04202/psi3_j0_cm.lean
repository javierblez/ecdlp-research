import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-- The j = 0 three-division polynomial psi_3(x) = 3 x^4 + 12 b x. -/
def psi3_j0 (b x : ℤ) : ℤ := 3 * x ^ 4 + 12 * b * x

/-- If w^3 = 1, then psi3_j0 is equivariant: psi3_j0 b (w * x) = w * psi3_j0 b x. -/
theorem psi3_j0_cm_equivariance (b w x : ℤ) (hw : w ^ 3 = 1) :
    psi3_j0 b (w * x) = w * psi3_j0 b x := by
  have h : psi3_j0 b (w * x) - w * psi3_j0 b x = 3 * (w ^ 3 - 1) * w * x ^ 4 := by
    unfold psi3_j0
    ring
  rw [hw] at h
  linarith [h]
