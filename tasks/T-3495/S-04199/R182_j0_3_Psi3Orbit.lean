import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace R182_j0_3

def psi3_j0 (b x : ℤ) : ℤ := 3 * x ^ 4 + 12 * b * x

/-- CM-orbit closure of 3-torsion x-coordinates on j=0 curves:
    w^3 = 1 and psi3_j0 b x = 0 imply psi3_j0 b (w * x) = 0. -/
theorem psi3_j0_root_orbit (b w x : ℤ) (hw : w ^ 3 = 1) (h0 : psi3_j0 b x = 0) :
    psi3_j0 b (w * x) = 0 := by
  have h : psi3_j0 b (w * x) - w * psi3_j0 b x = 3 * (w ^ 3 - 1) * w * x ^ 4 := by
    unfold psi3_j0; ring
  rw [hw, h0] at h
  linarith [h]

end R182_j0_3
