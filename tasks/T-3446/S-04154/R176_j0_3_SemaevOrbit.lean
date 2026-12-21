import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace R176_j0_3

def f3_j0 (b x1 x2 x3 : ℤ) : ℤ :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

private lemma f3_scale (b w x1 x2 x3 : ℤ) (hw : w ^ 3 = 1) :
    f3_j0 b (w * x1) (w * x2) (w * x3) = w * f3_j0 b x1 x2 x3 := by
  have h : f3_j0 b (w * x1) (w * x2) (w * x3) - w * f3_j0 b x1 x2 x3 =
      (w ^ 3 - 1) * w *
        ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * x1 * x2 * x3 + (x1 * x2) ^ 2) := by
    unfold f3_j0; ring
  rw [hw] at h
  linarith [h]

/-- Vanishing locus of Semaev f3_j0 is closed under scaling by w and w^2 when w^3 = 1. -/
theorem semaev_f3_j0_vanishing_orbit (b w x1 x2 x3 : ℤ) (hw : w ^ 3 = 1)
    (h0 : f3_j0 b x1 x2 x3 = 0) :
    f3_j0 b (w * x1) (w * x2) (w * x3) = 0 ∧
    f3_j0 b (w ^ 2 * x1) (w ^ 2 * x2) (w ^ 2 * x3) = 0 := by
  have h1 : f3_j0 b (w * x1) (w * x2) (w * x3) = 0 := by
    rw [f3_scale b w x1 x2 x3 hw, h0, mul_zero]
  have h2 : f3_j0 b (w ^ 2 * x1) (w ^ 2 * x2) (w ^ 2 * x3) = 0 := by
    have hrw : w ^ 2 * x1 = w * (w * x1) ∧ w ^ 2 * x2 = w * (w * x2) ∧ w ^ 2 * x3 = w * (w * x3) := by
      refine ⟨by ring, by ring, by ring⟩
    rcases hrw with ⟨e1, e2, e3⟩
    rw [e1, e2, e3, f3_scale b w (w * x1) (w * x2) (w * x3) hw, h1, mul_zero]
  exact ⟨h1, h2⟩

end R176_j0_3
