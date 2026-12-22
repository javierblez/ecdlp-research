import Mathlib.Tactic

namespace J0SemaevF3Equiv

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
  (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

theorem semaev_f3_cm_equivariant {R : Type*} [CommRing R]
    (b w x1 x2 x3 : R) (hw : w ^ 2 + w + 1 = 0) :
    f3 b (w * x1) (w * x2) (w * x3) = w * f3 b x1 x2 x3 := by
  unfold f3
  have hw4 : w ^ 4 - w = 0 := by linear_combination (w ^ 2 - w) * hw
  linear_combination ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * x1 * x2 * x3 + (x1 * x2) ^ 2) * hw4

end J0SemaevF3Equiv
