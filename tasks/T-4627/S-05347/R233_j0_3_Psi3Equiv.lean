import Mathlib.Tactic

namespace J0Psi3Equiv

theorem j0_psi3_cm_equivariant {R : Type*} [CommRing R]
    (b w x : R) (hw : w ^ 2 + w + 1 = 0) :
    3 * (w * x) * ((w * x) ^ 3 + 4 * b) = w * (3 * x * (x ^ 3 + 4 * b)) := by
  have hw4 : w ^ 4 - w = 0 := by linear_combination (w ^ 2 - w) * hw
  linear_combination 3 * x ^ 4 * hw4

end J0Psi3Equiv
