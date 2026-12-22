import Mathlib.Tactic

namespace J0G6Order6

theorem g6_cyclic_order6 {R : Type*} [CommRing R]
    (w : R) (hw : w ^ 2 + w + 1 = 0) :
    (-w) ^ 6 = 1 := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  calc
    (-w) ^ 6 = (w ^ 3) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hw3]
    _ = 1 := by ring

end J0G6Order6
