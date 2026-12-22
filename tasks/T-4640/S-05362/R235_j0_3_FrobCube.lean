import Mathlib.Tactic

namespace J0FrobCayleyHamilton

theorem frob_cube_reduce {R : Type*} [CommRing R]
    (pi p t : R) (h : pi ^ 2 - t * pi + p = 0) :
    pi ^ 3 = (t ^ 2 - p) * pi - t * p := by
  linear_combination (pi + t) * h

end J0FrobCayleyHamilton
