import Mathlib.Tactic

namespace J0G6CollExtract

theorem g6_orbit_collision_extract {R : Type*} [CommRing R]
    (a1 b1 a2 b2 lam x : R)
    (h : a1 + b1 * x = lam * (a2 + b2 * x)) :
    a1 - lam * a2 = (lam * b2 - b1) * x := by
  linear_combination h

end J0G6CollExtract
