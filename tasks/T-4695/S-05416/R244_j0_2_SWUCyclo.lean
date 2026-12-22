import Mathlib.Tactic

namespace SWUCycloFactor

theorem swu_diff_cubes_sq {R : Type*} [CommRing R] (t : R) :
    1 - t ^ 3 = (1 - t) * (1 + t + t ^ 2) ∧ 1 - t ^ 2 = (1 - t) * (1 + t) := by
  constructor <;> ring

end SWUCycloFactor
