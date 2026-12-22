import Mathlib.Tactic

namespace Montgomery4XZ

theorem montgomery_4xz_diff_sq {R : Type*} [CommRing R] (X Z : R) :
    (X + Z) ^ 2 - (X - Z) ^ 2 = 4 * X * Z := by
  ring

end Montgomery4XZ
