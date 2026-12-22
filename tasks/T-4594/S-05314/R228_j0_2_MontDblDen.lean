import Mathlib.Tactic

namespace MontgomeryDblDen

theorem montgomery_dbl_z_den {R : Type*} [CommRing R] (A X Z : R) :
    (4 * X * Z) * (4 * (X - Z) ^ 2 + (A + 2) * (4 * X * Z)) =
    16 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) := by
  ring

end MontgomeryDblDen
