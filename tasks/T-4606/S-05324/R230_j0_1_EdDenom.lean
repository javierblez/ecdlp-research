import Mathlib.Tactic

namespace EdwardsDenomProd

theorem edwards_denom_prod {R : Type*} [CommRing R] (d x1 x2 y1 y2 : R) :
    (1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2) =
    1 - d ^ 2 * x1 ^ 2 * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 := by
  ring

end EdwardsDenomProd
