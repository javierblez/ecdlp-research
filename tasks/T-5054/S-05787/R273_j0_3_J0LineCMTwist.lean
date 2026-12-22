import Mathlib.Tactic

namespace ECDLP.R273J0

/-- Strict CM `[omega]` invariance of the j=0 Miller tangent line polynomial under `omega^3 = 1`:
    `L_{[omega]T,[omega]T}(omega*X, Y) = L_{T,T}(X, Y)`. -/
theorem j0_miller_tangent_cm_inv {R : Type*} [CommRing R]
    (x y X Y omega : R)
    (hw3 : omega ^ 3 = 1) :
    2 * y * (Y - y) - 3 * (omega * x) ^ 2 * (omega * X - omega * x) =
      2 * y * (Y - y) - 3 * x ^ 2 * (X - x) := by
  linear_combination -3 * x ^ 2 * (X - x) * hw3

end ECDLP.R273J0
