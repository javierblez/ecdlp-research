import Mathlib.Tactic

namespace ECDLP.R294J0

/-- Chord slope scaling `lam' = u * lam` and `x3`-coordinate equivariance under `(x, y) |-> (u^2*x, u^3*y)`. -/
theorem j0_iso_chord_preserve {R : Type*} [CommRing R]
    (x1 y1 x2 y2 lam u : R)
    (hslope : y2 - y1 = lam * (x2 - x1)) :
    (u ^ 3 * y2 - u ^ 3 * y1 = (u * lam) * (u ^ 2 * x2 - u ^ 2 * x1)) ∧
    (u ^ 2 * (lam ^ 2 - x1 - x2) = (u * lam) ^ 2 - u ^ 2 * x1 - u ^ 2 * x2) := by
  refine ⟨?_, by ring⟩
  linear_combination u ^ 3 * hslope

end ECDLP.R294J0
