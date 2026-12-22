import Mathlib.Tactic

namespace ECDLP.R338J0

/-- Exact RFC 9380 Simplified SWU homogeneous ratio identity `g(x2) = t^3 * g(x1)` for `x1 = N/D, x2 = t*N/D`. -/
theorem j0_swu_ratio_identity {R : Type*} [CommRing R] (A B t : R) :
    let D := A * (t ^ 2 + t)
    let N := -B * (t ^ 2 + t + 1)
    (t * N) ^ 3 + A * (t * N) * D ^ 2 + B * D ^ 3 =
      t ^ 3 * (N ^ 3 + A * N * D ^ 2 + B * D ^ 3) := by
  dsimp only
  ring

end ECDLP.R338J0
