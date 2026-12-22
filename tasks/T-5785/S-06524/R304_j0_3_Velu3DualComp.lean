import Mathlib.Tactic

namespace ECDLP.R304J0

/-- Dual Vélu 3-isogeny composition `E_b -> E_{-27b} -> E_{729b}` scales back to `E_b` via `(9*x, 27*y)` (`3^6 = 729`). -/
theorem j0_velu_3dual_comp {R : Type*} [CommRing R] (xd yd b : R) :
    ((27 * yd) ^ 2 = (9 * xd) ^ 3 + 729 * b ↔ 729 * yd ^ 2 = 729 * (xd ^ 3 + b)) ∧
    (-27 * (-27 * b) = 729 * b) := by
  refine ⟨?_, by ring⟩
  constructor <;> (intro h; linear_combination h)

end ECDLP.R304J0
