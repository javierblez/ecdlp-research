import Mathlib.Tactic

namespace ECDLP.R274J0

/-- CM `[omega]` order-3 invariance of the Fermat cubic `u^3 + v^3 = c` under `omega^3 = 1`:
    `(omega * u)^3 + (omega * v)^3 = c` and `omega^2 * (omega * (u + v)) = u + v`. -/
theorem j0_fermat_cm_order3 {R : Type*} [CommRing R]
    (u v c omega : R)
    (hf : u ^ 3 + v ^ 3 = c)
    (hw3 : omega ^ 3 = 1) :
    ((omega * u) ^ 3 + (omega * v) ^ 3 = c) ∧
    (omega ^ 2 * (omega * (u + v)) = u + v) := by
  refine ⟨?_, ?_⟩
  · linear_combination (u ^ 3 + v ^ 3) * hw3 + hf
  · linear_combination (u + v) * hw3

end ECDLP.R274J0
