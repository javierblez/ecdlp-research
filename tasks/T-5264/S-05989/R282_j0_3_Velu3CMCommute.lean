import Mathlib.Tactic

namespace ECDLP.R282J0

/-- CM `[omega]` commutativity of the degree-3 Velu isogeny on j=0 curves (`omega^3 = 1`):
    `phi([omega]P) = [omega](phi(P))`. -/
theorem j0_velu_3isogeny_cm_comm {R : Type*} [CommRing R]
    (x y b omega : R)
    (hw3 : omega ^ 3 = 1) :
    ((omega * x) ^ 3 + 4 * b = x ^ 3 + 4 * b) ∧
    (omega * (omega * x) ^ 2 = x ^ 2) ∧
    (y * ((omega * x) ^ 3 - 8 * b) = y * (x ^ 3 - 8 * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x ^ 3 * hw3
  · linear_combination x ^ 2 * hw3
  · linear_combination y * x ^ 3 * hw3

end ECDLP.R282J0
