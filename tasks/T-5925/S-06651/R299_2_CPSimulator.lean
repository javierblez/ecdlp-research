import Mathlib.Tactic

namespace ECDLP.R299

/-- Chaum-Pedersen HVZK simulator transcript validity without witness knowledge. -/
theorem cp_dleq_simulator {G : Type*} [AddCommGroup G]
    (G0 H0 Y Z A B : G) (c s : ℤ)
    (hA : A = s • G0 - c • Y) (hB : B = s • H0 - c • Z) :
    s • G0 = A + c • Y ∧ s • H0 = B + c • Z := by
  subst hA hB
  constructor <;> abel

end ECDLP.R299
