import Mathlib.Tactic

namespace ECDLP.R299

/-- Chaum-Pedersen 2-transcript special soundness extraction `(s1 - s2) • G0 = (c1 - c2) • Y`. -/
theorem cp_dleq_extract {G : Type*} [AddCommGroup G]
    (G0 H0 Y Z A B : G) (s1 s2 c1 c2 : ℤ)
    (h1 : s1 • G0 = A + c1 • Y) (h2 : s2 • G0 = A + c2 • Y)
    (h3 : s1 • H0 = B + c1 • Z) (h4 : s2 • H0 = B + c2 • Z) :
    (s1 - s2) • G0 = (c1 - c2) • Y ∧ (s1 - s2) • H0 = (c1 - c2) • Z := by
  constructor
  · rw [sub_zsmul, sub_zsmul, h1, h2]; abel
  · rw [sub_zsmul, sub_zsmul, h3, h4]; abel

end ECDLP.R299
