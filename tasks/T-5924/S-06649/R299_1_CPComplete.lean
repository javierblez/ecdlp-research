import Mathlib.Tactic

namespace ECDLP.R299

/-- Chaum-Pedersen DLEQ sigma-protocol completeness over any `AddCommGroup`. -/
theorem cp_dleq_complete {G : Type*} [AddCommGroup G]
    (G0 H0 Y Z A B : G) (x k c s : ℤ)
    (hY : Y = x • G0) (hZ : Z = x • H0)
    (hA : A = k • G0) (hB : B = k • H0) (hs : s = k + c * x) :
    s • G0 = A + c • Y ∧ s • H0 = B + c • Z := by
  subst hY hZ hA hB hs
  constructor <;> rw [add_zsmul, ← mul_zsmul]

end ECDLP.R299
