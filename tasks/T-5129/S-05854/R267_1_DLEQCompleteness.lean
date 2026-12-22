import Mathlib.Tactic

namespace ECDLP.R267

/-- Chaum-Pedersen DLEQ completeness:
    if `Q1 = d • G1`, `Q2 = d • G2`, `R1 = k • G1`, `R2 = k • G2`, and `s = k + c * d`,
    then `s • G1 = R1 + c • Q1` and `s • G2 = R2 + c • Q2`. -/
theorem dleq_completeness {G : Type*} [AddCommGroup G]
    (G1 G2 Q1 Q2 R1 R2 : G) (d k c s : ℤ)
    (hQ1 : Q1 = d • G1) (hQ2 : Q2 = d • G2)
    (hR1 : R1 = k • G1) (hR2 : R2 = k • G2)
    (hs : s = k + c * d) :
    (s • G1 = R1 + c • Q1) ∧ (s • G2 = R2 + c • Q2) := by
  refine ⟨?_, ?_⟩
  · rw [hs, hR1, hQ1, add_zsmul, mul_zsmul]
  · rw [hs, hR2, hQ2, add_zsmul, mul_zsmul]

end ECDLP.R267
