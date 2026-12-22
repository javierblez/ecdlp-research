import Mathlib.Tactic

namespace ECDLP.R267

/-- Chaum-Pedersen DLEQ honest-verifier zero-knowledge (HVZK) simulation:
    setting `R1 = s • G1 - c • Q1` and `R2 = s • G2 - c • Q2` satisfies both
    verification equations for arbitrary `(c, s)` without witness `d`. -/
theorem dleq_hvzk_sim {G : Type*} [AddCommGroup G]
    (G1 G2 Q1 Q2 : G) (c s : ℤ) :
    (s • G1 = (s • G1 - c • Q1) + c • Q1) ∧
    (s • G2 = (s • G2 - c • Q2) + c • Q2) := by
  exact ⟨by abel, by abel⟩

end ECDLP.R267
