import Mathlib.Tactic

namespace ECDLP.R267

/-- Chaum-Pedersen DLEQ special soundness:
    two accepting transcripts `(R1, R2, c1, s1)` and `(R1, R2, c2, s2)` satisfy
    `(s1 - s2) • G1 = (c1 - c2) • Q1` and `(s1 - s2) • G2 = (c1 - c2) • Q2`. -/
theorem dleq_special_soundness {G : Type*} [AddCommGroup G]
    (G1 G2 Q1 Q2 R1 R2 : G) (c1 c2 s1 s2 : ℤ)
    (h1a : s1 • G1 = R1 + c1 • Q1) (h2a : s2 • G1 = R1 + c2 • Q1)
    (h1b : s1 • G2 = R2 + c1 • Q2) (h2b : s2 • G2 = R2 + c2 • Q2) :
    ((s1 - s2) • G1 = (c1 - c2) • Q1) ∧ ((s1 - s2) • G2 = (c1 - c2) • Q2) := by
  refine ⟨?_, ?_⟩
  · rw [sub_zsmul, sub_zsmul, h1a, h2a]; abel
  · rw [sub_zsmul, sub_zsmul, h1b, h2b]; abel

end ECDLP.R267
