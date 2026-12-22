import Mathlib.Tactic

namespace ECDLP.R280

/-- Same-message BLS aggregate signature completeness:
    `Q1 + Q2 = (d1 + d2) • P` and `S1 + S2 = (d1 + d2) • H`. -/
theorem bls_same_msg_agg {G : Type*} [AddCommGroup G]
    (P H Q1 Q2 S1 S2 : G) (d1 d2 : ℤ)
    (hq1 : Q1 = d1 • P) (hq2 : Q2 = d2 • P)
    (hs1 : S1 = d1 • H) (hs2 : S2 = d2 • H) :
    (Q1 + Q2 = (d1 + d2) • P) ∧ (S1 + S2 = (d1 + d2) • H) := by
  refine ⟨?_, ?_⟩
  · rw [hq1, hq2, add_zsmul]
  · rw [hs1, hs2, add_zsmul]

end ECDLP.R280
