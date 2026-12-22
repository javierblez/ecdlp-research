import Mathlib.Tactic

namespace ECDLP.R280

/-- BLS rogue-key cancellation attack algebra (demonstrating necessity of Proof-of-Possession):
    choosing `Q2 = d2 • P - Q1` forces `Q1 + Q2 = d2 • P` without knowing `dlog_P(Q1)`. -/
theorem bls_rogue_key_cancel {G : Type*} [AddCommGroup G]
    (P Q1 Q2 : G) (d2 : ℤ)
    (hrog : Q2 = d2 • P - Q1) :
    Q1 + Q2 = d2 • P := by
  rw [hrog]
  abel

end ECDLP.R280
