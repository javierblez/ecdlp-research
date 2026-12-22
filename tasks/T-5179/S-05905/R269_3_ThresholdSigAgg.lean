import Mathlib.Tactic

namespace ECDLP.R269

/-- Threshold Schnorr/FROST partial-signature aggregation completeness:
    combining two valid partial signatures with `l1 • Q1 + l2 • Q2 = Q` yields `(s1 + s2) • P = (R1 + R2) + e • Q`. -/
theorem threshold_sig_agg {G : Type*} [AddCommGroup G]
    (P Q Q1 Q2 R1 R2 : G) (s1 s2 e l1 l2 : ℤ)
    (h1 : s1 • P = R1 + e • (l1 • Q1))
    (h2 : s2 • P = R2 + e • (l2 • Q2))
    (hlag : l1 • Q1 + l2 • Q2 = Q) :
    (s1 + s2) • P = (R1 + R2) + e • Q := by
  rw [add_zsmul, h1, h2, ← hlag, smul_add]
  abel

end ECDLP.R269
