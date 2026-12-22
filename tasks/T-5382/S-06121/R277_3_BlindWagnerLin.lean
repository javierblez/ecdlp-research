import Mathlib.Tactic

namespace ECDLP.R277

/-- Additive linearity of Schnorr transcripts (underlying ROS/Wagner attack structure):
    summing two valid transcripts yields `(s1 + s2) • P = (R1 + R2) + (c1 + c2) • Q`. -/
theorem blind_schnorr_linear_comb {G : Type*} [AddCommGroup G]
    (P Q R1 R2 : G) (c1 c2 s1 s2 : ℤ)
    (h1 : s1 • P = R1 + c1 • Q)
    (h2 : s2 • P = R2 + c2 • Q) :
    (s1 + s2) • P = (R1 + R2) + (c1 + c2) • Q := by
  rw [add_zsmul, h1, h2, add_zsmul]
  abel

end ECDLP.R277
