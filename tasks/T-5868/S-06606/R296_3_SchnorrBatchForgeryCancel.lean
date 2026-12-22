import Mathlib.Tactic

namespace ECDLP.R296

/-- Unrandomized Schnorr batch forgery cancellation: two invalid signatures with opposite defects `D, -D` pass naive sum batching. -/
theorem schnorr_batch_forgery_cancel {G : Type*} [AddCommGroup G]
    (G0 R1 R2 P1 P2 D : G) (s1 s2 e1 e2 : ℤ)
    (h1 : s1 • G0 - (R1 + e1 • P1) = D)
    (h2 : s2 • G0 - (R2 + e2 • P2) = -D) :
    (s1 + s2) • G0 = (R1 + R2) + (e1 • P1 + e2 • P2) := by
  rw [add_zsmul]
  apply sub_eq_zero.mp
  calc s1 • G0 + s2 • G0 - ((R1 + R2) + (e1 • P1 + e2 • P2))
      = (s1 • G0 - (R1 + e1 • P1)) + (s2 • G0 - (R2 + e2 • P2)) := by abel
    _ = D + -D := by rw [h1, h2]
    _ = 0 := add_neg_cancel D

end ECDLP.R296
