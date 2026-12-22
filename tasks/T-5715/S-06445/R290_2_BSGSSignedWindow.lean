import Mathlib.Tactic

namespace ECDLP.R290

/-- Signed-window / negation-map BSGS collision `Q - (i * m) • P = -(j • P)` recovers `(i * m - j) • P = Q`. -/
theorem bsgs_signed_window {G : Type*} [AddCommGroup G]
    (P Q : G) (i m j : ℤ)
    (h : Q - (i * m) • P = -(j • P)) :
    (i * m - j) • P = Q := by
  rw [sub_zsmul]
  apply sub_eq_zero.mp
  calc (i * m) • P + -(j • P) - Q = -(Q - (i * m) • P - -(j • P)) := by abel
    _ = -0 := by rw [sub_eq_zero.mpr h]
    _ = 0 := neg_zero

end ECDLP.R290
