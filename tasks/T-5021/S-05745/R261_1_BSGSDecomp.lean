import Mathlib.Tactic

namespace ECDLP.R261

/-- BSGS quotient-remainder giant-step relation:
    if `Q = k • P` and `k = i * m + j`, then `Q - i • (m • P) = j • P`. -/
theorem bsgs_giant_baby_match {G : Type*} [AddCommGroup G]
    (P Q : G) (k i j m : ℤ)
    (hQ : Q = k • P)
    (hk : k = i * m + j) :
    Q - i • (m • P) = j • P := by
  rw [hQ, hk, add_zsmul, mul_zsmul, add_sub_cancel_left]

end ECDLP.R261
