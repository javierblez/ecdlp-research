import Mathlib.Tactic

namespace ECDLP.R261

/-- BSGS collision soundness:
    if `Q = k • P` and a giant-step/baby-step match `Q - i • (m • P) = j • P` occurs,
    then `(k - (i * m + j)) • P = 0`. -/
theorem bsgs_collision_soundness {G : Type*} [AddCommGroup G]
    (P Q : G) (k i j m : ℤ)
    (hQ : Q = k • P)
    (hmatch : Q - i • (m • P) = j • P) :
    (k - (i * m + j)) • P = 0 := by
  have h1 : k • P - (i * m) • P = j • P := by
    rw [← hQ, mul_zsmul]
    exact hmatch
  rw [sub_zsmul, add_zsmul, ← h1]
  abel

end ECDLP.R261
