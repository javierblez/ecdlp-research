import Mathlib.Tactic

namespace BSGSGiantSub

theorem bsgs_giant_step_sub {G : Type*} [AddCommGroup G]
    (i m j : ℤ) (G0 : G) :
    (i * m + j) • G0 - i • (m • G0) = j • G0 := by
  rw [add_zsmul, mul_zsmul]
  abel

end BSGSGiantSub
