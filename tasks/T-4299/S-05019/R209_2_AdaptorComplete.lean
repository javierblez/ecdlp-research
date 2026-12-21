import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R209_2

/-- Schnorr adaptor signature adaptation theorem over any AddCommGroup:
    if s_hat•G0 = R + c•Y, T = t•G0, and s = s_hat + t, then s•G0 = (R + T) + c•Y. -/
theorem adaptor_sig_complete {G : Type*} [AddCommGroup G] (G0 Y R T : G) (t c s_hat s : ℤ)
    (hpre : s_hat • G0 = R + c • Y) (hT : T = t • G0) (hs : s = s_hat + t) :
    s • G0 = (R + T) + c • Y := by
  rw [hs, add_zsmul, hpre, ← hT]
  abel

end R209_2
