import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R210_1

/-- RFC 9381 ECVRF basepoint DLEQ verification equation:
    Y = sk•G0, U = k•G0, s = k + c*sk -> s•G0 = U + c•Y. -/
theorem ecvrf_basepoint_verify {G : Type*} [AddCommGroup G] (G0 Y U : G) (sk k c s : ℤ)
    (hY : Y = sk • G0) (hU : U = k • G0) (hs : s = k + c * sk) :
    s • G0 = U + c • Y := by
  rw [hs, add_zsmul, mul_zsmul, ← hU, ← hY]

end R210_1
