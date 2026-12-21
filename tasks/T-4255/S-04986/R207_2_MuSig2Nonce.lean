import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R207_2

/-- MuSig2 two-nonce linear binding identity over any AddCommGroup:
    r1 • G0 + b • (r2 • G0) = (r1 + b * r2) • G0. -/
theorem musig2_nonce_binding {G : Type*} [AddCommGroup G] (G0 : G) (r1 r2 b : ℤ) :
    r1 • G0 + b • (r2 • G0) = (r1 + b * r2) • G0 := by
  rw [add_zsmul, mul_zsmul]

end R207_2
