import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R207_1

/-- MuSig2 two-signer public-key aggregation linearity over any AddCommGroup:
    a1 • (x1 • G0) + a2 • (x2 • G0) = (a1 * x1 + a2 * x2) • G0. -/
theorem musig2_key_agg {G : Type*} [AddCommGroup G] (G0 : G) (x1 x2 a1 a2 : ℤ) :
    a1 • (x1 • G0) + a2 • (x2 • G0) = (a1 * x1 + a2 * x2) • G0 := by
  rw [add_zsmul, mul_zsmul, mul_zsmul]

end R207_1
