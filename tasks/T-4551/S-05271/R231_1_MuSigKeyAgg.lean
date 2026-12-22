import Mathlib.Tactic

namespace MuSigKeyAgg

theorem musig_key_agg {G : Type*} [AddCommGroup G]
    (a1 x1 a2 x2 : ℤ) (G0 : G) :
    a1 • (x1 • G0) + a2 • (x2 • G0) = (a1 * x1 + a2 * x2) • G0 := by
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul]

end MuSigKeyAgg
