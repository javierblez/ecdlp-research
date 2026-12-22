import Mathlib.Tactic

namespace BLSWeightAgg

theorem bls_weighted_agg {G1 : Type*} [AddCommGroup G1]
    (a1 x1 a2 x2 : ℤ) (H0 : G1) :
    a1 • (x1 • H0) + a2 • (x2 • H0) = (a1 * x1 + a2 * x2) • H0 := by
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul]

end BLSWeightAgg
