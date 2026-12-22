import Mathlib.Tactic

namespace FROSTAggSig

theorem frost_2of3_agg_sig {G : Type*} [AddCommGroup G]
    (k1 k2 c s a : ℤ) (G0 : G) :
    (k1 + c * (2 * (s + a))) • G0 + (k2 + c * (-(s + 2 * a))) • G0 =
    (k1 + k2) • G0 + c • (s • G0) := by
  rw [← mul_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring

end FROSTAggSig
