import Mathlib.Tactic

namespace TaprootTweakSign

theorem taproot_tweaked_schnorr {G : Type*} [AddCommGroup G]
    (k c x t : ℤ) (G0 : G) :
    (k + c * (x + t)) • G0 = k • G0 + c • (x • G0 + t • G0) := by
  rw [← add_zsmul, ← mul_zsmul, ← add_zsmul]

end TaprootTweakSign
