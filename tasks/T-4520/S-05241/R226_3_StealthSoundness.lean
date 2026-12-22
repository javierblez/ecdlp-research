import Mathlib.Tactic

namespace StealthSoundness

theorem stealth_dual_key_soundness {G : Type*} [AddCommGroup G] (r a b c : ℤ) (G0 : G) :
    r • (a • G0) = a • (r • G0) ∧ (c + b) • G0 = c • G0 + b • G0 := by
  constructor
  · rw [← mul_zsmul, ← mul_zsmul, mul_comm]
  · rw [add_zsmul]

end StealthSoundness
