import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R206_1

/-- BIP32 / Taproot additive key-tweak homomorphism over any AddCommGroup:
    (sk + tw) • G0 = sk • G0 + tw • G0. -/
theorem bip32_tweak_homomorphism {G : Type*} [AddCommGroup G] (G0 : G) (sk tw : ℤ) :
    (sk + tw) • G0 = sk • G0 + tw • G0 := by
  rw [add_zsmul]

end R206_1
