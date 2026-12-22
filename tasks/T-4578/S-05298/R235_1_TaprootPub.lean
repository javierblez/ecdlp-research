import Mathlib.Tactic

namespace TaprootTweakPub

theorem taproot_tweak_pubkey {G : Type*} [AddCommGroup G] (x t : ℤ) (G0 : G) :
    x • G0 + t • G0 = (x + t) • G0 := by
  rw [add_zsmul]

end TaprootTweakPub
