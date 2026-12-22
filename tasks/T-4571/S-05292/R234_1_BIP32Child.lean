import Mathlib.Tactic

namespace BIP32ChildPub

theorem bip32_child_pubkey {G : Type*} [AddCommGroup G]
    (k_par il : ℤ) (G0 : G) :
    (k_par + il) • G0 = k_par • G0 + il • G0 := by
  rw [add_zsmul]

end BIP32ChildPub
