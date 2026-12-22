import Mathlib.Tactic

namespace BIP32Grandchild

theorem bip32_grandchild_assoc {G : Type*} [AddCommGroup G]
    (k_par il1 il2 : ℤ) (G0 : G) :
    ((k_par + il1) + il2) • G0 = k_par • G0 + (il1 + il2) • G0 := by
  rw [← add_zsmul]
  congr 1
  ring

end BIP32Grandchild
