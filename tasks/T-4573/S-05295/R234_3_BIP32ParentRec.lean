import Mathlib.Tactic

namespace BIP32ParentRecover

theorem bip32_parent_recover {G : Type*} [AddCommGroup G]
    (k_par k_child il : ℤ) (G0 : G) (h : k_child = k_par + il) :
    (k_child - il) • G0 = k_par • G0 := by
  congr 1
  linear_combination h

end BIP32ParentRecover
