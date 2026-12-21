import Mathlib

namespace T0104_R107_3

/-- Hardened vs non-hardened BIP-32 tweak separation:
Two distinct tweaks `t_hard ≠ t_pub` applied to the same parent key `d` in any `AddCommGroup`
produce distinct child scalars `d + t_hard ≠ d + t_pub`. -/
theorem bip32_tweak_injective {G : Type*} [AddCommGroup G] (d t1 t2 : G)
    (h : d + t1 = d + t2) : t1 = t2 :=
  add_left_cancel h

end T0104_R107_3
