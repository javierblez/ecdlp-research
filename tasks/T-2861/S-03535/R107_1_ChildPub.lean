import Mathlib

namespace T0104_R107_1

/-- BIP-32 non-hardened child public-key derivation consistency in any `AddCommGroup`:
`Q_child = d_child • P = Q_par + tweak • P`, enabling watch-only xpub derivation. -/
theorem bip32_child_pubkey_consistency {G : Type*} [AddCommGroup G]
    (P Q_par : G) (d_par d_child tweak : ℤ)
    (hQ : Q_par = d_par • P) (hd : d_child = d_par + tweak) :
    d_child • P = Q_par + tweak • P := by
  rw [hd, hQ, add_zsmul]

/-- Multi-level BIP-32 path additivity (`m/i/j`):
two consecutive tweaks `t1, t2` yield `(d + t1 + t2) • P = Q_par + (t1 + t2) • P`. -/
theorem bip32_two_level_derivation {G : Type*} [AddCommGroup G]
    (P Q_par : G) (d t1 t2 : ℤ) (hQ : Q_par = d • P) :
    (d + t1 + t2) • P = Q_par + (t1 + t2) • P := by
  rw [hQ, ← add_zsmul]
  congr 1
  ring

end T0104_R107_1
