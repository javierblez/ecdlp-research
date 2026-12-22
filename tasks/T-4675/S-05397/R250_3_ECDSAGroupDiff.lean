import Mathlib.Tactic

namespace ECDSAGroupDiff

theorem ecdsa_nonce_reuse_group {G : Type*} [AddCommGroup G]
    (s1 s2 z1 z2 r : ℤ) (G0 K P : G)
    (h1 : s1 • K = z1 • G0 + r • P)
    (h2 : s2 • K = z2 • G0 + r • P) :
    (s1 - s2) • K = (z1 - z2) • G0 := by
  rw [sub_zsmul, sub_zsmul, h1, h2]
  abel

end ECDSAGroupDiff
