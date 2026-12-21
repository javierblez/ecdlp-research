import Mathlib

namespace T0104_R113_1

/-- BIP-341 Taproot key-path tweaking consistency in any `AddCommGroup`:
committing a Merkle root `t = H_TapTweak(P || m)` into internal key `P = d • G` yields
tweaked public key `Q = P + t • G = (d + t) • G`. -/
theorem taproot_keypath_consistency {G : Type*} [AddCommGroup G] (G_base P Q : G) (d t : ℤ)
    (hP : P = d • G_base) (hQ : Q = P + t • G_base) :
    (d + t) • G_base = Q := by
  rw [hQ, hP, add_zsmul]

end T0104_R113_1
