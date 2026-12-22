import Mathlib.Tactic

namespace ECDLP.R284

/-- BIP-341 Taproot key tweaking: `P = d • G0` and `Q = P + t • G0` implies `Q = (d + t) • G0`. -/
theorem taproot_key_tweak {G : Type*} [AddCommGroup G]
    (P Q G0 : G) (d t : ℤ)
    (hP : P = d • G0) (hQ : Q = P + t • G0) :
    Q = (d + t) • G0 := by
  rw [hQ, hP, ← add_zsmul]

end ECDLP.R284
