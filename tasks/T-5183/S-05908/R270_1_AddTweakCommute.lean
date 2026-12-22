import Mathlib.Tactic

namespace ECDLP.R270

/-- Chained BIP32/Taproot additive key-tweak homomorphism:
    `((d + t1) + t2) • P = d • P + (t1 + t2) • P`. -/
theorem bip32_chained_tweak {G : Type*} [AddCommGroup G]
    (P : G) (d t1 t2 : ℤ) :
    ((d + t1) + t2) • P = d • P + (t1 + t2) • P := by
  rw [add_assoc, add_zsmul]

end ECDLP.R270
