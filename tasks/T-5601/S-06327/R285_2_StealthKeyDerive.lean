import Mathlib.Tactic

namespace ECDLP.R285

/-- Stealth-address one-time public key derivation `P = B + c • G0 = (b + c) • G0`. -/
theorem stealth_key_derive {G : Type*} [AddCommGroup G]
    (G0 B P : G) (b c : ℤ)
    (hB : B = b • G0) (hP : P = B + c • G0) :
    P = (b + c) • G0 := by
  rw [hP, hB, ← add_zsmul]

end ECDLP.R285
