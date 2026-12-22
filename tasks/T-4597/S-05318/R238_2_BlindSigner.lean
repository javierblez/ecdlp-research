import Mathlib.Tactic

namespace BlindSchnorrSigner

theorem blind_schnorr_signer_complete {G : Type*} [AddCommGroup G]
    (k c x : ℤ) (G0 : G) :
    (k + c * x) • G0 = k • G0 + c • (x • G0) := by
  rw [add_zsmul, mul_zsmul]

end BlindSchnorrSigner
