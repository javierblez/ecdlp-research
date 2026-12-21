import Mathlib

namespace T0104_R111_2

/-- Blind Schnorr commitment blinding invertibility in any `AddCommGroup`:
every blinding shift `R ↦ R + a • P + b • Q` has exact inverse `(-a, -b)`,
ensuring uniform distribution of `R'` for statistical unlinkability. -/
theorem blind_schnorr_blinding_inv {G : Type*} [AddCommGroup G] (P Q R : G) (a b : ℤ) :
    (R + a • P + b • Q) + (-a) • P + (-b) • Q = R := by
  rw [neg_zsmul, neg_zsmul]
  abel

end T0104_R111_2
