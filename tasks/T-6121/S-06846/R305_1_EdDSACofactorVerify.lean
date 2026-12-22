import Mathlib.Tactic

namespace ECDLP.R305

/-- Cofactor-cleared EdDSA verification completeness `(c * S) • B = c • R + (c * h) • A`. -/
theorem eddsa_cofactor_verify {G : Type*} [AddCommGroup G]
    (B A R : G) (a r h c S : ℤ)
    (hA : A = a • B) (hR : R = r • B) (hS : S = r + h * a) :
    (c * S) • B = c • R + (c * h) • A := by
  subst hA hR hS
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul]
  congr 1; ring

end ECDLP.R305
