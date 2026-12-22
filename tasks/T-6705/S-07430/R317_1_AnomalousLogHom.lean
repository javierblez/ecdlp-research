import Mathlib.Tactic

namespace ECDLP.R317

/-- Smart's anomalous ECDLP formal-group logarithm homomorphism `phi(k • P) = k * phi(P)`. -/
theorem anomalous_log_hom {G : Type*} [AddCommGroup G] (φ : G →+ ℤ) (P Q : G) (k : ℤ)
    (hQ : Q = k • P) : φ Q = k * φ P := by
  subst hQ
  simp [map_zsmul]

end ECDLP.R317
