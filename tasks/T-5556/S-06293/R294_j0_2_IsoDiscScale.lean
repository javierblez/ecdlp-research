import Mathlib.Tactic

namespace ECDLP.R294J0

/-- Discriminant scaling `Delta(u^6 * b) = u^12 * Delta(b)` and `mu_6` automorphism invariance for `j = 0`. -/
theorem j0_iso_disc_scale {R : Type*} [CommRing R]
    (b u : R) :
    (-432 * (u ^ 6 * b) ^ 2 = u ^ 12 * (-432 * b ^ 2)) ∧
    (u ^ 6 = 1 → u ^ 6 * b = b) := by
  refine ⟨by ring, ?_⟩
  intro hu
  rw [hu, one_mul]

end ECDLP.R294J0
