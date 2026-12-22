import Mathlib.Tactic

namespace ECDLP.R257J0

/-- Cube-root `[omega]` automorphism invariance on the twisted Fermat-Hessian cubic:
    when `omega^3 = 1`, scaling `X` or `Z` by `omega` preserves `X^3 + Y^3 + d * Z^3`. -/
theorem hessian_cm_omega_invariance {R : Type*} [CommRing R]
    (X Y Z d omega : R)
    (hw3 : omega ^ 3 = 1) :
    ((omega * X) ^ 3 + Y ^ 3 + d * Z ^ 3 = X ^ 3 + Y ^ 3 + d * Z ^ 3) ∧
    (X ^ 3 + Y ^ 3 + d * (omega * Z) ^ 3 = X ^ 3 + Y ^ 3 + d * Z ^ 3) := by
  refine ⟨?_, ?_⟩
  · linear_combination X ^ 3 * hw3
  · linear_combination d * Z ^ 3 * hw3

end ECDLP.R257J0
