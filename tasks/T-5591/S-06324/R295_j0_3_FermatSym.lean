import Mathlib.Tactic

namespace ECDLP.R295J0

/-- Fermat cubic swap-negation and `mu_3` scaling symmetries corresponding to `j = 0` negation and CM endomorphism. -/
theorem j0_fermat_symmetries {R : Type*} [CommRing R]
    (X Y Z c w : R) (h : X ^ 3 + Y ^ 3 = c * Z ^ 3) (hw : w ^ 3 = 1) :
    (Y ^ 3 + X ^ 3 = c * Z ^ 3) ∧
    (36 * c * (Y - X) = -(36 * c * (X - Y))) ∧
    ((w * X) ^ 3 + (w * Y) ^ 3 = c * Z ^ 3) := by
  refine ⟨by linear_combination h, by ring, ?_⟩
  linear_combination (X ^ 3 + Y ^ 3) * hw + h

end ECDLP.R295J0
