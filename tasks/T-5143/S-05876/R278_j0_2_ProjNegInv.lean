import Mathlib.Tactic

namespace ECDLP.R278J0

/-- Projective negation `(X : -Y : Z)` and CM `[omega]` map `(omega*X : Y : Z)`
    both preserve `Y^2 * Z = X^3 + b * Z^3` when `omega^3 = 1`. -/
theorem j0_proj_neg_cm_inv {R : Type*} [CommRing R]
    (X Y Z b omega : R)
    (hp : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3)
    (hw3 : omega ^ 3 = 1) :
    ((-Y) ^ 2 * Z = X ^ 3 + b * Z ^ 3) ∧
    (Y ^ 2 * Z = (omega * X) ^ 3 + b * Z ^ 3) := by
  refine ⟨by linear_combination hp, ?_⟩
  linear_combination hp - X ^ 3 * hw3

end ECDLP.R278J0
