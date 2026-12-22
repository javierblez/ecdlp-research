import Mathlib.Tactic

namespace ECDLP.R245J0

/-- CM equivariance of the j=0 Velu 3-isogeny under `[omega] : (x, y) |-> (omega*x, y)`
    where `omega^3 = 1`: both cleared-denominator numerators are strictly invariant,
    while the `X`-denominator scales by `omega^2`, giving `X(omega*x) = omega * X(x)`. -/
theorem velu3_j0_cm_equivariance {R : Type*} [CommRing R]
    (x y b omega : R)
    (hw3 : omega ^ 3 = 1) :
    ((omega * x) ^ 3 + 4 * b = x ^ 3 + 4 * b) ∧
    (y * ((omega * x) ^ 3 - 8 * b) = y * (x ^ 3 - 8 * b)) ∧
    (omega * ((omega * x) ^ 2) = x ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x ^ 3 * hw3
  · linear_combination y * x ^ 3 * hw3
  · linear_combination x ^ 2 * hw3

end ECDLP.R245J0
