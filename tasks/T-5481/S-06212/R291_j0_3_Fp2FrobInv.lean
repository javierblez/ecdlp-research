import Mathlib.Tactic

namespace ECDLP.R291J0

/-- `F_{p^2}` Frobenius conjugation `(a, b) |-> (a, -b)` norm preservation and base-field descent. -/
theorem j0_fp2_frob_norm {R : Type*} [CommRing R]
    (a b u beta : R)
    (hu : u ^ 2 = beta) :
    ((a + b * u) * (a - b * u) = a ^ 2 - beta * b ^ 2) ∧
    (a ^ 2 - beta * (-b) ^ 2 = a ^ 2 - beta * b ^ 2) := by
  refine ⟨?_, by ring⟩
  linear_combination -b ^ 2 * hu

end ECDLP.R291J0
