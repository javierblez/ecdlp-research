import Mathlib.Tactic

/-!
# T-8442 companion: Elligator 2 two-branch inversion identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R372`
proving `ECDLP.R372.H2`: whenever `w^2 = -z*u*(u + A)`, both branch 1
(`rD1 = z*u`) and branch 2 (`rD2 = z*(u + A)`) satisfy the cleared-denominator
inversion identities
`(-A) * rD1^2 = u * (rD1^2 + z*w^2)` and
`-A*z*w^2 = u * (rD2^2 + z*w^2)`.
-/

namespace ECDLP.R372

/-- **T-8442 target theorem `ECDLP.R372.H2`**: Elligator 2 two-branch
cleared-denominator inversion identities. -/
theorem H2 (A z u w : ℤ) (h : w ^ 2 = -z * u * (u + A)) :
    let rD1 : ℤ := z * u
    let rD2 : ℤ := z * (u + A)
    (-A) * rD1 ^ 2 = u * (rD1 ^ 2 + z * w ^ 2) ∧
    -A * z * w ^ 2 = u * (rD2 ^ 2 + z * w ^ 2) := by
  intro rD1 rD2
  constructor
  · dsimp only [rD1]
    linear_combination (-u * z) * h
  · dsimp only [rD2]
    linear_combination (-z * (u + A)) * h

end ECDLP.R372
