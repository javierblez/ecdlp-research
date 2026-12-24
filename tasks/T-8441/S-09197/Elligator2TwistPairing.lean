import Mathlib.Tactic

/-!
# T-8441 companion: Elligator 2 twist-pairing identity and full-field coverage

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R372`
proving `ECDLP.R372.H1`: for any `A, z, r : ℤ`, with `D = 1 + z*r^2`,
`U1 = -A`, `U2 = -A*z*r^2`, and `F(U) = U^3 + A*U^2*D + U*D^2`, one has
`U1 + U2 = -A*D`, `U2 = z*r^2*U1`, and `F(U2) = z*r^2*F(U1)`.
-/

namespace ECDLP.R372

/-- **T-8441 target theorem `ECDLP.R372.H1`**: Elligator 2 cleared-denominator
twist-pairing identities. -/
theorem H1 (A z r : ℤ) :
    let D : ℤ := 1 + z * r ^ 2
    let U1 : ℤ := -A
    let U2 : ℤ := -A * z * r ^ 2
    let F : ℤ → ℤ := fun U => U ^ 3 + A * U ^ 2 * D + U * D ^ 2
    U1 + U2 = -A * D ∧
    U2 = z * r ^ 2 * U1 ∧
    F U2 = z * r ^ 2 * F U1 := by
  intro D U1 U2 F
  dsimp only [D, U1, U2, F]
  constructor
  · ring
  constructor
  · ring
  · ring

end ECDLP.R372
