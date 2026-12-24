import Mathlib.Tactic

/-!
# T-8443 companion: Montgomery discriminant identity and Elligator 2 fiber shift

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R372`
proving `ECDLP.R372.H3`: the short-Weierstrass discriminant identity
`4 (3(3-A^2))^3 + 27 (2A^3 - 9A)^2 = 729 (4 - A^2)` and the denominator-fiber
identity `(-A) D2 - (-A) D1 = A z (r1 - r2)(r1 + r2)` for
`D_i = 1 + z r_i^2`.
-/

namespace ECDLP.R372

/-- **T-8443 target theorem `ECDLP.R372.H3`**: Montgomery discriminant identity
and exact two-to-one Elligator 2 fiber difference identity. -/
theorem H3 (A z r1 r2 : ℤ) :
    let D1 : ℤ := 1 + z * r1 ^ 2
    let D2 : ℤ := 1 + z * r2 ^ 2
    4 * (3 * (3 - A ^ 2)) ^ 3 + 27 * (2 * A ^ 3 - 9 * A) ^ 2 =
      729 * (4 - A ^ 2) ∧
    (-A) * D2 - (-A) * D1 = A * z * (r1 - r2) * (r1 + r2) := by
  intro D1 D2
  constructor
  · ring
  · dsimp only [D1, D2]
    ring

end ECDLP.R372
