import Mathlib.Tactic

/-!
# T-8341 companion: inverse birational map from Twisted Edwards to Montgomery

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R367`
proving `ECDLP.R367.H2`: on the twisted Edwards curve
`a*u^2 + v^2 = 1 + d*u^2*v^2`, the cleared-denominator inverse birational
identity
`4(1+v)^2(1-v) = u^2((a-d)(1+v)^3 + 2(a+d)(1+v)^2(1-v) + (a-d)(1+v)(1-v)^2)`
holds, certifying the inverse map onto `M_{2(a+d)/(a-d), 4/(a-d)}`.
-/

namespace ECDLP.R367

/-- **T-8341 target theorem `ECDLP.R367.H2`**: inverse twisted-Edwards to
Montgomery cleared-denominator birational identity. -/
theorem H2 {R : Type*} [CommRing R] (a d u v : R)
    (hE : a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2) :
    4 * (1 + v) ^ 2 * (1 - v) =
      u ^ 2 * ((a - d) * (1 + v) ^ 3 +
        2 * (a + d) * (1 + v) ^ 2 * (1 - v) +
        (a - d) * (1 + v) * (1 - v) ^ 2) := by
  linear_combination -4 * (v + 1) * hE

/-- Symmetric restatement of the inverse birational identity. -/
theorem H2_commuted {R : Type*} [CommRing R] (a d u v : R)
    (hE : a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2) :
    u ^ 2 * ((a - d) * (1 + v) ^ 3 +
        2 * (a + d) * (1 + v) ^ 2 * (1 - v) +
        (a - d) * (1 + v) * (1 - v) ^ 2) =
      4 * (1 + v) ^ 2 * (1 - v) :=
  (H2 a d u v hE).symm

end ECDLP.R367
