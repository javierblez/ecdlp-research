import Mathlib.Tactic

/-!
# T-8340 companion: forward birational map from Montgomery to Twisted Edwards

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R367`
proving `ECDLP.R367.H1`: on the Montgomery curve `B*y^2 = x^3 + A*x^2 + x`,
the cleared-denominator twisted Edwards equation holds for the map
`(x,y) |-> (x/y, (x-1)/(x+1))` onto `E_{(A+2)/B, (A-2)/B}`.
-/

namespace ECDLP.R367

/-- **T-8340 target theorem `ECDLP.R367.H1`**: forward Montgomery-to-twisted-
Edwards birational identity. -/
theorem H1 {R : Type*} [CommRing R] (A B x y : R)
    (hM : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    (A + 2) * x ^ 2 * (x + 1) ^ 2 + B * y ^ 2 * (x - 1) ^ 2 =
      B * y ^ 2 * (x + 1) ^ 2 + (A - 2) * x ^ 2 * (x - 1) ^ 2 := by
  linear_combination -4 * x * hM

/-- Commutative-ring symmetry form of the forward birational identity
(lower-degree expansion of the two denominators). -/
theorem H1_commuted {R : Type*} [CommRing R] (A B x y : R)
    (hM : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    B * y ^ 2 * (x + 1) ^ 2 + (A - 2) * x ^ 2 * (x - 1) ^ 2 =
      (A + 2) * x ^ 2 * (x + 1) ^ 2 + B * y ^ 2 * (x - 1) ^ 2 :=
  (H1 A B x y hM).symm

end ECDLP.R367
