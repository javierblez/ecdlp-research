import Mathlib.Tactic

/-!
# T-8814 (`ECDLP.R383.H2`): Montgomery-to-Weierstrass reduction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R383`.

Over any commutative ring `R`, for a Montgomery curve
`B * y^2 = x^3 + A * x^2 + x`, the map

  `X_s = 9 * B * x + 3 * A * B`,
  `Y_s = 27 * B^2 * y`

produces the short Weierstrass equation
`Y_s^2 = X_s^3 + a4 * X_s + a6` with
`a4 = 27 * B^2 * (3 - A^2)` and `a6 = 27 * B^3 * A * (2 * A^2 - 9)`,
with discriminant relation
`4 * a4^3 + 27 * a6^2 = 531441 * B^6 * (4 - A^2)`
and j-invariant relation
`1728 * (4 * a4^3) * (A^2 - 4) = 256 * (A^2 - 3)^3 * (4 * a4^3 + 27 * a6^2)`.
-/

namespace ECDLP.R383

/-- Short-Weierstrass X-coordinate `X_s = 9 B x + 3 A B`. -/
def wsX {R : Type*} [CommRing R] (A B x : R) : R :=
  9 * B * x + 3 * A * B

/-- Short-Weierstrass Y-coordinate `Y_s = 27 B^2 y`. -/
def wsY {R : Type*} [CommRing R] (B y : R) : R :=
  27 * B ^ 2 * y

/-- Short-Weierstrass coefficient `a4 = 27 B^2 (3 - A^2)`. -/
def wsA4 {R : Type*} [CommRing R] (A B : R) : R :=
  27 * B ^ 2 * (3 - A ^ 2)

/-- Short-Weierstrass coefficient `a6 = 27 B^3 A (2 A^2 - 9)`. -/
def wsA6 {R : Type*} [CommRing R] (A B : R) : R :=
  27 * B ^ 3 * A * (2 * A ^ 2 - 9)

/-- The map sends any affine point of `B y^2 = x^3 + A x^2 + x` to
`Y_s^2 = X_s^3 + a4 X_s + a6`. -/
theorem mont_to_weierstrass_map {R : Type*} [CommRing R]
    (A B x y : R) (h : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    (wsY B y) ^ 2 =
      (wsX A B x) ^ 3 + wsA4 A B * wsX A B x + wsA6 A B := by
  unfold wsX wsY wsA4 wsA6
  linear_combination (729 * B ^ 3) * h

/-- Exact discriminant identity for the transformed short Weierstrass
curve. -/
theorem discriminant_eq {R : Type*} [CommRing R] (A B : R) :
    4 * (wsA4 A B) ^ 3 + 27 * (wsA6 A B) ^ 2 =
      531441 * B ^ 6 * (4 - A ^ 2) := by
  unfold wsA4 wsA6
  ring

/-- Exact j-invariant identity relating the Montgomery and short
Weierstrass models. -/
theorem j_invariant_relation {R : Type*} [CommRing R] (A B : R) :
    1728 * (4 * (wsA4 A B) ^ 3) * (A ^ 2 - 4) =
      256 * (A ^ 2 - 3) ^ 3 *
        (4 * (wsA4 A B) ^ 3 + 27 * (wsA6 A B) ^ 2) := by
  unfold wsA4 wsA6
  ring

/-- **T-8814 target theorem `ECDLP.R383.H2`**: packaged short-Weierstrass
map, discriminant identity, and j-invariant relation over any
commutative ring. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ A B x y : R, B * y ^ 2 = x ^ 3 + A * x ^ 2 + x →
      (wsY B y) ^ 2 =
        (wsX A B x) ^ 3 + wsA4 A B * wsX A B x + wsA6 A B) ∧
      (∀ A B : R, 4 * (wsA4 A B) ^ 3 + 27 * (wsA6 A B) ^ 2 =
        531441 * B ^ 6 * (4 - A ^ 2)) ∧
      (∀ A B : R, 1728 * (4 * (wsA4 A B) ^ 3) * (A ^ 2 - 4) =
        256 * (A ^ 2 - 3) ^ 3 *
          (4 * (wsA4 A B) ^ 3 + 27 * (wsA6 A B) ^ 2)) :=
  ⟨mont_to_weierstrass_map, discriminant_eq, j_invariant_relation⟩

end ECDLP.R383
