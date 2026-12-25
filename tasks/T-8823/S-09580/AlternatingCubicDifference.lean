import Mathlib.Tactic

/-!
# T-8823: Alternating cubic difference identity over commutative rings

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax).

Over any commutative ring `R`, proves:
`(x - y)^3 + (y - z)^3 + (z - x)^3 = 3 * (x - y) * (y - z) * (z - x)`
together with the general zero-sum cubic factorization, cyclic symmetry,
transposition antisymmetry, translation invariance, degree-3 homogeneity,
and coincidence vanishing corollaries.
-/

namespace ECDLP.T8823

/-- Alternating cubic difference sum `(x - y)^3 + (y - z)^3 + (z - x)^3`. -/
def altCubicSum {R : Type*} [CommRing R] (x y z : R) : R :=
  (x - y) ^ 3 + (y - z) ^ 3 + (z - x) ^ 3

/-- Factored alternating cubic product `3 * (x - y) * (y - z) * (z - x)`. -/
def altCubicProd {R : Type*} [CommRing R] (x y z : R) : R :=
  3 * (x - y) * (y - z) * (z - x)

/-- **Main theorem**: For all `x, y, z` in any commutative ring `R`,
`(x - y)^3 + (y - z)^3 + (z - x)^3 = 3 * (x - y) * (y - z) * (z - x)`. -/
theorem alternating_cubic_difference {R : Type*} [CommRing R] (x y z : R) :
    (x - y) ^ 3 + (y - z) ^ 3 + (z - x) ^ 3 =
      3 * (x - y) * (y - z) * (z - x) := by
  ring

/-- Named-definition wrapper for `alternating_cubic_difference`. -/
theorem altCubicSum_eq_altCubicProd {R : Type*} [CommRing R] (x y z : R) :
    altCubicSum x y z = altCubicProd x y z := by
  unfold altCubicSum altCubicProd
  ring

/-- General zero-sum cubic identity: if `a + b + c = 0` in `R`, then
`a^3 + b^3 + c^3 = 3 * a * b * c`. -/
theorem zero_sum_cubes {R : Type*} [CommRing R] (a b c : R)
    (h : a + b + c = 0) :
    a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by
  linear_combination (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) * h

/-- Cyclic permutation `(x, y, z) -> (y, z, x)` leaves `altCubicSum` invariant. -/
theorem altCubic_cyclic {R : Type*} [CommRing R] (x y z : R) :
    altCubicSum y z x = altCubicSum x y z := by
  unfold altCubicSum
  ring

/-- Swapping `x <-> y` negates `altCubicSum` (alternating property). -/
theorem altCubic_swap_xy {R : Type*} [CommRing R] (x y z : R) :
    altCubicSum y x z = -altCubicSum x y z := by
  unfold altCubicSum
  ring

/-- Translation invariance under `(x, y, z) -> (x + t, y + t, z + t)`. -/
theorem altCubic_translate {R : Type*} [CommRing R] (x y z t : R) :
    altCubicSum (x + t) (y + t) (z + t) = altCubicSum x y z := by
  unfold altCubicSum
  ring

/-- Degree-3 homogeneity under `(x, y, z) -> (c * x, c * y, c * z)`. -/
theorem altCubic_scale {R : Type*} [CommRing R] (c x y z : R) :
    altCubicSum (c * x) (c * y) (c * z) = c ^ 3 * altCubicSum x y z := by
  unfold altCubicSum
  ring

/-- Vanishing whenever any two arguments coincide. -/
theorem altCubic_coincidence {R : Type*} [CommRing R] (x y : R) :
    altCubicSum x x y = 0 ∧ altCubicSum x y y = 0 ∧ altCubicSum x y x = 0 := by
  unfold altCubicSum
  exact ⟨by ring, by ring, by ring⟩

end ECDLP.T8823
