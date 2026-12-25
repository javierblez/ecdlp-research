import Mathlib.Tactic

/-!
# Sum of sixth powers factorization over commutative rings

Standalone Lean 4 + Mathlib formalization of the algebraic identity

  a^6 + b^6 = (a^2 + b^2) * (a^4 - a^2 * b^2 + b^4)

for all elements `a b : R` of an arbitrary commutative ring `R`.

This is the classic "difference of cubes" trick applied to the two squares
`a^2` and `b^2`: with `x = a^2` and `y = b^2` the identity reads
`x^3 + y^3 = (x + y) * (x^2 - x*y + y^2)`.

No `sorry`, no custom axioms, no `native_decide`, no `#` commands,
no attributes, no syntax extensions.
-/

/-- The sum of sixth powers factors over any commutative ring:
`a^6 + b^6 = (a^2 + b^2) * (a^4 - a^2 * b^2 + b^4)`. -/
theorem sum_sixth_pow_eq (R : Type*) [CommRing R] (a b : R) :
    a ^ 6 + b ^ 6 = (a ^ 2 + b ^ 2) * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) := by
  ring

/-- Restatement at the level of the squares `x = a^2`, `y = b^2`:
`x^3 + y^3 = (x + y) * (x^2 - x * y + y^2)`. -/
theorem sum_cubes_eq (R : Type*) [CommRing R] (x y : R) :
    x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by
  ring

/-- Divisibility corollary: in any commutative ring, `a^2 + b^2` divides
`a^6 + b^6`, with witness `a^4 - a^2 * b^2 + b^4`. -/
theorem sq_add_sq_dvd_sixth_pow (R : Type*) [CommRing R] (a b : R) :
    a ^ 2 + b ^ 2 ∣ a ^ 6 + b ^ 6 := by
  refine Dvd.intro (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) ?_
  rw [sum_sixth_pow_eq R a b]
