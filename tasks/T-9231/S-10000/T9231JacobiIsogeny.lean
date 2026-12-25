import Mathlib.Tactic

/-!
# T-9231 (`ECDLP.R399.H3`): Jacobi intersection to Legendre and Jacobi quartic maps

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.

On `J_a : s^2 + c^2 = 1`, `a s^2 + d^2 = 1`, we verify:
1. the exact curve map identity
   `(a s c d)^2 = (a s^2)(a s^2 - 1)(a s^2 - a)`
   into the Legendre curve `E_a : y^2 = x(x-1)(x-a)`;
2. the exact cleared-denominator birational map identity
   `(2(1-c)d)^2 = (1-c)^4 + 2(1-2a)(1-c)^2 s^2 + s^4`
   into the Jacobi quartic `Y^2 = X^4 + 2(1-2a) X^2 + 1`.

We also give the field-level quartic substitution for `X = (1-c)/s`,
`Y = 2(1-c)d/s^2` under `s != 0`.
-/

namespace ECDLP.R399

/-- **`ECDLP.R399.H3`**: over any commutative ring:
1. Legendre curve map identity for `x = a s^2`, `y = a s c d`;
2. Jacobi quartic cleared-denominator birational identity. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ a s c d : R, s ^ 2 + c ^ 2 = 1 → a * s ^ 2 + d ^ 2 = 1 →
      (a * s * c * d) ^ 2 =
        (a * s ^ 2) * (a * s ^ 2 - 1) * (a * s ^ 2 - a)) ∧
    (∀ a s c d : R, s ^ 2 + c ^ 2 = 1 → a * s ^ 2 + d ^ 2 = 1 →
      (2 * (1 - c) * d) ^ 2 =
        (1 - c) ^ 4 + 2 * (1 - 2 * a) * (1 - c) ^ 2 * s ^ 2 + s ^ 4) := by
  constructor
  · intro a s c d h1 h2
    linear_combination
      (a ^ 2 * d ^ 2 * s ^ 2) * h1 +
      (-a ^ 2 * s ^ 2 * (s ^ 2 - 1)) * h2
  · intro a s c d h1 h2
    linear_combination
      (4 * a * s ^ 2 - c ^ 2 + 4 * c + 4 * d ^ 2 - s ^ 2 - 7) * h1 +
      (-4 * (2 * c + s ^ 2 - 2)) * h2

/-- Field-level quartic map: for `s != 0`, the coordinates
`X = (1-c)/s` and `Y = 2(1-c)d/s^2` satisfy the Jacobi quartic
`Y^2 = X^4 + 2(1-2a) X^2 + 1`. -/
theorem H3_quartic_map {K : Type*} [Field K] (a s c d : K)
    (hsc : s ^ 2 + c ^ 2 = 1) (hds : a * s ^ 2 + d ^ 2 = 1) (hs : s ≠ 0) :
    (2 * (1 - c) * d / s ^ 2) ^ 2 =
      ((1 - c) / s) ^ 4 + 2 * (1 - 2 * a) * ((1 - c) / s) ^ 2 + 1 := by
  have h := (H3 (R := K)).2 a s c d hsc hds
  field_simp [hs]
  linear_combination h

end ECDLP.R399
