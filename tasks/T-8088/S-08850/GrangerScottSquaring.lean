import Mathlib.Tactic

/-!
# T-8088 companion: Granger–Scott unitary cyclotomic squaring and norm preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the unitary
cyclotomic squaring identities.

For `a, b, v : ℤ` with unitary norm condition `a^2 - v * b^2 = 1`, viewing
`f = a + b*w` with `w^2 = v`, `f^2 = (a^2 + v b^2) + (2 a b) w`:

- `H2_norm_sum`: `a^2 + v*b^2 = 2*a^2 - 1`;
- `H2_norm_preserved`: `(2*a^2 - 1)^2 - v*(2*a*b)^2 = 1`;
- `H2_cross_identity`: `2*a*b = (a+b)^2 - a^2 - b^2`;
- `H2`: bundled conjunction of the required squaring/norm identities.
-/

namespace ECDLP.R382J0

/-- **Unitary squaring first coordinate identity**: under
`a^2 - v*b^2 = 1`, the squared real part `a^2 + v*b^2` equals
`2*a^2 - 1`. -/
theorem H2_norm_sum (a b v : ℤ) (h : a ^ 2 - v * b ^ 2 = 1) :
    a ^ 2 + v * b ^ 2 = 2 * a ^ 2 - 1 := by
  linear_combination -h

/-- **Unitary norm preservation**: under `a^2 - v*b^2 = 1`, the squared
element `f^2 = (2*a^2 - 1) + (2*a*b)*w` again has unitary norm `1`. -/
theorem H2_norm_preserved (a b v : ℤ) (h : a ^ 2 - v * b ^ 2 = 1) :
    (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2 = 1 := by
  linear_combination 4 * a ^ 2 * h

/-- **Cross-term identity**: `2*a*b = (a+b)^2 - a^2 - b^2`. -/
theorem H2_cross_identity (a b : ℤ) :
    2 * a * b = (a + b) ^ 2 - a ^ 2 - b ^ 2 := by
  ring

/-- **T-8088 target theorem `ECDLP.R382J0.H2`**: under the unitary norm
condition `a^2 - v*b^2 = 1`, squaring `f = a + b*w` (`w^2 = v`) satisfies
`a^2 + v*b^2 = 2*a^2 - 1`, preserves the unitary norm
`(2*a^2 - 1)^2 - v*(2*a*b)^2 = 1`, and satisfies
`2*a*b = (a+b)^2 - a^2 - b^2`. -/
theorem H2 (a b v : ℤ) (h : a ^ 2 - v * b ^ 2 = 1) :
    a ^ 2 + v * b ^ 2 = 2 * a ^ 2 - 1 ∧
    (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2 = 1 ∧
    2 * a * b = (a + b) ^ 2 - a ^ 2 - b ^ 2 :=
  ⟨H2_norm_sum a b v h, H2_norm_preserved a b v h, H2_cross_identity a b⟩

end ECDLP.R382J0
