import Mathlib.Tactic

/-!
# Cubic sum factorization: `a^3 + b^3 + c^3 - 3abc`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace
`ECDLP.CubicSumFactor`.  Over any commutative ring proves
- `a^3 + b^3 = (a+b)(a^2 - ab + b^2)`;
- `a^3 - b^3 = (a-b)(a^2 + ab + b^2)`;
- `a^3 + b^3 + c^3 - 3abc = (a+b+c)(a^2+b^2+c^2-ab-ac-bc)`;
and over any field proves the zero-sum corollary
`a + b + c = 0 -> a^3 + b^3 + c^3 = 3abc`.
-/

namespace ECDLP.CubicSumFactor

/-- Sum-of-cubes factorization. -/
theorem cube_add_factor {R : Type*} [CommRing R] (a b : R) :
    a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by
  ring

/-- Difference-of-cubes factorization. -/
theorem cube_sub_factor {R : Type*} [CommRing R] (a b : R) :
    a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by
  ring

/-- **Three-variable cubic factorization**:
`a^3 + b^3 + c^3 - 3abc = (a+b+c)(a^2+b^2+c^2 - ab - ac - bc)`. -/
theorem cube_sum_factor {R : Type*} [CommRing R] (a b c : R) :
    a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
      (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - a * c - b * c) := by
  ring

/-- Over a field, if `a+b+c=0` then `a^3+b^3+c^3 = 3abc`. -/
theorem cube_sum_eq_three_mul_of_sum_zero {K : Type*} [Field K]
    (a b c : K) (h : a + b + c = 0) :
    a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by
  have hfac := cube_sum_factor a b c
  have h0 : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c = 0 := by
    rw [hfac, h]
    ring
  exact sub_eq_zero.mp h0

end ECDLP.CubicSumFactor
