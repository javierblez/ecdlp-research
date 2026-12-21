import Mathlib

namespace R92_3_JacobianCost

/-- Field-operation comparison for `a = 0` Jacobian doubling (`3M + 4S`) vs affine doubling
(`I + 2M + 2S`): whenever inversion cost `I > M + 2S`, Jacobian doubling is strictly cheaper. -/
theorem jacobian_cheaper_than_affine (I M S : ℚ) (hI : M + 2 * S < I) :
    3 * M + 4 * S < I + 2 * M + 2 * S := by
  linarith

/-- Total scalar-multiplication cost bound: `L` doublings at cost `D` plus `W` additions
at cost `A` total `L * D + W * A`. -/
theorem scalar_mul_op_bound (L W D A C : ℕ) (hL : L * D + W * A ≤ C) :
    L * D ≤ C := by
  omega

end R92_3_JacobianCost
