import Mathlib

namespace R92_1_J0Doubling

/-- Exact algebraic soundness of `a = 0` affine point doubling on `y^2 = x^3 + b` over any field `K`:
with `lam = 3*x^2 / (2*y)`, `x3 = lam^2 - 2*x`, `y3 = lam*(x - x3) - y`, we have `y3^2 = x3^3 + b`. -/
theorem j0_doubling_on_curve {K : Type*} [Field K] (b x y : K)
    (hon : y ^ 2 = x ^ 3 + b) (h2y : 2 * y ≠ 0) :
    let lam := (3 * x ^ 2) / (2 * y)
    let x3 := lam ^ 2 - 2 * x
    let y3 := lam * (x - x3) - y
    y3 ^ 2 = x3 ^ 3 + b := by
  dsimp only
  have hb : b = y ^ 2 - x ^ 3 := by linear_combination -hon
  have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul h2y
  have hy : y ≠ 0 := right_ne_zero_of_mul h2y
  rw [hb]
  field_simp [h2, hy]
  ring

end R92_1_J0Doubling
