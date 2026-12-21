import Mathlib

namespace R86_3_EC_GLV_Cal

/-- `j = 0` curve endomorphism invariance over `ZMod p`:
if `y^2 = x^3 + b` and `beta^3 = 1`, then `(beta * x, y)` also lies on `y^2 = x^3 + b`. -/
theorem j0_endo_on_curve (p : ℕ) (b beta x y : ZMod p)
    (hbeta : beta ^ 3 = 1)
    (hon : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = (beta * x) ^ 3 + b := by
  rw [mul_pow, hbeta, one_mul]
  exact hon

/-- Cube-root-of-unity order-3 closure: `φ^3(x, y) = (x, y)` whenever `beta^3 = 1`. -/
theorem j0_endo_order_three (p : ℕ) (beta x : ZMod p) (hbeta : beta ^ 3 = 1) :
    beta * (beta * (beta * x)) = x := by
  have h : beta * (beta * (beta * x)) = beta ^ 3 * x := by ring
  rw [h, hbeta, one_mul]

end R86_3_EC_GLV_Cal
