import Mathlib

namespace R108_3_EC_Maurer

/-- Auxiliary Weierstrass curve negation invariance over `ZMod r`:
if `(x, y)` lies on `y^2 = x^3 + A*x + B`, then `(x, -y)` also lies on the curve. -/
theorem aux_curve_neg_on_curve (r : ℕ) (A B x y : ZMod r)
    (hon : y ^ 2 = x ^ 3 + A * x + B) :
    (-y) ^ 2 = x ^ 3 + A * x + B := by
  rw [neg_sq]
  exact hon

/-- Exact modular lifting soundness: if `x_rec < r`, `x < r`, `r ≤ M`, and
`x_rec % M = x % M`, then `x_rec = x`. -/
theorem maurer_recovery_exact (r M x x_rec : ℕ)
    (hM : r ≤ M) (hx : x < r) (hxrec : x_rec < r)
    (hmod : x_rec % M = x % M) :
    x_rec = x := by
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hxrec hM),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hx hM)] at hmod
  exact hmod

end R108_3_EC_Maurer
