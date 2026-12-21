import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Defs

namespace B02E_1

/-- Residual of substituting the line `y = lam * x + nu` into `y^2 = x^3 + a*x + b`. -/
def lineResidual {R : Type*} [CommRing R] (a b lam nu x : R) : R :=
  x ^ 3 + a * x + b - (lam * x + nu) ^ 2

/-- Exact Lagrange-remainder identity at `x3 = lam^2 - x1 - x2`: because the cubic and quadratic
    terms of `lineResidual` match `(x - x1)*(x - x2)*(x - x3)`, the linear remainder satisfies
    `(x2 - x1) * f(x3) = (x3 - x1) * f(x2) + (x2 - x3) * f(x1)` over every `CommRing R`. -/
theorem chord_lagrange_remainder {R : Type*} [CommRing R] (a b lam nu x1 x2 : R) :
    let x3 := lam ^ 2 - x1 - x2
    (x2 - x1) * lineResidual a b lam nu x3 =
      (x3 - x1) * lineResidual a b lam nu x2 +
      (x2 - x3) * lineResidual a b lam nu x1 := by
  unfold lineResidual
  dsimp only
  ring

/-- Affine chord-law closure over any integral domain `R`: if `(x1, lam*x1+nu)` and `(x2, lam*x2+nu)`
    are two points on `y^2 = x^3 + a*x + b` with `x1 ≠ x2`, then the reflected third intersection
    `(x3, y3) = (lam^2 - x1 - x2, -(lam*x3 + nu))` lies on the curve. -/
theorem chord_third_point_on_curve {R : Type*} [CommRing R] [IsDomain R]
    (a b lam nu x1 x2 : R)
    (hne : x1 ≠ x2)
    (h1 : (lam * x1 + nu) ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : (lam * x2 + nu) ^ 2 = x2 ^ 3 + a * x2 + b) :
    let x3 := lam ^ 2 - x1 - x2
    let y3 := -(lam * x3 + nu)
    y3 ^ 2 = x3 ^ 3 + a * x3 + b := by
  dsimp only
  have hf1 : lineResidual a b lam nu x1 = 0 := by unfold lineResidual; exact sub_eq_zero.mpr h1.symm
  have hf2 : lineResidual a b lam nu x2 = 0 := by unfold lineResidual; exact sub_eq_zero.mpr h2.symm
  have hrem := chord_lagrange_remainder a b lam nu x1 x2
  dsimp only at hrem
  rw [hf1, hf2, mul_zero, mul_zero, add_zero] at hrem
  have hne' : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hf3 : lineResidual a b lam nu (lam ^ 2 - x1 - x2) = 0 :=
    (mul_eq_zero.mp hrem).resolve_left hne'
  unfold lineResidual at hf3
  have hpos : (lam * (lam ^ 2 - x1 - x2) + nu) ^ 2 =
      (lam ^ 2 - x1 - x2) ^ 3 + a * (lam ^ 2 - x1 - x2) + b :=
    (sub_eq_zero.mp hf3).symm
  calc
    (-(lam * (lam ^ 2 - x1 - x2) + nu)) ^ 2 = (lam * (lam ^ 2 - x1 - x2) + nu) ^ 2 := by ring
    _ = (lam ^ 2 - x1 - x2) ^ 3 + a * (lam ^ 2 - x1 - x2) + b := hpos

end B02E_1
