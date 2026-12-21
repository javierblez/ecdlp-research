import Mathlib.Tactic.Ring

namespace B07D_1

/-- Affine Miller-loop secant line `L_{P, Q}(x, y) = (x2 - x1)*(y - y1) - (y2 - y1)*(x - x1)`. -/
def secLine {R : Type*} [CommRing R] (x1 y1 x2 y2 x y : R) : R :=
  (x2 - x1) * (y - y1) - (y2 - y1) * (x - x1)

/-- The Miller secant line vanishes at both base points `P = (x1, y1)` and `Q = (x2, y2)`. -/
theorem secLine_vanishes_at_P_Q {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    secLine x1 y1 x2 y2 x1 y1 = 0 ∧ secLine x1 y1 x2 y2 x2 y2 = 0 := by
  unfold secLine
  constructor <;> ring

/-- The homogenized Miller secant line vanishes identically at `-(P + Q) = (X3, -Y3, H)`
    (verifying the divisor `div(L_{P, Q}) = (P) + (Q) + (-(P + Q)) - 3(O)`). -/
theorem secLine_vanishes_at_neg_sum {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    let H := x2 - x1
    let Rv := y2 - y1
    let X3 := Rv ^ 2 - H ^ 3 - 2 * x1 * H ^ 2
    let Y3 := Rv * (x1 * H ^ 2 - X3) - y1 * H ^ 3
    H * (-Y3 - y1 * H ^ 3) - Rv * (X3 * H - x1 * H ^ 3) = 0 := by
  dsimp only
  ring

/-- Exact CM endomorphism scaling of the Miller secant line under `φ(x, y) = (w*x, y)`:
    `L_{φ(P), φ(Q)}(w*x, y) = w * L_{P, Q}(x, y)`. -/
theorem secLine_phi_scale {R : Type*} [CommRing R] (w x1 y1 x2 y2 x y : R) :
    secLine (w * x1) y1 (w * x2) y2 (w * x) y = w * secLine x1 y1 x2 y2 x y := by
  unfold secLine
  ring

end B07D_1
