import Mathlib.Tactic.Ring

namespace B05D_2

/-- Affine Miller-loop tangent line `L_P(x, y) = 2*y1*(y - y1) - 3*x1^2*(x - x1)` on `y^2 = x^3 + b`. -/
def j0TangentLine {R : Type*} [CommRing R] (x1 y1 x y : R) : R :=
  2 * y1 * (y - y1) - 3 * x1 ^ 2 * (x - x1)

/-- The Miller tangent line vanishes at the base point `P = (x1, y1)`. -/
theorem j0_tangent_vanishes_at_P {R : Type*} [CommRing R] (x1 y1 : R) :
    j0TangentLine x1 y1 x1 y1 = 0 := by
  unfold j0TangentLine
  ring

/-- The homogenized Miller tangent line vanishes identically at `-[2]P = (X', -Y', Z')`
    (verifying the divisor `div(L_P) = 2(P) + (-[2]P) - 3(O)`). -/
theorem j0_tangent_vanishes_at_neg_double {R : Type*} [CommRing R] (x1 y1 : R) :
    let M := 3 * x1 ^ 2
    let S := 4 * x1 * y1 ^ 2
    let Xp := M ^ 2 - 2 * S
    let Yp := M * (S - Xp) - 8 * y1 ^ 4
    let Zp := 2 * y1
    2 * y1 * (-Yp - y1 * Zp ^ 3) - 3 * x1 ^ 2 * (Xp * Zp - x1 * Zp ^ 3) = 0 := by
  dsimp only
  ring

/-- Exact `G_3` CM-automorphism invariance of the `j = 0` Miller tangent line:
    `L_{φ(P)}(w*x, y) = L_P(x, y)` whenever `w^3 = 1`. -/
theorem j0_tangent_phi_invariant {R : Type*} [CommRing R] (w x1 y1 x y : R)
    (hw : w ^ 3 = 1) :
    j0TangentLine (w * x1) y1 (w * x) y = j0TangentLine x1 y1 x y := by
  unfold j0TangentLine
  calc
    2 * y1 * (y - y1) - 3 * (w * x1) ^ 2 * (w * x - w * x1)
        = 2 * y1 * (y - y1) - 3 * w ^ 3 * x1 ^ 2 * (x - x1) := by ring
    _ = 2 * y1 * (y - y1) - 3 * 1 * x1 ^ 2 * (x - x1) := by rw [hw]
    _ = 2 * y1 * (y - y1) - 3 * x1 ^ 2 * (x - x1) := by ring

end B05D_2
