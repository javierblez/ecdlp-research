import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B27C_1

/-- Homogeneous `j = 0` Jacobian Miller tangent line at `T = (X1, Y1, Z1)` evaluated at `(x, y)`. -/
def millerTangent {R : Type*} [CommRing R] (X1 Y1 Z1 x y : R) : R :=
  2 * Y1 * Z1 ^ 3 * y - 3 * X1 ^ 2 * Z1 ^ 2 * x + (3 * X1 ^ 3 - 2 * Y1 ^ 2)

/-- Homogeneous `j = 0` Jacobian Miller mixed-addition chord line through `T = (X1, Y1, Z1)` and `Q = (x2, y2)`. -/
def millerChord {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 x y : R) : R :=
  let H := x2 * Z1 ^ 2 - X1
  let R_ := y2 * Z1 ^ 3 - Y1
  H * Z1 * y - R_ * x + (R_ * x2 - H * Z1 * y2)

/-- Exact `j = 0` Jacobian Miller-Loop Tangent & Chord Line Divisor-Vanishing and CM `φ`-Invariance
    Theorem over ANY `CommRing R`. -/
theorem j0_jacobian_miller_lines_vanishing_and_cm {R : Type*} [CommRing R]
    (β X1 Y1 Z1 x2 y2 x y : R) (hβ : β ^ 3 = 1) :
    -- Jacobian doubling outputs (X3d, Y3d, Z3d)
    let X3d := 9 * X1 ^ 4 - 8 * X1 * Y1 ^ 2
    let Y3d := 3 * X1 ^ 2 * (4 * X1 * Y1 ^ 2 - X3d) - 8 * Y1 ^ 4
    let Z3d := 2 * Y1 * Z1
    -- Jacobian mixed-addition outputs (X3a, Y3a, Z3a)
    let H := x2 * Z1 ^ 2 - X1
    let R_ := y2 * Z1 ^ 3 - Y1
    let X3a := R_ ^ 2 - H ^ 3 - 2 * X1 * H ^ 2
    let Y3a := R_ * (X1 * H ^ 2 - X3a) - Y1 * H ^ 3
    let Z3a := Z1 * H
    -- 1. Tangent line vanishes at T and at -2T (cleared denominators)
    (2 * Y1 * Y1 - 3 * X1 ^ 2 * X1 + (3 * X1 ^ 3 - 2 * Y1 ^ 2) = 0) ∧
    (2 * Y1 * Z1 ^ 3 * (-Y3d) - 3 * X1 ^ 2 * Z1 ^ 2 * (X3d * Z3d) + (3 * X1 ^ 3 - 2 * Y1 ^ 2) * Z3d ^ 3 = 0) ∧
    -- 2. Chord line vanishes at Q, at T, and at -(T + Q) (cleared denominators)
    (millerChord X1 Y1 Z1 x2 y2 x2 y2 = 0) ∧
    (H * Z1 * Y1 - R_ * (X1 * Z1) + (R_ * x2 - H * Z1 * y2) * Z1 ^ 3 = 0) ∧
    (H * Z1 * (-Y3a) - R_ * (X3a * Z3a) + (R_ * x2 - H * Z1 * y2) * Z3a ^ 3 = 0) ∧
    -- 3. CM φ-invariance of tangent line and φ-homogeneity of chord line
    (millerTangent (β * X1) Y1 Z1 (β * x) y = millerTangent X1 Y1 Z1 x y) ∧
    (millerChord (β * X1) Y1 Z1 (β * x2) y2 (β * x) y = β * millerChord X1 Y1 Z1 x2 y2 x y) := by
  dsimp only [millerTangent, millerChord]
  refine ⟨by ring, by ring, by ring, by ring, by ring, ?_, ?_⟩
  · ring_nf; simp only [hβ]; ring
  · ring

end B27C_1
