import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R121.1: Miller's Algorithm Chord & Tangent Line-Function Vanishing
Over any commutative ring `R`, the Miller chord function `l(x, y) = (x2 - x1)*(y - y1) - (y2 - y1)*(x - x1)`
vanishes at both `(x1, y1)` and `(x2, y2)`, and the tangent function `t(x, y) = 2*y1*(y - y1) - 3*x1^2*(x - x1)`
vanishes at `(x1, y1)`.
-/

def millerChord {R : Type*} [CommRing R] (x1 y1 x2 y2 x y : R) : R :=
  (x2 - x1) * (y - y1) - (y2 - y1) * (x - x1)

def millerTangentJ0 {R : Type*} [CommRing R] (x1 y1 x y : R) : R :=
  2 * y1 * (y - y1) - 3 * x1 ^ 2 * (x - x1)

theorem miller_line_vanishing
    {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    millerChord x1 y1 x2 y2 x1 y1 = 0 ∧
    millerChord x1 y1 x2 y2 x2 y2 = 0 ∧
    millerTangentJ0 x1 y1 x1 y1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold millerChord; ring
  · unfold millerChord; ring
  · unfold millerTangentJ0; ring
