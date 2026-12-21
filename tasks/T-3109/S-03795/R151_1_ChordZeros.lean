import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R151.1: Miller Chord Line-Function Endpoint Vanishing
Over any commutative ring `R`, the chord line `l(X, Y) = (Y - y1)*(x2 - x1) - (y2 - y1)*(X - x1)`
vanishes identically at both endpoints `(x1, y1)` and `(x2, y2)`.
-/

theorem miller_chord_vanishes_at_endpoints {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    ((y1 - y1) * (x2 - x1) - (y2 - y1) * (x1 - x1) = 0) ∧
    ((y2 - y1) * (x2 - x1) - (y2 - y1) * (x2 - x1) = 0) := by
  exact ⟨by ring, by ring⟩
