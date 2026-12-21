import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R130_j0.2: Hessian Negation Cancellation to Identity (1 : -1 : 0)
For any point `(X, Y, Z)` and its negation `(Y, X, Z)`, the Hessian addition
formula produces `(x3, y3, z3)` satisfying `x3 + y3 = 0` and `z3 = 0`, which
lies on the curve at the identity `(1 : -1 : 0)` whenever `x3 ≠ 0`.
-/

theorem hessian_negation_cancellation {R : Type*} [CommRing R] (D X Y Z : R) :
    ((Y ^ 2 * Y * Z - X ^ 2 * X * Z) + (X ^ 2 * X * Z - Y ^ 2 * Y * Z) = 0) ∧
    (Z ^ 2 * Y * X - Z ^ 2 * X * Y = 0) ∧
    ((1 : R) ^ 3 + (-1 : R) ^ 3 + (0 : R) ^ 3 = 3 * D * 1 * (-1) * 0) := by
  exact ⟨by ring, by ring, by ring⟩
