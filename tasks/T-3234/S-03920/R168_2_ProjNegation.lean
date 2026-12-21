import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R168.2: Homogeneous Projective Negation & Scalar-Equivalence Invariance
Over any commutative ring `R`, if `Y^2 * Z = X^3 + a*X*Z^2 + b*Z^3`, then both
`(-Y, X, Z)` and `(s*X, s*Y, s*Z)` satisfy the homogeneous curve equation.
-/

theorem homogeneous_proj_neg_scale {R : Type*} [CommRing R] (a b X Y Z s : R)
    (hproj : Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) :
    ((-Y) ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) ∧
    ((s * Y) ^ 2 * (s * Z) = (s * X) ^ 3 + a * (s * X) * (s * Z) ^ 2 + b * (s * Z) ^ 3) := by
  constructor
  · calc (-Y) ^ 2 * Z = Y ^ 2 * Z := by ring
      _ = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3 := hproj
  · calc (s * Y) ^ 2 * (s * Z) = s ^ 3 * (Y ^ 2 * Z) := by ring
      _ = s ^ 3 * (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) := by rw [hproj]
      _ = (s * X) ^ 3 + a * (s * X) * (s * Z) ^ 2 + b * (s * Z) ^ 3 := by ring
