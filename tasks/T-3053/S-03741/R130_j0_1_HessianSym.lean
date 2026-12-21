import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R130_j0.1: Hessian Projective Homogeneity & S_3 Coordinate Symmetry
For any point `(X, Y, Z)` on `X^3 + Y^3 + Z^3 = 3*D*X*Y*Z` over any `CommRing`,
projective scaling `(lam*X, lam*Y, lam*Z)` and transpositions `(Y, X, Z)`,
`(X, Z, Y)` preserve the Hessian curve equation.
-/

theorem hessian_homogeneity_and_s3 {R : Type*} [CommRing R] (D X Y Z lam : R)
    (hcur : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * D * X * Y * Z) :
    ((lam * X) ^ 3 + (lam * Y) ^ 3 + (lam * Z) ^ 3 =
      3 * D * (lam * X) * (lam * Y) * (lam * Z)) ∧
    (Y ^ 3 + X ^ 3 + Z ^ 3 = 3 * D * Y * X * Z) ∧
    (X ^ 3 + Z ^ 3 + Y ^ 3 = 3 * D * X * Z * Y) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (lam * X) ^ 3 + (lam * Y) ^ 3 + (lam * Z) ^ 3
        = lam ^ 3 * (X ^ 3 + Y ^ 3 + Z ^ 3) := by ring
      _ = lam ^ 3 * (3 * D * X * Y * Z) := by rw [hcur]
      _ = 3 * D * (lam * X) * (lam * Y) * (lam * Z) := by ring
  · calc Y ^ 3 + X ^ 3 + Z ^ 3 = X ^ 3 + Y ^ 3 + Z ^ 3 := by ring
      _ = 3 * D * X * Y * Z := hcur
      _ = 3 * D * Y * X * Z := by ring
  · calc X ^ 3 + Z ^ 3 + Y ^ 3 = X ^ 3 + Y ^ 3 + Z ^ 3 := by ring
      _ = 3 * D * X * Y * Z := hcur
      _ = 3 * D * X * Z * Y := by ring
