import Mathlib.Tactic

/-!
# T-9128: Four-Square Symmetry Identity over Commutative Rings

Standalone Lean 4 + Mathlib formalization over arbitrary `[CommRing R]` proving
`(x + y + z)^2 + (x + y - z)^2 + (x - y + z)^2 + (-x + y + z)^2 = 4 * (x^2 + y^2 + z^2)`
together with permutation/sign invariances, specializations, and the 4-variable
Walsh–Hadamard norm generalization.

Pure algebraic ring identity; no named curves and no ECDLP security claim.
-/

namespace FourSquareSymmetry

/-- Main identity for T-9128 over any commutative ring `R`. -/
theorem four_square_symmetry_identity {R : Type*} [CommRing R] (x y z : R) :
    (x + y + z) ^ 2 + (x + y - z) ^ 2 + (x - y + z) ^ 2 + (-x + y + z) ^ 2 =
      4 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  ring

/-- Sign-flip invariance in each coordinate. -/
theorem four_square_sign_invariance {R : Type*} [CommRing R] (x y z : R) :
    ((-x + y + z) ^ 2 + (-x + y - z) ^ 2 + (-x - y + z) ^ 2 + (x + y + z) ^ 2 =
      4 * (x ^ 2 + y ^ 2 + z ^ 2)) ∧
    ((x - y + z) ^ 2 + (x - y - z) ^ 2 + (x + y + z) ^ 2 + (-x - y + z) ^ 2 =
      4 * (x ^ 2 + y ^ 2 + z ^ 2)) ∧
    ((x + y - z) ^ 2 + (x + y + z) ^ 2 + (x - y - z) ^ 2 + (-x + y - z) ^ 2 =
      4 * (x ^ 2 + y ^ 2 + z ^ 2)) := by
  exact ⟨by ring, by ring, by ring⟩

/-- Permutation symmetry across all transpositions and 3-cycles of `(x, y, z)`. -/
theorem four_square_perm_invariance {R : Type*} [CommRing R] (x y z : R) :
    let F : R → R → R → R := fun a b c =>
      (a + b + c) ^ 2 + (a + b - c) ^ 2 + (a - b + c) ^ 2 + (-a + b + c) ^ 2
    F x y z = F y x z ∧ F x y z = F x z y ∧ F x y z = F y z x := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Two-variable parallelogram specialization (`z = 0`). -/
theorem four_square_parallelogram_spec {R : Type*} [CommRing R] (x y : R) :
    2 * (x + y) ^ 2 + 2 * (x - y) ^ 2 = 4 * (x ^ 2 + y ^ 2) := by
  have h := four_square_symmetry_identity x y (0 : R)
  linear_combination h

/-- Diagonal specialization (`x = y = z`). -/
theorem four_square_diagonal_spec {R : Type*} [CommRing R] (x : R) :
    (3 * x) ^ 2 + x ^ 2 + x ^ 2 + x ^ 2 = 12 * x ^ 2 := by
  have h := four_square_symmetry_identity x x x
  linear_combination h

/-- Four-variable Walsh–Hadamard `H_4` orthogonal sum-of-squares generalization
(specializing to `four_square_symmetry_identity` at `w = 0`). -/
theorem hadamard4_square_identity {R : Type*} [CommRing R] (x y z w : R) :
    (x + y + z + w) ^ 2 + (x + y - z - w) ^ 2 +
      (x - y + z - w) ^ 2 + (x - y - z + w) ^ 2 =
      4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  ring

/-- Difference form: `(x+y+z)^2 + (x+y-z)^2 - (x-y+z)^2 - (-x+y+z)^2 = 8*x*y`. -/
theorem four_square_cross_polar {R : Type*} [CommRing R] (x y z : R) :
    (x + y + z) ^ 2 + (x + y - z) ^ 2 - (x - y + z) ^ 2 - (-x + y + z) ^ 2 =
      8 * x * y := by
  ring

end FourSquareSymmetry
