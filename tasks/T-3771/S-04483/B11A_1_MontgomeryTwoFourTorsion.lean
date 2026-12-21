import Mathlib.Tactic.Ring

namespace B11A_1

/-- Every Montgomery curve `B*y^2 = x^3 + A*x^2 + x` has the universal 2-torsion point `(0, 0)`,
    and points at `x = 1` (`B*y^2 = A + 2`) or `x = -1` (`B*y^2 = A - 2`) have doubling
    X-numerator `(x^2 - 1)^2 = 0` with denominator `±4*(A ± 2)`, mapping `[2]P` to `(0, 0)` (exact 4-torsion). -/
theorem montgomery_2_and_4_torsion {R : Type*} [CommRing R] (A B y1 ym1 : R)
    (h1 : B * y1 ^ 2 = A + 2) (hm1 : B * ym1 ^ 2 = A - 2) :
    (B * (0 : R) ^ 2 = (0 : R) ^ 3 + A * (0 : R) ^ 2 + 0) ∧
    (B * y1 ^ 2 = (1 : R) ^ 3 + A * (1 : R) ^ 2 + 1) ∧
    (((1 : R) ^ 2 - 1) ^ 2 = 0 ∧ 4 * (1 : R) * ((1 : R) ^ 2 + A * 1 + 1) = 4 * (A + 2)) ∧
    (B * ym1 ^ 2 = (-1 : R) ^ 3 + A * (-1 : R) ^ 2 + (-1)) ∧
    ((((-1 : R) ^ 2 - 1) ^ 2 = 0) ∧
      4 * (-1 : R) * ((-1 : R) ^ 2 + A * (-1) + 1) = 4 * (A - 2)) := by
  refine ⟨by ring, ?_, ⟨by ring, by ring⟩, ?_, ⟨by ring, by ring⟩⟩
  · rw [h1]; ring
  · rw [hm1]; ring

/-- Projective Montgomery x-only doubling `(X : Z) ↦ ((X^2 - Z^2)^2 : 4*X*Z*(X^2 + A*X*Z + Z^2))`
    maps `(±Z : Z)` to `(0 : 4*Z^4*(A ± 2))` = affine `x = 0` (exact 2-torsion). -/
theorem montgomery_proj_4torsion_double {R : Type*} [CommRing R] (A Z : R) :
    ((Z ^ 2 - Z ^ 2) ^ 2 = 0 ∧ 4 * Z * Z * (Z ^ 2 + A * Z * Z + Z ^ 2) = 4 * Z ^ 4 * (A + 2)) ∧
    (((-Z) ^ 2 - Z ^ 2) ^ 2 = 0 ∧
      4 * (-Z) * Z * ((-Z) ^ 2 + A * (-Z) * Z + Z ^ 2) = 4 * Z ^ 4 * (A - 2)) := by
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

end B11A_1
