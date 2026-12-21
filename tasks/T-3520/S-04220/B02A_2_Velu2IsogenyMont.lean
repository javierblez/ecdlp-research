import Mathlib.Tactic.Ring

namespace B02A_2

/-- Cleared-denominator degree-2 Vélu isogeny with kernel `{O, (0, 0)}` mapping
    `E_{A,B}: y^2 = x^3 + A*x^2 + B*x` to `E_{-2A, A^2-4B}` via
    `x1 = (x^2 + A*x + B)/x`, `y1 = y*(x^2 - B)/x^2`. -/
theorem velu_2iso_cleared {R : Type*} [CommRing R] (A B x y : R)
    (h : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    let X1 := x ^ 2 + A * x + B
    let Y1 := y * (x ^ 2 - B)
    let A1 := -2 * A
    let B1 := A ^ 2 - 4 * B
    Y1 ^ 2 = x * X1 ^ 3 + A1 * x ^ 2 * X1 ^ 2 + B1 * x ^ 3 * X1 := by
  dsimp only
  calc
    (y * (x ^ 2 - B)) ^ 2 = y ^ 2 * (x ^ 2 - B) ^ 2 := by ring
    _ = (x ^ 3 + A * x ^ 2 + B * x) * (x ^ 2 - B) ^ 2 := by rw [h]
    _ = x * (x ^ 2 + A * x + B) ^ 3 + (-2 * A) * x ^ 2 * (x ^ 2 + A * x + B) ^ 2 +
        (A ^ 2 - 4 * B) * x ^ 3 * (x ^ 2 + A * x + B) := by ring

/-- Dual 2-isogeny parameter composition: applying `(A, B) ↦ (-2A, A^2 - 4B)` twice
    produces `(4A, 16B)`, matching the scaling isomorphism `(x, y) ↦ (4x, 8y)` of `E_{A,B}`. -/
theorem velu_2iso_dual_params {R : Type*} [CommRing R] (A B : R) :
    -2 * (-2 * A) = 4 * A ∧ (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B := by
  constructor <;> ring

/-- Exact curve isomorphism between `E_{A,B}` and its dual 2-isogeny codomain `E_{4A, 16B}`. -/
theorem velu_2iso_dual_codomain_iso {R : Type*} [CommRing R] (A B x y : R)
    (h : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    (8 * y) ^ 2 = (4 * x) ^ 3 + (4 * A) * (4 * x) ^ 2 + (16 * B) * (4 * x) := by
  calc
    (8 * y) ^ 2 = 64 * y ^ 2 := by ring
    _ = 64 * (x ^ 3 + A * x ^ 2 + B * x) := by rw [h]
    _ = (4 * x) ^ 3 + (4 * A) * (4 * x) ^ 2 + (16 * B) * (4 * x) := by ring

end B02A_2
