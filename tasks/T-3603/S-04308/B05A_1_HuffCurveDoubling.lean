import Mathlib.Tactic.Ring

namespace B05A_1

/-- Joye-Tibouchi-Vergnaud Huff elliptic curve equation `a*x*(y^2 - 1) = b*y*(x^2 - 1)`. -/
def onHuff {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- Exact cleared-denominator Huff doubling curve preservation over any `CommRing R`. -/
theorem huff_double_on_curve {R : Type*} [CommRing R] (a b x y : R)
    (h : onHuff a b x y) :
    let X3 := 2 * x * (1 + y ^ 2)
    let Zx := (1 + x ^ 2) * (1 - y ^ 2)
    let Y3 := 2 * y * (1 + x ^ 2)
    let Zy := (1 - x ^ 2) * (1 + y ^ 2)
    a * X3 * Zx * (Y3 ^ 2 - Zy ^ 2) = b * Y3 * Zy * (X3 ^ 2 - Zx ^ 2) := by
  unfold onHuff at h
  dsimp only
  have hsq :
      (2 * y * (1 + x ^ 2)) ^ 2 - ((1 - x ^ 2) * (1 + y ^ 2)) ^ 2 =
      (2 * x * (1 + y ^ 2)) ^ 2 - ((1 + x ^ 2) * (1 - y ^ 2)) ^ 2 := by
    ring
  rw [hsq]
  calc
    a * (2 * x * (1 + y ^ 2)) * ((1 + x ^ 2) * (1 - y ^ 2)) *
        ((2 * x * (1 + y ^ 2)) ^ 2 - ((1 + x ^ 2) * (1 - y ^ 2)) ^ 2)
        = (-2 * (1 + x ^ 2) * (1 + y ^ 2) * ((2 * x * (1 + y ^ 2)) ^ 2 - ((1 + x ^ 2) * (1 - y ^ 2)) ^ 2)) *
          (a * x * (y ^ 2 - 1)) := by ring
    _ = (-2 * (1 + x ^ 2) * (1 + y ^ 2) * ((2 * x * (1 + y ^ 2)) ^ 2 - ((1 + x ^ 2) * (1 - y ^ 2)) ^ 2)) *
        (b * y * (x ^ 2 - 1)) := by rw [h]
    _ = b * (2 * y * (1 + x ^ 2)) * ((1 - x ^ 2) * (1 + y ^ 2)) *
        ((2 * x * (1 + y ^ 2)) ^ 2 - ((1 + x ^ 2) * (1 - y ^ 2)) ^ 2) := by ring

/-- Huff negation `(-x, -y)` lies on the curve, and adding `(x, y) + (-x, -y)` yields `X3 = 0, Y3 = 0`. -/
theorem huff_neg_and_inverse {R : Type*} [CommRing R] (a b x y : R)
    (h : onHuff a b x y) :
    onHuff a b (-x) (-y) ∧
    (x + -x) * (1 + y * (-y)) = 0 ∧
    (y + -y) * (1 + x * (-x)) = 0 := by
  unfold onHuff at h ⊢
  refine ⟨?_, by ring, by ring⟩
  calc
    a * (-x) * ((-y) ^ 2 - 1) = -(a * x * (y ^ 2 - 1)) := by ring
    _ = -(b * y * (x ^ 2 - 1)) := by rw [h]
    _ = b * (-y) * ((-x) ^ 2 - 1) := by ring

end B05A_1
