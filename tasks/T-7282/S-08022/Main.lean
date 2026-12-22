import Mathlib

namespace ECDLP.R347J0

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 + x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)

theorem H1 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x2 x1 x3 ∧ f3 b x1 x2 x3 = f3 b x1 x3 x2 := by
  constructor
  · unfold f3; ring
  · unfold f3; ring

theorem H2 (b w x1 x2 x3 q p : ℤ) (h : w ^ 3 - 1 = q * p) :
    ∃ k : ℤ, f3 b (w * x1) (w * x2) (w * x3) - w * f3 b x1 x2 x3 = k * p := by
  refine ⟨w * q * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2
    - 2 * x1 * x2 * x3 * (x1 + x2 + x3)), ?_⟩
  unfold f3
  linear_combination (w * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2
    - 2 * x1 * x2 * x3 * (x1 + x2 + x3))) * h

theorem H3 {R : Type*} [CommRing R] (b x1 x2 x3 y1 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (h3 : (x1 - x2) ^ 2 * (x1 + x2 + x3) = (y2 - y1) ^ 2) :
    (x1 - x2) ^ 2 * f3 b x1 x2 x3 = 0 := by
  unfold f3
  linear_combination
    ((x1 - x2) ^ 2 * x3 + ((y2 - y1) ^ 2 - (x1 - x2) ^ 2 * (x1 + x2))
      - 2 * (x1 * x2 * (x1 + x2) + 2 * b)) * h3
    + (((y1 ^ 2 - x1 ^ 3 - b) + (y2 ^ 2 - x2 ^ 3 - b)) - 4 * y1 * y2 + 4 * y2 ^ 2) * h1
    + (((y1 ^ 2 - x1 ^ 3 - b) + (y2 ^ 2 - x2 ^ 3 - b)) - 4 * y1 * y2 + 4 * (x1 ^ 3 + b)) * h2

theorem main (b w x1 x2 x3 y1 y2 q p : ℤ) (hw : w ^ 3 - 1 = q * p)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (h3 : (x1 - x2) ^ 2 * (x1 + x2 + x3) = (y2 - y1) ^ 2) :
    (f3 b x1 x2 x3 = f3 b x2 x1 x3 ∧ f3 b x1 x2 x3 = f3 b x1 x3 x2) ∧
    (∃ k : ℤ, f3 b (w * x1) (w * x2) (w * x3) - w * f3 b x1 x2 x3 = k * p) ∧
    (x1 - x2) ^ 2 * f3 b x1 x2 x3 = 0 :=
  ⟨H1 b x1 x2 x3, H2 b w x1 x2 x3 q p hw, H3 b x1 x2 x3 y1 y2 h1 h2 h3⟩

end ECDLP.R347J0
