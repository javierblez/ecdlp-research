import Mathlib

namespace ECDLP.R347J0

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 + x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)

theorem f3_symm_form {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2
      - 2 * x1 * x2 * x3 * (x1 + x2 + x3) - 4 * b * (x1 + x2 + x3) := by
  unfold f3
  ring

theorem H1 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x2 x1 x3 ∧ f3 b x1 x2 x3 = f3 b x1 x3 x2 := by
  constructor
  · unfold f3; ring
  · unfold f3; ring

theorem H1_full {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x2 x1 x3 ∧ f3 b x1 x2 x3 = f3 b x1 x3 x2 ∧
    f3 b x1 x2 x3 = f3 b x2 x3 x1 ∧ f3 b x1 x2 x3 = f3 b x3 x1 x2 ∧
    f3 b x1 x2 x3 = f3 b x3 x2 x1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold f3 <;> ring

end ECDLP.R347J0
