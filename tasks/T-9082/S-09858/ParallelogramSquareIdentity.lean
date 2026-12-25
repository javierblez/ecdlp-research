import Mathlib.Tactic

namespace ECDLP.ParallelogramSquare

theorem parallelogram_square_identity {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
  ring

theorem polarization_difference_identity {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 2 - (x - y) ^ 2 = 4 * x * y := by
  ring

theorem parallelogram_two_coord {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ : R) :
    ((x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2) + ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) =
      2 * ((x₁ ^ 2 + x₂ ^ 2) + (y₁ ^ 2 + y₂ ^ 2)) := by
  ring

theorem parallelogram_swap {R : Type*} [CommRing R] (x y : R) :
    (y + x) ^ 2 + (y - x) ^ 2 = (x + y) ^ 2 + (x - y) ^ 2 := by
  ring

theorem parallelogram_neg_right {R : Type*} [CommRing R] (x y : R) :
    (x + (-y)) ^ 2 + (x - (-y)) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
  ring

theorem parallelogram_scaling {R : Type*} [CommRing R] (c x y : R) :
    (c * x + c * y) ^ 2 + (c * x - c * y) ^ 2 = 2 * c ^ 2 * (x ^ 2 + y ^ 2) := by
  ring

theorem parallelogram_diag {R : Type*} [CommRing R] (x : R) :
    (x + x) ^ 2 + (x - x) ^ 2 = 4 * x ^ 2 := by
  ring

theorem parallelogram_dvd_two {R : Type*} [CommRing R] (x y : R) :
    (2 : R) ∣ (x + y) ^ 2 + (x - y) ^ 2 := by
  refine ⟨x ^ 2 + y ^ 2, ?_⟩
  exact parallelogram_square_identity x y

theorem parallelogram_zmod (n : ℕ) (x y : ZMod n) :
    (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) :=
  parallelogram_square_identity x y

end ECDLP.ParallelogramSquare
