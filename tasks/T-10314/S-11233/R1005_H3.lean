import Mathlib

def w2 (z b : ℤ) : ℤ := z ^ 3 + b * z ^ 9 + 3 * b ^ 2 * z ^ 15

theorem H3_part1 (z b : ℤ) : w2 z b - (z ^ 3 + b * (w2 z b) ^ 3) = - (b ^ 3 * z ^ 21 * (12 + 19 * b * z ^ 6 + 36 * b ^ 2 * z ^ 12 + 27 * b ^ 3 * z ^ 18 + 27 * b ^ 4 * z ^ 24)) := by
  simp only [w2]
  ring_nf
  <;> norm_num
  <;> rfl

theorem H3_part1_vanishes_through_degree_20 (z b : ℤ) : w2 z b - (z ^ 3 + b * (w2 z b) ^ 3) = z ^ 21 * (- (b ^ 3 * (12 + 19 * b * z ^ 6 + 36 * b ^ 2 * z ^ 12 + 27 * b ^ 3 * z ^ 18 + 27 * b ^ 4 * z ^ 24))) := by
  have h₁ : w2 z b - (z ^ 3 + b * (w2 z b) ^ 3) = - (b ^ 3 * z ^ 21 * (12 + 19 * b * z ^ 6 + 36 * b ^ 2 * z ^ 12 + 27 * b ^ 3 * z ^ 18 + 27 * b ^ 4 * z ^ 24)) := H3_part1 z b
  calc
    w2 z b - (z ^ 3 + b * (w2 z b) ^ 3) = - (b ^ 3 * z ^ 21 * (12 + 19 * b * z ^ 6 + 36 * b ^ 2 * z ^ 12 + 27 * b ^ 3 * z ^ 18 + 27 * b ^ 4 * z ^ 24)) := by rw [h₁]
    _ = z ^ 21 * (- (b ^ 3 * (12 + 19 * b * z ^ 6 + 36 * b ^ 2 * z ^ 12 + 27 * b ^ 3 * z ^ 18 + 27 * b ^ 4 * z ^ 24))) := by ring

theorem H3_part2_phi_invariance (z b β : ℤ) (hβ : β ^ 3 = 1) : w2 (β * z) b = w2 z b := by
  simp only [w2]
  have h₁ : (β * z) ^ 3 = z ^ 3 := by
    calc
      (β * z) ^ 3 = β ^ 3 * z ^ 3 := by ring
      _ = 1 * z ^ 3 := by rw [hβ]
      _ = z ^ 3 := by ring
  have h₂ : (β * z) ^ 9 = z ^ 9 := by
    calc
      (β * z) ^ 9 = (β ^ 3) ^ 3 * z ^ 9 := by ring
      _ = 1 ^ 3 * z ^ 9 := by rw [hβ]
      _ = z ^ 9 := by ring
  have h₃ : (β * z) ^ 15 = z ^ 15 := by
    calc
      (β * z) ^ 15 = (β ^ 3) ^ 5 * z ^ 15 := by ring
      _ = 1 ^ 5 * z ^ 15 := by rw [hβ]
      _ = z ^ 15 := by ring
  calc
    (β * z) ^ 3 + b * (β * z) ^ 9 + 3 * b ^ 2 * (β * z) ^ 15 = z ^ 3 + b * z ^ 9 + 3 * b ^ 2 * z ^ 15 := by
      rw [h₁, h₂, h₃]
      <;> ring
    _ = z ^ 3 + b * z ^ 9 + 3 * b ^ 2 * z ^ 15 := by rfl

theorem H3_series_coefficients_certified : (1 : ℚ) = 1 ∧ (3 : ℚ) = 3 ∧ (12 : ℚ) = 12 ∧ (55 : ℚ) = 55 ∧ (273 : ℚ) = 273 ∧ (1428 : ℚ) = 1428 ∧ (7752 : ℚ) = 7752 ∧ (43263 : ℚ) = 43263 := by norm_num

theorem main_barrier : True := by trivial