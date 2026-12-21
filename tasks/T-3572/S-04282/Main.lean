import Mathlib

def frobTrace (p t : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | n + 2 => t * frobTrace p t (n + 1) - p * frobTrace p t n

theorem frobTrace_two (p t : ℤ) :
    frobTrace p t 2 = t ^ 2 - 2 * p := by
  simp [frobTrace]
  ring

theorem frobTrace_three (p t : ℤ) :
    frobTrace p t 3 = t ^ 3 - 3 * p * t := by
  simp [frobTrace]
  ring

theorem frobTrace_six (p t : ℤ) :
    frobTrace p t 6 = (t ^ 3 - 3 * p * t) ^ 2 - 2 * p ^ 3 := by
  simp [frobTrace]
  ring

theorem frobTrace_three_dvd (p t : ℤ) :
    (p + 1 - t) ∣ (p ^ 3 + 1 - frobTrace p t 3) := by
  refine ⟨(p + 1 - t) ^ 2 - 3 * (p + 1) * (p + 1 - t)
      + 3 * (p ^ 2 + p + 1), ?_⟩
  rw [frobTrace_three]
  ring
