import Mathlib

theorem norm_trace_identity (a c : ℤ) :
    4 * (a ^ 2 - a * c + c ^ 2) = (2 * a - c) ^ 2 + 3 * c ^ 2 := by
  ring_nf
  <;>
  (try norm_num) <;>
  (try linarith)

theorem three_orbit_trace_cancellation (a c : ℤ) :
    (2 * a - c) + (-a - c) + (-a + 2 * c) = 0 := by
  ring_nf
  <;>
  (try norm_num) <;>
  (try linarith)

theorem hasse_bound_from_norm_trace (a c : ℤ) :
    4 * (a ^ 2 - a * c + c ^ 2) - (2 * a - c) ^ 2 = 3 * c ^ 2 := by
  have h₁ : 4 * (a ^ 2 - a * c + c ^ 2) = (2 * a - c) ^ 2 + 3 * c ^ 2 := by
    rw [norm_trace_identity]
  linarith

theorem hasse_bound_t_sq_le_4p (a c : ℤ) :
    (2 * a - c) ^ 2 ≤ 4 * (a ^ 2 - a * c + c ^ 2) := by
  have h₁ : 4 * (a ^ 2 - a * c + c ^ 2) - (2 * a - c) ^ 2 = 3 * c ^ 2 := by
    rw [hasse_bound_from_norm_trace]
  have h₂ : 3 * c ^ 2 ≥ 0 := by
    nlinarith [sq_nonneg c]
  nlinarith

theorem cm_discriminant_condition (a c : ℤ) :
    ∃ (k : ℤ), 4 * (a ^ 2 - a * c + c ^ 2) - (2 * a - c) ^ 2 = 3 * k ^ 2 := by
  refine' ⟨c, _⟩
  rw [hasse_bound_from_norm_trace]
  <;> ring_nf
  <;> nlinarith

theorem ECDLP_R1007_H1 (a c : ℤ) :
    4 * (a ^ 2 - a * c + c ^ 2) = (2 * a - c) ^ 2 + 3 * c ^ 2 ∧
    (2 * a - c) + (-a - c) + (-a + 2 * c) = 0 := by
  constructor
  · exact norm_trace_identity a c
  · exact three_orbit_trace_cancellation a c
