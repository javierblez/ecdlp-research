import Mathlib

namespace ECDLP.R1016

/-- ECDLP.R1016.H2: G6-quotient interpolation degree and Paterson-Stockmeyer work floor -/
theorem H2
  (c d M r m g W_PS : ℕ)
  (h1 : 4 * d ≥ M)
  (h2 : 6 * c * M ≥ r - 1)
  (h3 : m * g ≥ d)
  (h4 : W_PS ≥ m + g)
  (hr : r > 3) :
  24 * c * d ≥ r - 1 ∧ W_PS ^ 2 ≥ 4 * d ∧ 6 * c * W_PS ^ 2 ≥ r - 1 := by
  have h5 : 24 * c * d ≥ r - 1 := by
    have h5_1 : 24 * c * d = 6 * c * (4 * d) := by ring
    have h5_2 : 6 * c * (4 * d) ≥ 6 * c * M := by
      have h5_3 : 4 * d ≥ M := h1
      exact Nat.mul_le_mul_left (6 * c) h5_3
    have h5_5 : 6 * c * M ≥ r - 1 := h2
    have h5_6 : 6 * c * (4 * d) ≥ r - 1 := by
      calc
        6 * c * (4 * d) ≥ 6 * c * M := h5_2
        _ ≥ r - 1 := h5_5
    calc
      24 * c * d = 6 * c * (4 * d) := by rw [h5_1]
      _ ≥ r - 1 := h5_6
  
  have h6 : W_PS ^ 2 ≥ 4 * d := by
    have h6_1 : W_PS ≥ m + g := h4
    -- Prove (m + g)^2 ≥ 4 * (m * g) using integer AM-GM
    have h6_2 : (m + g : ℕ) ^ 2 ≥ 4 * (m * g) := by
      have h6_3 : (0 : ℤ) ≤ ((m : ℤ) - (g : ℤ)) ^ 2 := by positivity
      have h6_4 : (4 : ℤ) * ((m * g : ℕ) : ℤ) ≤ ((m + g : ℕ) : ℤ) ^ 2 := by
        norm_cast at h6_3 ⊢
        <;>
        (try ring_nf at h6_3 ⊢) <;>
        (try nlinarith) <;>
        (try
          {
            cases' le_total m g with h h <;>
            simp_all [Nat.cast_add, Nat.cast_mul, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, Nat.cast_pow]
            <;>
            nlinarith
          })
      have h6_5 : 4 * (m * g) ≤ (m + g) ^ 2 := by
        norm_cast at h6_4 ⊢
        <;>
        (try omega) <;>
        (try nlinarith)
      omega
    have h6_3 : 4 * (m * g) ≥ 4 * d := by
      have h6_4 : m * g ≥ d := h3
      exact Nat.mul_le_mul_left 4 h6_4
    have h6_6 : W_PS ^ 2 ≥ (m + g) ^ 2 := by
      have h6_7 : W_PS ≥ m + g := h4
      calc
        W_PS ^ 2 = W_PS * W_PS := by ring
        _ ≥ (m + g) * W_PS := by
          exact Nat.mul_le_mul_right W_PS h6_7
        _ ≥ (m + g) * (m + g) := by
          exact Nat.mul_le_mul_left (m + g) h6_7
        _ = (m + g) ^ 2 := by ring
    calc
      W_PS ^ 2 ≥ (m + g) ^ 2 := h6_6
      _ ≥ 4 * (m * g) := h6_2
      _ ≥ 4 * d := h6_3
  
  have h7 : 6 * c * W_PS ^ 2 ≥ r - 1 := by
    have h7_1 : 6 * c * W_PS ^ 2 ≥ 6 * c * (4 * d) := by
      have h7_2 : W_PS ^ 2 ≥ 4 * d := h6
      exact Nat.mul_le_mul_left (6 * c) h7_2
    have h7_4 : 6 * c * (4 * d) = 24 * c * d := by ring
    have h7_5 : 24 * c * d ≥ r - 1 := h5
    calc
      6 * c * W_PS ^ 2 ≥ 6 * c * (4 * d) := h7_1
      _ = 24 * c * d := by rw [h7_4]
      _ ≥ r - 1 := h7_5
  
  exact ⟨h5, h6, h7⟩

end ECDLP.R1016