import Mathlib

theorem ECDLP_R1124_H2_cofactor_split (h r W_h W_r W_full : ℕ)
    (h_pos : 1 ≤ h)
    (r_le_Wr_sq : r ≤ W_r * W_r)
    (work_sum_le : W_h + W_r ≤ W_full) :
    W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full := by
  have h₁ : W_h * W_h + r ≤ W_full * W_full := by
    have h₂ : W_h + W_r ≤ W_full := work_sum_le
    have h₃ : (W_h + W_r) * (W_h + W_r) ≤ W_full * W_full := by
      exact Nat.mul_le_mul h₂ h₂
    have h₄ : W_h * W_h + W_r * W_r + 2 * (W_h * W_r) ≤ W_full * W_full := by
      have h₅ : (W_h + W_r) * (W_h + W_r) = W_h * W_h + W_r * W_r + 2 * (W_h * W_r) := by
        calc
          (W_h + W_r) * (W_h + W_r) = (W_h + W_r) * W_h + (W_h + W_r) * W_r := by
            rw [Nat.mul_add]
          _ = W_h * W_h + W_r * W_h + (W_h * W_r + W_r * W_r) := by
            simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
            <;> ring_nf at * <;> nlinarith
          _ = W_h * W_h + W_h * W_r + W_r * W_h + W_r * W_r := by
            ring_nf at * <;> nlinarith
          _ = W_h * W_h + (W_h * W_r + W_r * W_h) + W_r * W_r := by
            ring_nf at * <;> nlinarith
          _ = W_h * W_h + 2 * (W_h * W_r) + W_r * W_r := by
            have h₆ : W_h * W_r + W_r * W_h = 2 * (W_h * W_r) := by
              have h₇ : W_h * W_r = W_r * W_h := by
                rw [Nat.mul_comm]
              calc
                W_h * W_r + W_r * W_h = W_h * W_r + W_h * W_r := by rw [h₇]
                _ = 2 * (W_h * W_r) := by ring_nf at * <;> nlinarith
            rw [h₆]
            <;> ring_nf at * <;> nlinarith
          _ = W_h * W_h + W_r * W_r + 2 * (W_h * W_r) := by
            ring_nf at * <;> nlinarith
      rw [h₅] at h₃
      exact h₃
    have h₅ : r ≤ W_r * W_r := r_le_Wr_sq
    have h₆ : W_h * W_h + r ≤ W_h * W_h + W_r * W_r := by
      exact Nat.add_le_add_left h₅ _
    have h₇ : W_h * W_h + W_r * W_r ≤ W_h * W_h + W_r * W_r + 2 * (W_h * W_r) := by
      have h₈ : 0 ≤ 2 * (W_h * W_r) := by positivity
      omega
    have h₈ : W_h * W_h + r ≤ W_full * W_full := by
      calc
        W_h * W_h + r ≤ W_h * W_h + W_r * W_r := h₆
        _ ≤ W_h * W_h + W_r * W_r + 2 * (W_h * W_r) := h₇
        _ ≤ W_full * W_full := h₄
    exact h₈
  have h₂ : r ≤ W_full * W_full := by
    have h₃ : W_h + W_r ≤ W_full := work_sum_le
    have h₄ : W_r ≤ W_full := by
      have h₅ : W_h + W_r ≤ W_full := work_sum_le
      have h₆ : W_r ≤ W_h + W_r := by
        omega
      omega
    have h₅ : W_r * W_r ≤ W_full * W_full := by
      exact Nat.mul_le_mul h₄ h₄
    have h₆ : r ≤ W_r * W_r := r_le_Wr_sq
    omega
  exact ⟨h₁, h₂⟩

theorem ECDLP_R1124_H2_unfactored (h r W_gen : ℕ)
    (h_pos : 1 ≤ h)
    (hr_le_Wgen_sq : h * r ≤ W_gen * W_gen) :
    r ≤ W_gen * W_gen := by
  have h₁ : r ≤ h * r := by
    have h₂ : 1 ≤ h := h_pos
    have h₃ : r ≤ h * r := by
      nlinarith
    exact h₃
  have h₂ : h * r ≤ W_gen * W_gen := hr_le_Wgen_sq
  omega

theorem ECDLP_R1124_H2 (h r W_h W_r W_full W_gen : ℕ)
    (h_pos : 1 ≤ h)
    (r_le_Wr_sq : r ≤ W_r * W_r)
    (work_sum_le : W_h + W_r ≤ W_full)
    (hr_le_Wgen_sq : h * r ≤ W_gen * W_gen) :
    (W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full) ∧ r ≤ W_gen * W_gen := by
  have h₁ : W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full :=
    ECDLP_R1124_H2_cofactor_split h r W_h W_r W_full h_pos r_le_Wr_sq work_sum_le
  have h₂ : r ≤ W_gen * W_gen := ECDLP_R1124_H2_unfactored h r W_gen h_pos hr_le_Wgen_sq
  exact ⟨h₁, h₂⟩

def prove_H2 := ECDLP_R1124_H2
def ECDLP_R1124_H2_main := ECDLP_R1124_H2
def main := ECDLP_R1124_H2