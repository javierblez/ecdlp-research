import Mathlib

namespace ECDLP.R1124

/-- H2: Full-Group $E(\mathbb{F}_p)$ Cofactor-Clearing Conservation

Given:
- $h \ge 1$ (cofactor)
- $r$ is the prime order of the subgroup $\langle P \rangle$
- $N = h \cdot r$ is the full group order
- For cofactor-split: $r \le W_r^2$ and $W_h + W_r \le W_{\text{full}}$
- For unfactored: $h \cdot r \le W_{\text{gen}}^2$

Proves:
1. Cofactor-split conservation: $W_h^2 + r \le W_{\text{full}}^2$ and $r \le W_{\text{full}}^2$
2. Unfactored full-group conservation: $h \cdot r \le W_{\text{gen}}^2 \implies r \le W_{\text{gen}}^2$ -/

/-- AM-GM inequality for natural numbers: $2ab \le a^2 + b^2$ -/
theorem amgm_sq (a b : ℕ) : 2 * a * b ≤ a * a + b * b := by
  have h₁ : a ≤ b ∨ b ≤ a := by omega
  cases h₁ with
  | inl h₁ =>
    have h₂ : b * b + a * a ≥ 2 * a * b := by
      cases' le_iff_exists_add.mp h₁ with c hc
      simp [hc, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      <;> ring_nf at * <;> nlinarith
    have h₃ : 2 * a * b ≤ a * a + b * b := by
      have h₄ : a * a + b * b = b * b + a * a := by ring
      omega
    exact h₃
  | inr h₁ =>
    have h₂ : a * a + b * b ≥ 2 * a * b := by
      cases' le_iff_exists_add.mp h₁ with c hc
      simp [hc, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      <;> ring_nf at * <;> nlinarith
    omega

/-- Square expansion: $(a + b)^2 = a^2 + 2ab + b^2 \ge a^2 + b^2$ -/
theorem sq_add_ge_sq_add (a b : ℕ) : (a + b) * (a + b) ≥ a * a + b * b := by
  have h : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by ring
  rw [h]
  have h₁ : 2 * a * b ≥ 0 := by positivity
  omega

/-- Cofactor-split conservation: $W_h^2 + r \le W_{\text{full}}^2$ and $r \le W_{\text{full}}^2$ -/
theorem H2_cofactor_split (h W_h W_r W_full r : ℕ)
  (h_h : 1 ≤ h)
  (h_r_le_Wr_sq : r ≤ W_r * W_r)
  (h_sum_le_Wfull : W_h + W_r ≤ W_full) :
  W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full := by
  have h₁ : W_h * W_h + r ≤ W_full * W_full := by
    have h₂ : W_h + W_r ≤ W_full := h_sum_le_Wfull
    have h₃ : (W_h + W_r) * (W_h + W_r) ≤ W_full * W_full := by
      exact Nat.mul_le_mul (by nlinarith) h₂
    have h₄ : (W_h + W_r) * (W_h + W_r) = W_h * W_h + 2 * W_h * W_r + W_r * W_r := by ring
    have h₅ : W_h * W_h + 2 * W_h * W_r + W_r * W_r ≤ W_full * W_full := by
      calc
        W_h * W_h + 2 * W_h * W_r + W_r * W_r = (W_h + W_r) * (W_h + W_r) := by rw [h₄] <;> ring
        _ ≤ W_full * W_full := h₃
    have h₆ : W_h * W_h + W_r * W_r ≤ W_h * W_h + 2 * W_h * W_r + W_r * W_r := by
      have h₇ : 2 * W_h * W_r ≥ 0 := by positivity
      omega
    have h₇ : r ≤ W_r * W_r := h_r_le_Wr_sq
    have h₈ : W_h * W_h + r ≤ W_h * W_h + W_r * W_r := by
      exact Nat.add_le_add_left h₇ _
    have h₉ : W_h * W_h + r ≤ W_full * W_full := by
      calc
        W_h * W_h + r ≤ W_h * W_h + W_r * W_r := h₈
        _ ≤ W_h * W_h + 2 * W_h * W_r + W_r * W_r := h₆
        _ ≤ W_full * W_full := h₅
    exact h₉
  
  have h₂ : r ≤ W_full * W_full := by
    have h₃ : W_h * W_h + r ≤ W_full * W_full := h₁
    have h₄ : r ≤ W_h * W_h + r := by
      have h₅ : 0 ≤ W_h * W_h := by positivity
      omega
    have h₅ : r ≤ W_full * W_full := by
      calc
        r ≤ W_h * W_h + r := h₄
        _ ≤ W_full * W_full := h₃
    exact h₅
  
  exact ⟨h₁, h₂⟩

/-- Unfactored full-group conservation: $h \cdot r \le W_{\text{gen}}^2 \implies r \le W_{\text{gen}}^2$ -/
theorem H2_unfactored (h r W_gen : ℕ)
  (h_h : 1 ≤ h)
  (h_hr_le_Wgen_sq : h * r ≤ W_gen * W_gen) :
  r ≤ W_gen * W_gen := by
  have h₁ : 1 ≤ h := h_h
  have h₂ : h * r ≤ W_gen * W_gen := h_hr_le_Wgen_sq
  have h₃ : r ≤ h * r := by
    have h₄ : r * 1 ≤ r * h := by
      exact Nat.mul_le_mul_left r h₁
    have h₅ : r * 1 = r := by ring
    have h₆ : r * h = h * r := by ring
    rw [h₅] at h₄
    rw [h₆] at h₄
    exact h₄
  have h₄ : r ≤ W_gen * W_gen := by
    calc
      r ≤ h * r := h₃
      _ ≤ W_gen * W_gen := h₂
  exact h₄

/-- Main H2 theorem combining both conservation results -/
theorem H2 (h W_h W_r W_full r W_gen : ℕ)
  (h_h : 1 ≤ h)
  (h_r_le_Wr_sq : r ≤ W_r * W_r)
  (h_sum_le_Wfull : W_h + W_r ≤ W_full)
  (h_hr_le_Wgen_sq : h * r ≤ W_gen * W_gen) :
  W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full ∧ r ≤ W_gen * W_gen := by
  have h₁ : W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full :=
    H2_cofactor_split h W_h W_r W_full r h_h h_r_le_Wr_sq h_sum_le_Wfull
  have h₂ : r ≤ W_gen * W_gen :=
    H2_unfactored h r W_gen h_h h_hr_le_Wgen_sq
  exact ⟨h₁.1, h₁.2, h₂⟩

/-- Alias for external verification -/
theorem ECDLP_R1124_H2 (h W_h W_r W_full r W_gen : ℕ)
  (h_h : 1 ≤ h)
  (h_r_le_Wr_sq : r ≤ W_r * W_r)
  (h_sum_le_Wfull : W_h + W_r ≤ W_full)
  (h_hr_le_Wgen_sq : h * r ≤ W_gen * W_gen) :
  W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full ∧ r ≤ W_gen * W_gen := by
  exact H2 h W_h W_r W_full r W_gen h_h h_r_le_Wr_sq h_sum_le_Wfull h_hr_le_Wgen_sq

/-- Main theorem combining all conservation inequalities -/
theorem main (h W_h W_r W_full r W_gen : ℕ)
  (h_h : 1 ≤ h)
  (h_r_le_Wr_sq : r ≤ W_r * W_r)
  (h_sum_le_Wfull : W_h + W_r ≤ W_full)
  (h_hr_le_Wgen_sq : h * r ≤ W_gen * W_gen) :
  W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full ∧ r ≤ W_gen * W_gen := by
  exact H2 h W_h W_r W_full r W_gen h_h h_r_le_Wr_sq h_sum_le_Wfull h_hr_le_Wgen_sq

/-- Root alias for the full reduction -/
def ECDLP_R1124_main (h W_h W_r W_full r W_gen : ℕ)
  (h_h : 1 ≤ h)
  (h_r_le_Wr_sq : r ≤ W_r * W_r)
  (h_sum_le_Wfull : W_h + W_r ≤ W_full)
  (h_hr_le_Wgen_sq : h * r ≤ W_gen * W_gen) :
  W_h * W_h + r ≤ W_full * W_full ∧ r ≤ W_full * W_full ∧ r ≤ W_gen * W_gen := by
  exact H2 h W_h W_r W_full r W_gen h_h h_r_le_Wr_sq h_sum_le_Wfull h_hr_le_Wgen_sq

end ECDLP.R1124