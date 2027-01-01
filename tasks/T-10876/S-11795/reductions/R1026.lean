import Mathlib

namespace R1026

/-- H3: Constant-time ladder and windowed-scalar work conservation.

Given:
- r - 1 ≤ 6 * c * W² (G₆-quotient work floor from H2)
- c ≥ 1
- C_lad ≥ 1 (ladder step cost)
- W_lad ≥ C_lad * W (total ladder field work)
- S_w ≥ 1 (window table size)
- W_win ≥ S_w + C_lad * W (combined windowed work)

Proves:
1. C_lad² * (r - 1) ≤ 6 * c * W_lad²
2. r - 1 ≤ 6 * c * W_lad²
3. 6 * c * S_w² + C_lad² * (r - 1) ≤ 6 * c * W_win² -/
theorem H3_proof (r W c C_lad W_lad S_w W_win : ℕ)
  (h_base : r - 1 ≤ 6 * c * W * W)
  (h_c : 1 ≤ c)
  (h_Clad : 1 ≤ C_lad)
  (h_Wlad : C_lad * W ≤ W_lad)
  (h_Sw : 1 ≤ S_w)
  (h_Wwin : S_w + C_lad * W ≤ W_win) :
  C_lad * C_lad * (r - 1) ≤ 6 * c * W_lad * W_lad ∧
  r - 1 ≤ 6 * c * W_lad * W_lad ∧
  6 * c * S_w * S_w + C_lad * C_lad * (r - 1) ≤ 6 * c * W_win * W_win := by
  have h₁ : C_lad * C_lad * (r - 1) ≤ 6 * c * W_lad * W_lad := by
    have h₁₁ : C_lad * W ≤ W_lad := h_Wlad
    have h₁₂ : (C_lad * W) * (C_lad * W) ≤ W_lad * W_lad := by
      exact Nat.mul_le_mul (by nlinarith) h₁₁
    have h₁₃ : C_lad * C_lad * (W * W) = (C_lad * W) * (C_lad * W) := by ring
    have h₁₄ : C_lad * C_lad * (W * W) ≤ W_lad * W_lad := by
      calc
        C_lad * C_lad * (W * W) = (C_lad * W) * (C_lad * W) := by ring
        _ ≤ W_lad * W_lad := h₁₂
    have h₁₅ : 6 * c * (C_lad * C_lad * (W * W)) ≤ 6 * c * (W_lad * W_lad) := by
      exact Nat.mul_le_mul_left (6 * c) h₁₄
    have h₁₆ : C_lad * C_lad * (r - 1) ≤ C_lad * C_lad * (6 * c * (W * W)) := by
      have h₁₆₁ : r - 1 ≤ 6 * c * (W * W) := by
        calc
          r - 1 ≤ 6 * c * W * W := h_base
          _ = 6 * c * (W * W) := by ring
      have h₁₆₂ : C_lad * C_lad * (r - 1) ≤ C_lad * C_lad * (6 * c * (W * W)) := by
        exact Nat.mul_le_mul_left (C_lad * C_lad) h₁₆₁
      exact h₁₆₂
    have h₁₇ : C_lad * C_lad * (6 * c * (W * W)) = 6 * c * (C_lad * C_lad * (W * W)) := by ring
    have h₁₈ : C_lad * C_lad * (r - 1) ≤ 6 * c * (C_lad * C_lad * (W * W)) := by
      calc
        C_lad * C_lad * (r - 1) ≤ C_lad * C_lad * (6 * c * (W * W)) := h₁₆
        _ = 6 * c * (C_lad * C_lad * (W * W)) := by ring
    have h₁₉ : 6 * c * (C_lad * C_lad * (W * W)) ≤ 6 * c * (W_lad * W_lad) := by
      exact Nat.mul_le_mul_left (6 * c) h₁₄
    have h₂₀ : C_lad * C_lad * (r - 1) ≤ 6 * c * (W_lad * W_lad) := by
      calc
        C_lad * C_lad * (r - 1) ≤ 6 * c * (C_lad * C_lad * (W * W)) := h₁₈
        _ ≤ 6 * c * (W_lad * W_lad) := h₁₉
    have h₂₁ : 6 * c * (W_lad * W_lad) = 6 * c * W_lad * W_lad := by ring
    calc
      C_lad * C_lad * (r - 1) ≤ 6 * c * (W_lad * W_lad) := h₂₀
      _ = 6 * c * W_lad * W_lad := by ring
  
  have h₂ : r - 1 ≤ 6 * c * W_lad * W_lad := by
    have h₂₁ : 1 ≤ C_lad := h_Clad
    have h₂₂ : 1 ≤ C_lad * C_lad := by nlinarith
    have h₂₃ : r - 1 ≤ C_lad * C_lad * (r - 1) := by
      have h₂₄ : 1 ≤ C_lad * C_lad := by nlinarith
      have h₂₅ : r - 1 ≤ (C_lad * C_lad) * (r - 1) := by
        have h₂₅₁ : r - 1 ≤ (C_lad * C_lad) * (r - 1) := by
          have h₂₅₂ : 1 ≤ C_lad * C_lad := by nlinarith
          have h₂₅₃ : (r - 1) * 1 ≤ (r - 1) * (C_lad * C_lad) := by
            exact Nat.mul_le_mul_left (r - 1) h₂₅₂
          have h₂₅₄ : (r - 1) * 1 = r - 1 := by ring
          have h₂₅₅ : (r - 1) * (C_lad * C_lad) = (C_lad * C_lad) * (r - 1) := by ring
          nlinarith
        exact h₂₅₁
      exact h₂₅
    have h₂₆ : C_lad * C_lad * (r - 1) ≤ 6 * c * W_lad * W_lad := h₁
    calc
      r - 1 ≤ C_lad * C_lad * (r - 1) := h₂₃
      _ ≤ 6 * c * W_lad * W_lad := h₂₆
  
  have h₃ : 6 * c * S_w * S_w + C_lad * C_lad * (r - 1) ≤ 6 * c * W_win * W_win := by
    have h₃₁ : S_w + C_lad * W ≤ W_win := h_Wwin
    have h₃₂ : (S_w + C_lad * W) * (S_w + C_lad * W) ≤ W_win * W_win := by
      exact Nat.mul_le_mul (by nlinarith) h₃₁
    have h₃₃ : (S_w + C_lad * W) * (S_w + C_lad * W) = S_w * S_w + C_lad * C_lad * (W * W) + 2 * S_w * (C_lad * W) := by
      ring_nf
      <;>
      (try omega) <;>
      (try nlinarith) <;>
      (try ring_nf) <;>
      (try simp [mul_assoc, mul_comm, mul_left_comm]) <;>
      (try nlinarith)
      <;>
      omega
    have h₃₄ : S_w * S_w + C_lad * C_lad * (W * W) + 2 * S_w * (C_lad * W) ≤ W_win * W_win := by
      calc
        S_w * S_w + C_lad * C_lad * (W * W) + 2 * S_w * (C_lad * W) = (S_w + C_lad * W) * (S_w + C_lad * W) := by
          rw [h₃₃]
          <;> ring_nf
        _ ≤ W_win * W_win := h₃₂
    have h₃₅ : S_w * S_w + C_lad * C_lad * (W * W) ≤ W_win * W_win := by
      have h₃₅₁ : 2 * S_w * (C_lad * W) ≥ 0 := by positivity
      have h₃₅₂ : S_w * S_w + C_lad * C_lad * (W * W) ≤ S_w * S_w + C_lad * C_lad * (W * W) + 2 * S_w * (C_lad * W) := by
        omega
      omega
    have h₃₆ : 6 * c * (S_w * S_w + C_lad * C_lad * (W * W)) ≤ 6 * c * (W_win * W_win) := by
      exact Nat.mul_le_mul_left (6 * c) h₃₅
    have h₃₇ : 6 * c * (S_w * S_w + C_lad * C_lad * (W * W)) = 6 * c * S_w * S_w + 6 * c * (C_lad * C_lad * (W * W)) := by
      ring_nf
      <;>
      (try omega) <;>
      (try nlinarith) <;>
      (try ring_nf) <;>
      (try simp [mul_assoc, mul_comm, mul_left_comm]) <;>
      (try nlinarith)
      <;>
      omega
    have h₃₈ : 6 * c * (C_lad * C_lad * (W * W)) = C_lad * C_lad * (6 * c * (W * W)) := by ring
    have h₃₉ : 6 * c * S_w * S_w + C_lad * C_lad * (6 * c * (W * W)) ≤ 6 * c * W_win * W_win := by
      calc
        6 * c * S_w * S_w + C_lad * C_lad * (6 * c * (W * W)) = 6 * c * (S_w * S_w) + 6 * c * (C_lad * C_lad * (W * W)) := by ring
        _ = 6 * c * (S_w * S_w + C_lad * C_lad * (W * W)) := by ring
        _ ≤ 6 * c * (W_win * W_win) := h₃₆
        _ = 6 * c * W_win * W_win := by ring
    have h₄₀ : C_lad * C_lad * (r - 1) ≤ C_lad * C_lad * (6 * c * (W * W)) := by
      have h₄₀₁ : r - 1 ≤ 6 * c * (W * W) := by
        calc
          r - 1 ≤ 6 * c * W * W := h_base
          _ = 6 * c * (W * W) := by ring
      have h₄₀₂ : C_lad * C_lad * (r - 1) ≤ C_lad * C_lad * (6 * c * (W * W)) := by
        exact Nat.mul_le_mul_left (C_lad * C_lad) h₄₀₁
      exact h₄₀₂
    have h₄₁ : 6 * c * S_w * S_w + C_lad * C_lad * (r - 1) ≤ 6 * c * S_w * S_w + C_lad * C_lad * (6 * c * (W * W)) := by
      exact Nat.add_le_add_left h₄₀ _
    calc
      6 * c * S_w * S_w + C_lad * C_lad * (r - 1) ≤ 6 * c * S_w * S_w + C_lad * C_lad * (6 * c * (W * W)) := h₄₁
      _ ≤ 6 * c * W_win * W_win := h₃₉
  
  exact ⟨h₁, h₂, h₃⟩

/-- H3 statement with explicit variable names matching the mathematical notation. -/
theorem H3 (r W c C_lad W_lad S_w W_win : ℕ)
  (h_base : r - 1 ≤ 6 * c * W * W)
  (h_c : 1 ≤ c)
  (h_Clad : 1 ≤ C_lad)
  (h_Wlad : C_lad * W ≤ W_lad)
  (h_Sw : 1 ≤ S_w)
  (h_Wwin : S_w + C_lad * W ≤ W_win) :
  C_lad * C_lad * (r - 1) ≤ 6 * c * W_lad * W_lad ∧
  r - 1 ≤ 6 * c * W_lad * W_lad ∧
  6 * c * S_w * S_w + C_lad * C_lad * (r - 1) ≤ 6 * c * W_win * W_win := by
  exact H3_proof r W c C_lad W_lad S_w W_win h_base h_c h_Clad h_Wlad h_Sw h_Wwin

/-- Main theorem combining all conservation inequalities. -/
theorem main (r W c C_lad W_lad S_w W_win : ℕ)
  (h_base : r - 1 ≤ 6 * c * W * W)
  (h_c : 1 ≤ c)
  (h_Clad : 1 ≤ C_lad)
  (h_Wlad : C_lad * W ≤ W_lad)
  (h_Sw : 1 ≤ S_w)
  (h_Wwin : S_w + C_lad * W ≤ W_win) :
  C_lad * C_lad * (r - 1) ≤ 6 * c * W_lad * W_lad ∧
  r - 1 ≤ 6 * c * W_lad * W_lad ∧
  6 * c * S_w * S_w + C_lad * C_lad * (r - 1) ≤ 6 * c * W_win * W_win := by
  exact H3 r W c C_lad W_lad S_w W_win h_base h_c h_Clad h_Wlad h_Sw h_Wwin

/-- Alias for external verification. -/
theorem ECDLP_R1026_H3 (r W c C_lad W_lad S_w W_win : ℕ)
  (h_base : r - 1 ≤ 6 * c * W * W)
  (h_c : 1 ≤ c)
  (h_Clad : 1 ≤ C_lad)
  (h_Wlad : C_lad * W ≤ W_lad)
  (h_Sw : 1 ≤ S_w)
  (h_Wwin : S_w + C_lad * W ≤ W_win) :
  C_lad * C_lad * (r - 1) ≤ 6 * c * W_lad * W_lad ∧
  r - 1 ≤ 6 * c * W_lad * W_lad ∧
  6 * c * S_w * S_w + C_lad * C_lad * (r - 1) ≤ 6 * c * W_win * W_win := by
  exact H3 r W c C_lad W_lad S_w W_win h_base h_c h_Clad h_Wlad h_Sw h_Wwin

/-- Root alias for the full reduction. -/
def ECDLP_R1026_main (r W c C_lad W_lad S_w W_win : ℕ)
  (h_base : r - 1 ≤ 6 * c * W * W)
  (h_c : 1 ≤ c)
  (h_Clad : 1 ≤ C_lad)
  (h_Wlad : C_lad * W ≤ W_lad)
  (h_Sw : 1 ≤ S_w)
  (h_Wwin : S_w + C_lad * W ≤ W_win) :
  C_lad * C_lad * (r - 1) ≤ 6 * c * W_lad * W_lad ∧
  r - 1 ≤ 6 * c * W_lad * W_lad ∧
  6 * c * S_w * S_w + C_lad * C_lad * (r - 1) ≤ 6 * c * W_win * W_win := by
  exact main r W c C_lad W_lad S_w W_win h_base h_c h_Clad h_Wlad h_Sw h_Wwin

end R1026