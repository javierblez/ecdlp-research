import Mathlib

/-- Prove Teske $s$-adding walk conservation (`ECDLP.R1109.H3`):
For a Teske $s$-adding walk ($s \ge 1$) with precomputation cost $W_{\text{pre}} \ge s$ and online walk cost $W_{\text{walk}}$ obeying $W_{\text{walk}}^2 \ge r$, total work $W_{\text{tot}} = W_{\text{pre}} + W_{\text{walk}}$ satisfies $W_{\text{tot}}^2 \ge s^2 + r$, and over $t \ge 1$ restarts caused by degenerate non-invertible collisions ($b_i \equiv b_j \pmod r$), total work $W_{\text{restart}} = t W_{\text{walk}}$ satisfies $W_{\text{restart}}^2 \ge t^2 r \ge r$. -/

theorem H3_precomputation_bound (s W_pre W_walk r : ℕ) (hs : s ≥ 1) (hW_pre : W_pre ≥ s) (hW_walk_sq : W_walk * W_walk ≥ r) :
    (W_pre + W_walk) * (W_pre + W_walk) ≥ s * s + r := by
  have h₁ : (W_pre + W_walk) * (W_pre + W_walk) = W_pre * W_pre + 2 * W_pre * W_walk + W_walk * W_walk := by
    ring_nf
    <;> simp [mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc]
    <;> ring_nf
  
  rw [h₁]
  have h₂ : W_pre * W_pre ≥ s * s := by
    have h₃ : W_pre ≥ s := hW_pre
    have h₄ : W_pre * W_pre ≥ s * s := by
      nlinarith
    exact h₄
  
  have h₃ : 2 * W_pre * W_walk ≥ 0 := by positivity
  
  have h₄ : W_walk * W_walk ≥ r := hW_walk_sq
  
  have h₅ : W_pre * W_pre + 2 * W_pre * W_walk + W_walk * W_walk ≥ s * s + r := by
    have h₆ : W_pre * W_pre + 2 * W_pre * W_walk + W_walk * W_walk ≥ W_pre * W_pre + W_walk * W_walk := by
      have h₇ : 2 * W_pre * W_walk ≥ 0 := by positivity
      have h₈ : W_pre * W_pre + 2 * W_pre * W_walk + W_walk * W_walk = W_pre * W_pre + W_walk * W_walk + 2 * W_pre * W_walk := by ring_nf
      rw [h₈]
      <;>
      (try omega) <;>
      (try nlinarith) <;>
      (try
        {
          have h₉ : W_pre * W_pre + W_walk * W_walk + 2 * W_pre * W_walk ≥ W_pre * W_pre + W_walk * W_walk := by
            omega
          omega
        })
    have h₉ : W_pre * W_pre + W_walk * W_walk ≥ s * s + r := by
      have h₁₀ : W_pre * W_pre ≥ s * s := h₂
      have h₁₁ : W_walk * W_walk ≥ r := h₄
      have h₁₂ : W_pre * W_pre + W_walk * W_walk ≥ s * s + r := by
        calc
          W_pre * W_pre + W_walk * W_walk ≥ s * s + W_walk * W_walk := by
            exact Nat.add_le_add_right h₁₀ _
          _ ≥ s * s + r := by
            exact Nat.add_le_add_left h₁₁ _
      exact h₁₂
    have h₁₀ : W_pre * W_pre + 2 * W_pre * W_walk + W_walk * W_walk ≥ s * s + r := by
      calc
        W_pre * W_pre + 2 * W_pre * W_walk + W_walk * W_walk ≥ W_pre * W_pre + W_walk * W_walk := h₆
        _ ≥ s * s + r := h₉
    exact h₁₀
  
  exact h₅

theorem H3_restart_bound (t W_walk r : ℕ) (ht : t ≥ 1) (hW_walk_sq : W_walk * W_walk ≥ r) :
    (t * W_walk) * (t * W_walk) ≥ t * t * r ∧ t * t * r ≥ r := by
  have h₁ : (t * W_walk) * (t * W_walk) = t * t * (W_walk * W_walk) := by
    ring_nf
    <;> simp [mul_assoc, mul_comm, mul_left_comm]
    <;> ring_nf
  
  have h₂ : (t * W_walk) * (t * W_walk) ≥ t * t * r := by
    rw [h₁]
    have h₃ : W_walk * W_walk ≥ r := hW_walk_sq
    have h₄ : t * t * (W_walk * W_walk) ≥ t * t * r := by
      exact Nat.mul_le_mul_left (t * t) h₃
    exact h₄
  
  have h₃ : t * t * r ≥ r := by
    have h₄ : t ≥ 1 := ht
    have h₅ : t * t ≥ 1 := by
      nlinarith
    have h₆ : t * t * r ≥ 1 * r := by
      have h₇ : t * t ≥ 1 := h₅
      have h₈ : t * t * r = r * (t * t) := by ring
      have h₉ : 1 * r = r * 1 := by ring
      have h₁₀ : r * (t * t) ≥ r * 1 := by
        exact Nat.mul_le_mul_left r h₇
      calc
        t * t * r = r * (t * t) := by ring
        _ ≥ r * 1 := h₁₀
        _ = 1 * r := by ring
    have h₇ : 1 * r = r := by ring
    have h₈ : t * t * r ≥ r := by
      calc
        t * t * r ≥ 1 * r := h₆
        _ = r := by ring
    exact h₈
  
  exact ⟨h₂, h₃⟩

theorem ECDLP_R1109_H3 (s W_pre W_walk r t : ℕ) (hs : s ≥ 1) (hW_pre : W_pre ≥ s) (hW_walk_sq : W_walk * W_walk ≥ r) (ht : t ≥ 1) :
    (W_pre + W_walk) * (W_pre + W_walk) ≥ s * s + r ∧ (t * W_walk) * (t * W_walk) ≥ t * t * r ∧ t * t * r ≥ r := by
  have h₁ : (W_pre + W_walk) * (W_pre + W_walk) ≥ s * s + r := H3_precomputation_bound s W_pre W_walk r hs hW_pre hW_walk_sq
  have h₂ : (t * W_walk) * (t * W_walk) ≥ t * t * r ∧ t * t * r ≥ r := H3_restart_bound t W_walk r ht hW_walk_sq
  exact ⟨h₁, h₂.1, h₂.2⟩