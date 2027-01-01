import Mathlib

namespace ECDLP.R1128

/-- Hypothesis H1: Floyd/Brent cycle-detection work conservation.

Parameters:
- `r`: prime order of the subgroup (r ≥ 1)
- `tail`: tail length λ of the pseudo-random walk
- `cyc`: cycle length μ of the pseudo-random walk
- `W_Floyd`: Floyd's tortoise-and-hare work estimate
- `W_Brent`: Brent's power-of-two work estimate

Assumptions:
- `h_birthday`: Birthday collision floor: r ≤ (tail + cyc)²
- `h_floyd`: Floyd detector bound: 3 * (tail + cyc) ≤ W_Floyd
- `h_brent`: Brent detector bound: tail + cyc ≤ W_Brent

Conclusions:
- `goal_floyd_9`: 9 * r ≤ W_Floyd² (Floyd's 3× overhead squared)
- `goal_floyd_1`: r ≤ W_Floyd² (trivial corollary)
- `goal_brent`: r ≤ W_Brent² (Brent's 1× overhead squared) -/
theorem H1
  (r tail cyc W_Floyd W_Brent : ℕ)
  (h_birthday : r ≤ (tail + cyc) ^ 2)
  (h_floyd : 3 * (tail + cyc) ≤ W_Floyd)
  (h_brent : tail + cyc ≤ W_Brent) :
  9 * r ≤ W_Floyd ^ 2 ∧ r ≤ W_Floyd ^ 2 ∧ r ≤ W_Brent ^ 2 := by
  have h_floyd_9 : 9 * r ≤ W_Floyd ^ 2 := by
    have h₁ : r ≤ (tail + cyc) ^ 2 := h_birthday
    have h₂ : 3 * (tail + cyc) ≤ W_Floyd := h_floyd
    have h₃ : (tail + cyc) ^ 2 * 9 ≤ W_Floyd ^ 2 := by
      have h₄ : 3 * (tail + cyc) ≤ W_Floyd := h₂
      have h₅ : (3 * (tail + cyc)) ^ 2 ≤ W_Floyd ^ 2 := by
        -- Prove (3 * (tail + cyc))^2 ≤ W_Floyd^2 using monotonicity of squaring
        have h₆ : 3 * (tail + cyc) ≤ W_Floyd := h₄
        have h₇ : (3 * (tail + cyc)) * (3 * (tail + cyc)) ≤ W_Floyd * W_Floyd := by
          calc
            (3 * (tail + cyc)) * (3 * (tail + cyc)) ≤ W_Floyd * (3 * (tail + cyc)) := by
              exact Nat.mul_le_mul_right (3 * (tail + cyc)) h₆
            _ ≤ W_Floyd * W_Floyd := by
              exact Nat.mul_le_mul_left W_Floyd h₆
        calc
          (3 * (tail + cyc)) ^ 2 = (3 * (tail + cyc)) * (3 * (tail + cyc)) := by ring
          _ ≤ W_Floyd * W_Floyd := h₇
          _ = W_Floyd ^ 2 := by ring
      have h₆ : (3 * (tail + cyc)) ^ 2 = 9 * (tail + cyc) ^ 2 := by
        ring
      rw [h₆] at h₅
      <;> ring_nf at h₅ ⊢ <;> nlinarith
    have h₄ : 9 * r ≤ 9 * (tail + cyc) ^ 2 := by
      have h₅ : r ≤ (tail + cyc) ^ 2 := h₁
      nlinarith
    nlinarith
  
  have h_floyd_1 : r ≤ W_Floyd ^ 2 := by
    have h₁ : 9 * r ≤ W_Floyd ^ 2 := h_floyd_9
    have h₂ : r ≤ W_Floyd ^ 2 := by
      by_contra h
      have h₃ : W_Floyd ^ 2 < r := by omega
      have h₄ : 9 * r ≤ W_Floyd ^ 2 := h_floyd_9
      have h₅ : r ≥ 1 := by
        by_contra h₆
        have h₇ : r = 0 := by omega
        simp [h₇] at h_birthday h_floyd h_brent h_floyd_9 ⊢
        <;> nlinarith
      have h₆ : 9 * r > W_Floyd ^ 2 := by
        have h₇ : 9 * r ≥ 9 := by nlinarith
        have h₈ : W_Floyd ^ 2 < r := h₃
        nlinarith
      omega
    exact h₂
  
  have h_brent : r ≤ W_Brent ^ 2 := by
    have h₁ : r ≤ (tail + cyc) ^ 2 := h_birthday
    have h₂ : tail + cyc ≤ W_Brent := h_brent
    have h₃ : (tail + cyc) ^ 2 ≤ W_Brent ^ 2 := by
      have h₄ : tail + cyc ≤ W_Brent := h₂
      calc
        (tail + cyc) ^ 2 = (tail + cyc) * (tail + cyc) := by ring
        _ ≤ W_Brent * (tail + cyc) := by
          exact Nat.mul_le_mul_right (tail + cyc) h₄
        _ ≤ W_Brent * W_Brent := by
          exact Nat.mul_le_mul_left W_Brent h₄
        _ = W_Brent ^ 2 := by ring
    calc
      r ≤ (tail + cyc) ^ 2 := h₁
      _ ≤ W_Brent ^ 2 := h₃
  
  exact ⟨h_floyd_9, h_floyd_1, h_brent⟩

theorem main : True := by trivial

end ECDLP.R1128