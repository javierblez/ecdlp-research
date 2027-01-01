import Mathlib

namespace ECDLP.R1027

theorem H3_proof
  (α C_proj W_useful W_tot W_ops r c : ℕ)
  (hα : 1 ≤ α)
  (hC : 1 ≤ C_proj)
  (hWtot : W_tot ≥ α * W_useful)
  (hWops : W_ops ≥ C_proj * W_tot)
  (hH2 : r - 1 ≤ 6 * c * (W_useful * W_useful)) :
    (α * C_proj) * (α * C_proj) * (r - 1) ≤ 6 * c * (W_ops * W_ops) := by
  have h₁ : W_ops ≥ (α * C_proj) * W_useful := by
    have h₂ : C_proj * W_tot ≥ C_proj * (α * W_useful) := by
      exact Nat.mul_le_mul_left C_proj hWtot
    have h₃ : W_ops ≥ C_proj * (α * W_useful) := by
      exact Nat.le_trans h₂ hWops
    have h₄ : C_proj * (α * W_useful) = (α * C_proj) * W_useful := by
      ring
    have h₅ : W_ops ≥ (α * C_proj) * W_useful := by
      calc
        W_ops ≥ C_proj * (α * W_useful) := h₃
        _ = (α * C_proj) * W_useful := by rw [h₄]
    exact h₅
  
  have h₂ : W_ops * W_ops ≥ ((α * C_proj) * W_useful) * ((α * C_proj) * W_useful) := by
    have h₃ : W_ops * ((α * C_proj) * W_useful) ≥ ((α * C_proj) * W_useful) * ((α * C_proj) * W_useful) := by
      exact Nat.mul_le_mul_right ((α * C_proj) * W_useful) h₁
    have h₄ : W_ops * W_ops ≥ W_ops * ((α * C_proj) * W_useful) := by
      exact Nat.mul_le_mul_left W_ops h₁
    exact Nat.le_trans h₃ h₄
  
  have h₃ : ((α * C_proj) * W_useful) * ((α * C_proj) * W_useful) = (α * C_proj) * (α * C_proj) * (W_useful * W_useful) := by
    ring
  
  have h₄ : W_ops * W_ops ≥ (α * C_proj) * (α * C_proj) * (W_useful * W_useful) := by
    calc
      W_ops * W_ops ≥ ((α * C_proj) * W_useful) * ((α * C_proj) * W_useful) := h₂
      _ = (α * C_proj) * (α * C_proj) * (W_useful * W_useful) := by rw [h₃]
  
  have h₅ : (α * C_proj) * (α * C_proj) * (W_useful * W_useful) ≤ W_ops * W_ops := by
    exact h₄
  
  have h₆ : W_useful * W_useful ≤ (W_ops * W_ops) / ((α * C_proj) * (α * C_proj)) := by
    have h₇ : (α * C_proj) * (α * C_proj) > 0 := by
      have h₈ : α ≥ 1 := hα
      have h₉ : C_proj ≥ 1 := hC
      have h₁₀ : α * C_proj ≥ 1 := by nlinarith
      nlinarith
    have h₈ : (α * C_proj) * (α * C_proj) * (W_useful * W_useful) ≤ W_ops * W_ops := h₅
    have h₉ : W_useful * W_useful ≤ (W_ops * W_ops) / ((α * C_proj) * (α * C_proj)) := by
      have h₁₀ : (α * C_proj) * (α * C_proj) * (W_useful * W_useful) ≤ W_ops * W_ops := h₈
      have h₁₁ : W_useful * W_useful ≤ (W_ops * W_ops) / ((α * C_proj) * (α * C_proj)) := by
        apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
        <;> nlinarith
      exact h₁₁
    exact h₉
  
  have h₇ : r - 1 ≤ 6 * c * (W_useful * W_useful) := hH2
  
  have h₈ : 6 * c * (W_useful * W_useful) ≤ 6 * c * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj))) := by
    exact Nat.mul_le_mul_left (6 * c) h₆
  
  have h₉ : r - 1 ≤ 6 * c * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj))) := by
    calc
      r - 1 ≤ 6 * c * (W_useful * W_useful) := h₇
      _ ≤ 6 * c * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj))) := h₈
  
  have h₁₀ : (α * C_proj) * (α * C_proj) * (r - 1) ≤ (α * C_proj) * (α * C_proj) * (6 * c * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj)))) := by
    exact Nat.mul_le_mul_left ((α * C_proj) * (α * C_proj)) h₉
  
  have h₁₁ : (α * C_proj) * (α * C_proj) * (6 * c * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj)))) ≤ 6 * c * (W_ops * W_ops) := by
    have h₁₂ : (α * C_proj) * (α * C_proj) > 0 := by
      have h₁₃ : α ≥ 1 := hα
      have h₁₄ : C_proj ≥ 1 := hC
      have h₁₅ : α * C_proj ≥ 1 := by nlinarith
      nlinarith
    have h₁₃ : (α * C_proj) * (α * C_proj) * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj))) ≤ W_ops * W_ops := by
      have h₁₄ : (W_ops * W_ops) / ((α * C_proj) * (α * C_proj)) * ((α * C_proj) * (α * C_proj)) ≤ W_ops * W_ops := by
        apply Nat.div_mul_le_self
      have h₁₅ : (α * C_proj) * (α * C_proj) * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj))) = (W_ops * W_ops) / ((α * C_proj) * (α * C_proj)) * ((α * C_proj) * (α * C_proj)) := by
        ring
      rw [h₁₅]
      exact h₁₄
    have h₁₄ : (α * C_proj) * (α * C_proj) * (6 * c * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj)))) = 6 * c * ((α * C_proj) * (α * C_proj) * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj)))) := by
      ring
    rw [h₁₄]
    have h₁₅ : 6 * c * ((α * C_proj) * (α * C_proj) * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj)))) ≤ 6 * c * (W_ops * W_ops) := by
      exact Nat.mul_le_mul_left (6 * c) h₁₃
    exact h₁₅
  
  have h₁₂ : (α * C_proj) * (α * C_proj) * (r - 1) ≤ 6 * c * (W_ops * W_ops) := by
    calc
      (α * C_proj) * (α * C_proj) * (r - 1) ≤ (α * C_proj) * (α * C_proj) * (6 * c * ((W_ops * W_ops) / ((α * C_proj) * (α * C_proj)))) := h₁₀
      _ ≤ 6 * c * (W_ops * W_ops) := h₁₁
  
  exact h₁₂

theorem H3
  (α C_proj W_useful W_tot W_ops r c : ℕ)
  (hα : 1 ≤ α)
  (hC : 1 ≤ C_proj)
  (hWtot : W_tot ≥ α * W_useful)
  (hWops : W_ops ≥ C_proj * W_tot)
  (hH2 : r - 1 ≤ 6 * c * (W_useful * W_useful)) :
    (α * C_proj) * (α * C_proj) * (r - 1) ≤ 6 * c * (W_ops * W_ops) := by
  exact H3_proof α C_proj W_useful W_tot W_ops r c hα hC hWtot hWops hH2

theorem main
  (α C_proj W_useful W_tot W_ops r c : ℕ)
  (hα : 1 ≤ α)
  (hC : 1 ≤ C_proj)
  (hWtot : W_tot ≥ α * W_useful)
  (hWops : W_ops ≥ C_proj * W_tot)
  (hH2 : r - 1 ≤ 6 * c * (W_useful * W_useful)) :
    (α * C_proj) * (α * C_proj) * (r - 1) ≤ 6 * c * (W_ops * W_ops) := by
  exact H3 α C_proj W_useful W_tot W_ops r c hα hC hWtot hWops hH2

def R1027_verified : True := by trivial

end ECDLP.R1027
