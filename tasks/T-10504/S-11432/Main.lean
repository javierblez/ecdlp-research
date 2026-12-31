import Mathlib

theorem ECDLP_R1106_H1_part1 (q : ℕ) :
    2 * (q * (q - 1) / 2) = q * (q - 1) := by
  have h : q * (q - 1) % 2 = 0 := by
    have : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases this with (h₂ | h₂)
    · -- Case: q is even
      have h₃ : q * (q - 1) % 2 = 0 := by
        have h₄ : q % 2 = 0 := h₂
        have h₅ : (q * (q - 1)) % 2 = 0 := by
          simp [h₄, Nat.mul_mod, Nat.mod_mod]
        exact h₅
      exact h₃
    · -- Case: q is odd
      have h₃ : q * (q - 1) % 2 = 0 := by
        have h₄ : q % 2 = 1 := h₂
        have h₅ : (q * (q - 1)) % 2 = 0 := by
          have h₆ : (q - 1) % 2 = 0 := by
            have h₇ : q % 2 = 1 := h₄
            have h₈ : q ≥ 1 := by
              by_contra h₉
              have h₁₀ : q = 0 := by omega
              rw [h₁₀] at h₇
              norm_num at h₇
            omega
          simp [h₄, h₆, Nat.mul_mod, Nat.mod_mod]
        exact h₅
      exact h₃
  
  have h₂ : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
    have h₃ : q * (q - 1) = 2 * (q * (q - 1) / 2) := by
      have h₄ : q * (q - 1) % 2 = 0 := h
      have h₅ : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
        have h₆ := Nat.div_add_mod (q * (q - 1)) 2
        omega
      omega
    omega
  exact h₂

theorem ECDLP_R1106_H1_part2 (q r : ℕ) (hq : q ≥ 1) (h : q * (q - 1) + 2 ≥ r) :
    q * q + 2 ≥ r + q := by
  have h₁ : q * q + 2 ≥ r + q := by
    have h₂ : q * (q - 1) + 2 ≥ r := h
    have h₃ : q * (q - 1) + q = q * q := by
      have h₄ : q ≥ 1 := hq
      have h₅ : q * (q - 1) + q = q * q := by
        cases q with
        | zero => contradiction
        | succ q' =>
          simp [Nat.mul_succ, Nat.add_assoc]
          <;> ring_nf at *
          <;> omega
      exact h₅
    have h₄ : q * q + 2 ≥ r + q := by
      have h₅ : q * (q - 1) + 2 + q ≥ r + q := by
        omega
      have h₆ : q * (q - 1) + 2 + q = q * q + 2 := by
        have h₇ : q * (q - 1) + q = q * q := h₃
        omega
      omega
    exact h₄
  exact h₁

theorem ECDLP_R1106_H1_part3 (k q r : ℕ) (hk : k ≥ 1) (h : k * (q * (q - 1) + 2) ≥ 2 * r) :
    k * q * q + 2 * k ≥ 2 * r := by
  have h₃ : k * q * q + 2 * k = k * (q * (q - 1) + 2) + k * q := by
    have h₄ : q * q = q * (q - 1) + q := by
      cases q with
      | zero => simp
      | succ q' =>
        simp [Nat.mul_succ, Nat.add_assoc]
        <;> ring_nf at *
        <;> omega
    calc
      k * q * q + 2 * k = k * (q * q) + 2 * k := by ring
      _ = k * (q * (q - 1) + q) + 2 * k := by rw [h₄]
      _ = (k * (q * (q - 1)) + k * q) + 2 * k := by
        rw [mul_add]
        <;> ring_nf
      _ = k * (q * (q - 1)) + k * q + 2 * k := by ring
      _ = k * (q * (q - 1)) + 2 * k + k * q := by ring
      _ = k * (q * (q - 1)) + k * 2 + k * q := by ring
      _ = k * (q * (q - 1) + 2) + k * q := by
        have h₅ : k * (q * (q - 1) + 2) = k * (q * (q - 1)) + k * 2 := by
          rw [mul_add]
          <;> ring_nf
        rw [h₅]
        <;> ring_nf
  
  have h₄ : k * (q * (q - 1) + 2) + k * q ≥ 2 * r := by
    have h₅ : k * q ≥ 0 := by positivity
    have h₆ : k * (q * (q - 1) + 2) ≥ 2 * r := h
    omega
  
  have h₅ : k * q * q + 2 * k ≥ 2 * r := by
    calc
      k * q * q + 2 * k = k * (q * (q - 1) + 2) + k * q := by rw [h₃]
      _ ≥ 2 * r := h₄
  
  exact h₅

theorem ECDLP_R1106_H1 (q r k : ℕ) :
    (2 * (q * (q - 1) / 2) = q * (q - 1)) ∧
    (q ≥ 1 → q * (q - 1) + 2 ≥ r → q * q + 2 ≥ r + q) ∧
    (k ≥ 1 → k * (q * (q - 1) + 2) ≥ 2 * r → k * q * q + 2 * k ≥ 2 * r) := by
  refine' ⟨ECDLP_R1106_H1_part1 q, _, _⟩
  · intro hq h
    exact ECDLP_R1106_H1_part2 q r hq h
  · intro hk h
    exact ECDLP_R1106_H1_part3 k q r hk h