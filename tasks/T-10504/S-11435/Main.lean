import Mathlib

-- Part 1: 2 * floor(q(q-1)/2) = q(q-1), i.e. q(q-1) is even.
theorem ECDLP_R1106_H1_part1 (q : ℕ) :
    2 * (q * (q - 1) / 2) = q * (q - 1) := by
  have h : q * (q - 1) % 2 = 0 := by
    have : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases this with (h₂ | h₂)
    · have h₄ : q % 2 = 0 := h₂
      simp [h₄, Nat.mul_mod]
    · have h₄ : q % 2 = 1 := h₂
      have h₆ : (q - 1) % 2 = 0 := by
        have h₇ : q % 2 = 1 := h₄
        have h₈ : q ≥ 1 := by
          by_contra h₉
          have h₁₀ : q = 0 := by omega
          rw [h₁₀] at h₇
          norm_num at h₇
        omega
      simp [h₄, h₆, Nat.mul_mod]
  have h₂ : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
    have h₃ : q * (q - 1) = 2 * (q * (q - 1) / 2) := by
      have h₄ : q * (q - 1) % 2 = 0 := h
      have h₅ : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
        have h₆ := Nat.div_add_mod (q * (q - 1)) 2
        omega
      omega
    omega
  exact h₂

-- Part 2: q ≥ 1 and q(q-1)+2 ≥ r imply q²+2 ≥ r+q.
theorem ECDLP_R1106_H1_part2 (q r : ℕ) (hq : q ≥ 1) (h : q * (q - 1) + 2 ≥ r) :
    q * q + 2 ≥ r + q := by
  have h₃ : q * (q - 1) + q = q * q := by
    cases q with
    | zero => contradiction
    | succ q' => simp [Nat.mul_succ]
  omega

-- Part 3: k ≥ 1 and k(q(q-1)+2) ≥ 2r imply kq²+2k ≥ 2r.
theorem ECDLP_R1106_H1_part3 (k q r : ℕ) (_hk : k ≥ 1) (h : k * (q * (q - 1) + 2) ≥ 2 * r) :
    k * q * q + 2 * k ≥ 2 * r := by
  have h₄ : q * q = q * (q - 1) + q := by
    cases q with
    | zero => simp
    | succ q' => simp [Nat.mul_succ]
  have h₃ : k * q * q + 2 * k = k * (q * (q - 1) + 2) + k * q := by
    calc
      k * q * q + 2 * k = k * (q * q) + 2 * k := by ring
      _ = k * (q * (q - 1) + q) + 2 * k := by rw [h₄]
      _ = k * (q * (q - 1) + 2) + k * q := by ring
  have h₅ : k * (q * (q - 1) + 2) + k * q ≥ 2 * r := by omega
  calc
    k * q * q + 2 * k = k * (q * (q - 1) + 2) + k * q := h₃
    _ ≥ 2 * r := h₅

-- The exact three-part Nat conjunction required by the task.
theorem ECDLP.R1106.H1 (q r k : ℕ) :
    (2 * (q * (q - 1) / 2) = q * (q - 1)) ∧
    (q ≥ 1 → q * (q - 1) + 2 ≥ r → q * q + 2 ≥ r + q) ∧
    (k ≥ 1 → k * (q * (q - 1) + 2) ≥ 2 * r → k * q * q + 2 * k ≥ 2 * r) := by
  refine ⟨ECDLP_R1106_H1_part1 q, ?_, ?_⟩
  · intro hq h
    exact ECDLP_R1106_H1_part2 q r hq h
  · intro hk h
    exact ECDLP_R1106_H1_part3 k q r hk h

-- Compatibility aliases used by prior reports.
theorem ECDLP_R1106_H1 (q r k : ℕ) :
    (2 * (q * (q - 1) / 2) = q * (q - 1)) ∧
    (q ≥ 1 → q * (q - 1) + 2 ≥ r → q * q + 2 ≥ r + q) ∧
    (k ≥ 1 → k * (q * (q - 1) + 2) ≥ 2 * r → k * q * q + 2 * k ≥ 2 * r) :=
  ECDLP.R1106.H1 q r k
