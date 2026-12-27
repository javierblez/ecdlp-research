import Mathlib
import Mathlib.Tactic

namespace R1084

/-- Legendre-form coefficient `a` of the short Weierstrass model obtained from
  `E_λ : y² = x(x - 1)(x - λ)` by translating `x ↦ x + (1 + λ)/3`. -/
def legA {K : Type*} [Field K] (lam : K) : K :=
  -(lam ^ 2 - lam + 1) / 3

/-- Legendre-form coefficient `b` of the short Weierstrass model obtained from
  `E_λ : y² = x(x - 1)(x - λ)` by translating `x ↦ x + (1 + λ)/3`. -/
def legB {K : Type*} [Field K] (lam : K) : K :=
  (lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2) / 27

structure H2 (K : Type*) [Field K] where
  h_discriminant : ∀ (lam : K), (3 : K) ≠ 0 → 4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2 = -(lam ^ 2 * (lam - 1) ^ 2)

theorem h2_proof {K : Type*} [Field K] : H2 K :=
⟨
  fun lam h3 =>
    by
    have h27 : (27 : K) ≠ 0 := by
      intro h
      have h₁ : (3 : K) ≠ 0 := h3
      have h₂ : (3 : K) * (3 : K) ≠ 0 := by exact mul_ne_zero h₁ h₁
      have h₃ : (3 : K) * (3 : K) * (3 : K) ≠ 0 := by exact mul_ne_zero h₂ h₁
      have h₄ : (27 : K) = (3 : K) * (3 : K) * (3 : K) := by norm_num
      rw [h₄] at h
      exact h₃ h
    
    have h_main : 4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2 = -(lam ^ 2 * (lam - 1) ^ 2) := by
      have h₁ : (legA lam) = -(lam ^ 2 - lam + 1) / 3 := rfl
      have h₂ : (legB lam) = (lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2) / 27 := rfl
      rw [h₁, h₂]
      -- Clear denominators and verify the polynomial identity with ring_nf
      have h₃ : (3 : K) ≠ 0 := h3
      have h₄ : (27 : K) ≠ 0 := h27
      calc
        4 * (-(lam ^ 2 - lam + 1) / 3) ^ 3 + 27 * ((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2) / 27) ^ 2 =
            (-4 : K) * (lam ^ 2 - lam + 1) ^ 3 / 27 + (lam + 1) ^ 2 * (-2 * lam ^ 2 + 5 * lam - 2) ^ 2 / 27 := by
          -- Simplify 4 * (-(x)/3)^3 = -4 * x^3 / 27
          have h₅ : 4 * (-(lam ^ 2 - lam + 1) / 3 : K) ^ 3 = (-4 : K) * (lam ^ 2 - lam + 1) ^ 3 / 27 := by
            calc
              4 * (-(lam ^ 2 - lam + 1) / 3 : K) ^ 3 =
                  4 * ((-(lam ^ 2 - lam + 1)) ^ 3 / 3 ^ 3) := by
                field_simp [pow_three]
                <;> ring_nf
                <;> field_simp [pow_three]
                <;> ring_nf
              _ = 4 * (-(lam ^ 2 - lam + 1) ^ 3 / 27) := by
                norm_num [pow_three]
                <;> ring_nf
                <;> simp [pow_three, pow_two, mul_assoc]
                <;> norm_num
                <;> ring_nf
              _ = (-4 : K) * (lam ^ 2 - lam + 1) ^ 3 / 27 := by
                ring_nf
                <;> simp [pow_three, pow_two]
                <;> norm_num
                <;> ring_nf
          
          -- Simplify 27 * (y/27)^2 = y^2 / 27
          have h₆ : 27 * (((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2)) / 27 : K) ^ 2 =
              (lam + 1) ^ 2 * (-2 * lam ^ 2 + 5 * lam - 2) ^ 2 / 27 := by
            calc
              27 * (((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2)) / 27 : K) ^ 2 =
                  27 * (((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2)) ^ 2 / 27 ^ 2) := by
                field_simp [pow_two]
                <;> ring_nf
                <;> field_simp [pow_two]
                <;> ring_nf
              _ = 27 * (((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2)) ^ 2 / (27 * 27)) := by
                norm_num
                <;> ring_nf
              _ = (((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2)) ^ 2 * 27) / (27 * 27) := by
                ring_nf
                <;> field_simp [h₄]
                <;> ring_nf
              _ = (((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2)) ^ 2) / 27 := by
                field_simp [h₄]
                <;> ring_nf
              _ = (lam + 1) ^ 2 * (-2 * lam ^ 2 + 5 * lam - 2) ^ 2 / 27 := by
                ring_nf
                <;> simp [pow_two, mul_assoc, mul_comm, mul_left_comm]
                <;> ring_nf
          
          calc
            4 * (-(lam ^ 2 - lam + 1) / 3 : K) ^ 3 + 27 * (((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2)) / 27 : K) ^ 2 =
                (-4 : K) * (lam ^ 2 - lam + 1) ^ 3 / 27 + 27 * (((lam + 1) * (-2 * lam ^ 2 + 5 * lam - 2)) / 27 : K) ^ 2 := by rw [h₅]
            _ = (-4 : K) * (lam ^ 2 - lam + 1) ^ 3 / 27 + (lam + 1) ^ 2 * (-2 * lam ^ 2 + 5 * lam - 2) ^ 2 / 27 := by rw [h₆]
        
        _ = (-4 * (lam ^ 2 - lam + 1) ^ 3 + (lam + 1) ^ 2 * (-2 * lam ^ 2 + 5 * lam - 2) ^ 2) / 27 := by
          field_simp [h₄]
          <;> ring_nf
          <;> field_simp [h₄]
          <;> ring_nf
        
        _ = -(lam ^ 2 * (lam - 1) ^ 2) := by
          have h₇ : (-4 * (lam ^ 2 - lam + 1) ^ 3 + (lam + 1) ^ 2 * (-2 * lam ^ 2 + 5 * lam - 2) ^ 2 : K) =
              -27 * (lam ^ 2 * (lam - 1) ^ 2) := by
            ring_nf
          calc
            (-4 * (lam ^ 2 - lam + 1) ^ 3 + (lam + 1) ^ 2 * (-2 * lam ^ 2 + 5 * lam - 2) ^ 2) / 27 =
                (-27 * (lam ^ 2 * (lam - 1) ^ 2)) / 27 := by rw [h₇]
            _ = -(lam ^ 2 * (lam - 1) ^ 2) := by
              field_simp [h₄]
              <;> ring_nf
              <;> field_simp [h₄]
              <;> ring_nf
    
    exact h_main
⟩