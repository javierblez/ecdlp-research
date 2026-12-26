/- Forward Vélu 3-isogeny soundness on j = 0 curves E_b → E_{-27b}. -/

import Mathlib

namespace ECDLP.R979

/-- Predicate: (x, y) lies on the j = 0 curve E_b : y² = x³ + b. -/
def OnJ0 {K : Type*} [Field K] (b x y : K) : Prop := y * y = x * x * x + b

/-- X-coordinate of the Vélu 3-isogeny image: iso3X(b, x) = (x³ + 4b) / x². -/
def iso3X {K : Type*} [Field K] (b x : K) : K := (x * x * x + 4 * b) / (x * x)

/-- Y-coordinate of the Vélu 3-isogeny image: iso3Y(b, x, y) = y(x³ - 8b) / x³. -/
def iso3Y {K : Type*} [Field K] (b x y : K) : K := y * (x * x * x - 8 * b) / (x * x * x)

/-- H1: forward Vélu 3-isogeny soundness over any field K. -/
def H1 {K : Type*} [Field K] : Prop := ∀ (b x y : K), OnJ0 b x y → x ≠ 0 → OnJ0 (-27 * b) (iso3X b x) (iso3Y b x y)

theorem h1_proof {K : Type*} [Field K] : ∀ (b x y : K), OnJ0 b x y → x ≠ 0 → OnJ0 (-27 * b) (iso3X b x) (iso3Y b x y) := by
  intro b x y hxy hx
  have h₁ : y * y = x * x * x + b := by
    dsimp [OnJ0] at hxy ⊢
    exact hxy
  have h₂ : x ≠ 0 := hx
  have h₃ : x * x ≠ 0 := by exact mul_ne_zero h₂ h₂
  have h₄ : x * x * x ≠ 0 := by exact mul_ne_zero (mul_ne_zero h₂ h₂) h₂

  -- Key polynomial identity: (x³+b)(x³-8b)² = (x³+4b)³ - 27b·x⁶
  have h₅ : (x * x * x + b) * (x * x * x - 8 * b) ^ 2 = (x * x * x + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
    ring

  -- Main computation: Y² - X³ = -27b by clearing denominators and using the key identity
  have h₆ : (y * (x * x * x - 8 * b) / (x * x * x)) ^ 2 - ((x * x * x + 4 * b) / (x * x)) ^ 3 = -27 * b := by
    have h₆a : (y * (x * x * x - 8 * b) / (x * x * x)) ^ 2 * (x * x * x) ^ 2 = y * y * (x * x * x - 8 * b) ^ 2 := by
      calc
        (y * (x * x * x - 8 * b) / (x * x * x)) ^ 2 * (x * x * x) ^ 2
          = ((y * (x * x * x - 8 * b)) / (x * x * x)) ^ 2 * (x * x * x) ^ 2 := by ring
        _ = (y * (x * x * x - 8 * b)) ^ 2 / (x * x * x) ^ 2 * (x * x * x) ^ 2 := by
          field_simp [h₄]
          <;> ring
        _ = (y * (x * x * x - 8 * b)) ^ 2 := by
          field_simp [pow_ne_zero 2 h₄]
          <;> ring
        _ = y * y * (x * x * x - 8 * b) ^ 2 := by ring
    
    have h₆b : ((x * x * x + 4 * b) / (x * x)) ^ 3 * (x * x * x) ^ 2 = (x * x * x + 4 * b) ^ 3 := by
      calc
        ((x * x * x + 4 * b) / (x * x)) ^ 3 * (x * x * x) ^ 2
          = ((x * x * x + 4 * b) / (x * x)) ^ 3 * (x * x * x) ^ 2 := by rfl
        _ = (x * x * x + 4 * b) ^ 3 / (x * x) ^ 3 * (x * x * x) ^ 2 := by
          field_simp [h₃]
          <;> ring
        _ = (x * x * x + 4 * b) ^ 3 / (x * x) ^ 3 * (x * x) ^ 3 := by
          rw [show (x * x * x) ^ 2 = (x * x) ^ 3 by ring]
          <;> ring
        _ = (x * x * x + 4 * b) ^ 3 := by
          field_simp [show (x * x : K) ≠ 0 by exact h₃]
          <;> ring
    
    calc
      (y * (x * x * x - 8 * b) / (x * x * x)) ^ 2 - ((x * x * x + 4 * b) / (x * x)) ^ 3
        = (((y * (x * x * x - 8 * b) / (x * x * x)) ^ 2 - ((x * x * x + 4 * b) / (x * x)) ^ 3) * (x * x * x) ^ 2) / (x * x * x) ^ 2 := by
          field_simp [pow_ne_zero 2 h₄]
          <;> ring
      _ = (y * y * (x * x * x - 8 * b) ^ 2 - (x * x * x + 4 * b) ^ 3) / (x * x * x) ^ 2 := by
        calc
          (((y * (x * x * x - 8 * b) / (x * x * x)) ^ 2 - ((x * x * x + 4 * b) / (x * x)) ^ 3) * (x * x * x) ^ 2) / (x * x * x) ^ 2
            = ((y * (x * x * x - 8 * b) / (x * x * x)) ^ 2 * (x * x * x) ^ 2 - ((x * x * x + 4 * b) / (x * x)) ^ 3 * (x * x * x) ^ 2) / (x * x * x) ^ 2 := by ring
          _ = (y * y * (x * x * x - 8 * b) ^ 2 - (x * x * x + 4 * b) ^ 3) / (x * x * x) ^ 2 := by
            rw [h₆a, h₆b]
            <;> ring
      _ = ((x * x * x + b) * (x * x * x - 8 * b) ^ 2 - (x * x * x + 4 * b) ^ 3) / (x * x * x) ^ 2 := by
        rw [h₁]
        <;> ring
      _ = (-27 * b * x ^ 6) / (x * x * x) ^ 2 := by
        rw [h₅]
        <;> ring
      _ = -27 * b := by
        field_simp [pow_ne_zero 2 h₄]
        <;> ring

  -- Conclusion: Y² = X³ + (-27b), i.e., OnJ0 (-27b) X Y
  have h₇ : OnJ0 (-27 * b) (iso3X b x) (iso3Y b x y) := by
    dsimp [OnJ0, iso3X, iso3Y]
    -- h₆: A^2 - B^3 = -27*b, goal: A*A = B*B*B + (-27*b)
    calc
      (y * (x * x * x - 8 * b) / (x * x * x)) * (y * (x * x * x - 8 * b) / (x * x * x))
        = ((y * (x * x * x - 8 * b) / (x * x * x)) ^ 2 - ((x * x * x + 4 * b) / (x * x)) ^ 3) + ((x * x * x + 4 * b) / (x * x)) ^ 3 := by ring
      _ = (-27 * b) + ((x * x * x + 4 * b) / (x * x)) ^ 3 := by rw [h₆]
      _ = ((x * x * x + 4 * b) / (x * x)) ^ 3 + (-27 * b) := by ring
      _ = ((x * x * x + 4 * b) / (x * x)) * ((x * x * x + 4 * b) / (x * x)) * ((x * x * x + 4 * b) / (x * x)) + (-27 * b) := by
        simp [pow_three]
        <;> ring

  exact h₇
