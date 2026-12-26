import Mathlib.Tactic

namespace R980

def OnJ0 {K : Type*} [Field K] (b x y : K) : Prop := y ^ 2 = x ^ 3 + b

def H1 (K : Type*) [Field K] : Prop :=
  ∀ {beta b x y : K}, beta ^ 2 + beta + 1 = 0 → OnJ0 b x y →
    OnJ0 b (beta * x) y ∧ OnJ0 b (beta ^ 2 * x) y ∧ beta ^ 3 * x = x

theorem h1_proof {K : Type*} [Field K] : R980.H1 K := by
  intro beta b x y hbeta hOnJ0
  have hbeta3 : beta ^ 3 = 1 := by
    -- beta³ = (beta - 1)(beta² + beta + 1) + 1 identically; with beta² + beta + 1 = 0 we get beta³ = 1
    have h₁ : (beta - 1) * (beta ^ 2 + beta + 1) = 0 := by
      rw [hbeta]
      <;> ring
    calc
      beta ^ 3 = (beta - 1) * (beta ^ 2 + beta + 1) + 1 := by ring
      _ = 0 + 1 := by rw [h₁]
      _ = 1 := by ring
  
  -- (βx)³ + b = β³x³ + b = x³ + b = y²
  have h₁ : OnJ0 b (beta * x) y := by
    calc
      y ^ 2 = x ^ 3 + b := by rw [hOnJ0]
      _ = beta ^ 3 * x ^ 3 + b := by
        rw [hbeta3]
        <;> ring
      _ = (beta * x) ^ 3 + b := by ring
  
  -- (β²x)³ + b = β⁶x³ + b = (β³)²x³ + b = x³ + b = y²
  have h₂ : OnJ0 b (beta ^ 2 * x) y := by
    have h₂₁ : beta ^ 6 = 1 := by
      calc
        beta ^ 6 = (beta ^ 3) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hbeta3]
        _ = 1 := by norm_num
    calc
      y ^ 2 = x ^ 3 + b := by rw [hOnJ0]
      _ = beta ^ 6 * x ^ 3 + b := by
        calc
          x ^ 3 + b = 1 * x ^ 3 + b := by ring
          _ = beta ^ 6 * x ^ 3 + b := by rw [h₂₁]
      _ = (beta ^ 2 * x) ^ 3 + b := by ring
  
  -- β³x = 1·x = x
  have h₃ : beta ^ 3 * x = x := by
    calc
      beta ^ 3 * x = 1 * x := by rw [hbeta3]
      _ = x := by ring
  
  exact ⟨h₁, h₂, h₃⟩
