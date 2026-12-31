import Mathlib.Tactic

/-!
# ECDLP.R1012.H2: cleared-denominator phi-equivariance for a = 0

For `E_b : y^2 = x^3 + b` and the order-three automorphism
`phi(x, y) = (beta * x, y)` with `beta^2 + beta + 1 = 0`, we certify the
exact integer polynomial identities obtained by clearing the denominators
of the `a = 0` doubling and chord-addition x-coordinate formulas.

The hypotheses and conclusions are over `Int`, exactly as required by the
task.  The companion Python certificate checks the polynomial identities
symbolically and confirms the induced equivariance in finite fields.
-/

namespace ECDLP.R1012

/-- From `beta^2 + beta + 1 = 0` over `Int`, deduce `beta^3 = 1`. -/
theorem beta_cube (beta : Int) (hbeta : beta ^ 2 + beta + 1 = 0) :
    beta ^ 3 = 1 := by
  have h : (beta - 1) * (beta ^ 2 + beta + 1) = beta ^ 3 - 1 := by ring
  rw [hbeta, mul_zero] at h
  omega

/-- Cleared-denominator numerator equivariance for `a = 0` doubling:
`(beta*x) * ((beta*x)^3 - 8*b) = beta * x * (x^3 - 8*b)`. -/
theorem doubling_num (x b beta : Int) (hbeta : beta ^ 2 + beta + 1 = 0) :
    (beta * x) * ((beta * x) ^ 3 - 8 * b) = beta * x * (x ^ 3 - 8 * b) := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have hx : (beta * x) ^ 3 = x ^ 3 := by
    calc
      (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [h3]
      _ = x ^ 3 := by ring
  rw [hx]

/-- Cleared-denominator denominator invariance for `a = 0` doubling:
`4 * ((beta*x)^3 + b) = 4 * (x^3 + b)`. -/
theorem doubling_den (x b beta : Int) (hbeta : beta ^ 2 + beta + 1 = 0) :
    4 * ((beta * x) ^ 3 + b) = 4 * (x ^ 3 + b) := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have hx : (beta * x) ^ 3 = x ^ 3 := by
    calc
      (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [h3]
      _ = x ^ 3 := by ring
  rw [hx]

/-- Cleared-denominator numerator identity for `a = 0` chord addition:
under `x_i -> beta * x_i`, the numerator `(y2-y1)^2 - (x1+x2)(x2-x1)^2`
is invariant, expressed as `N' = beta * N * beta^2` with `beta^3 = 1`. -/
theorem chord_num (x₁ x₂ y₁ y₂ beta : Int)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (y₂ - y₁) ^ 2 - (beta * x₁ + beta * x₂) * (beta * x₂ - beta * x₁) ^ 2 =
      beta * ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) * beta ^ 2 := by
  have h3 : beta ^ 3 = 1 := beta_cube beta hbeta
  have h12 : beta * x₁ + beta * x₂ = beta * (x₁ + x₂) := by ring
  have hx : beta * x₂ - beta * x₁ = beta * (x₂ - x₁) := by ring
  rw [h12, hx]
  calc
    (y₂ - y₁) ^ 2 - (beta * (x₁ + x₂)) * (beta * (x₂ - x₁)) ^ 2
        = (y₂ - y₁) ^ 2 - beta ^ 3 * (x₁ + x₂) * (x₂ - x₁) ^ 2 := by ring
    _ = (y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2 := by rw [h3]; ring
    _ = beta * ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) * beta ^ 2 := by
      calc
        (y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2
            = beta ^ 3 * ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) := by
              rw [h3]; ring
        _ = beta * ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) * beta ^ 2 := by
              ring

/-- The complete `ECDLP.R1012.H2` statement: the cleared-denominator
doubling identities and the cleared-denominator chord identity all follow
from `beta^2 + beta + 1 = 0` over the integers. -/
theorem H2 (x x₁ x₂ y₁ y₂ b beta : Int)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    ((beta * x) * ((beta * x) ^ 3 - 8 * b) = beta * x * (x ^ 3 - 8 * b)) ∧
    (4 * ((beta * x) ^ 3 + b) = 4 * (x ^ 3 + b)) ∧
    ((y₂ - y₁) ^ 2 - (beta * x₁ + beta * x₂) * (beta * x₂ - beta * x₁) ^ 2 =
      beta * ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) * beta ^ 2) := by
  refine ⟨doubling_num x b beta hbeta, doubling_den x b beta hbeta,
    chord_num x₁ x₂ y₁ y₂ beta hbeta⟩

end ECDLP.R1012
