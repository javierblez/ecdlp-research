import Mathlib.Tactic

/-!
# R984 Step 3: chord-addition root soundness of the a = 0 Semaev S₃

For `E_b : y ^ 2 = x ^ 3 + b` over any field `K`, the `x`-coordinate of
the affine chord sum of two points with distinct `x`-coordinates is a
root of the third Semaev summation polynomial `semaevS3 b x₁ x₂ ·`.
-/

namespace ECDLP.R984

/-- Point on `E_b : y ^ 2 = x ^ 3 + b` (affine coordinates). -/
def OnE0 {K : Type*} [Field K] (b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- The a = 0 third Semaev summation polynomial, as a polynomial in `x₃`
with parameters `b, x₁, x₂`:
`(x₁ - x₂)² x₃² - 2((x₁ + x₂)(x₁x₂) + 2b) x₃ + (x₁x₂)² - 4b(x₁ + x₂)`. -/
def semaevS3 {K : Type*} [Field K] (b x₁ x₂ x₃ : K) : K :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2
    - 2 * ((x₁ + x₂) * (x₁ * x₂) + 2 * b) * x₃
    + (x₁ * x₂) ^ 2 - 4 * b * (x₁ + x₂)

/-- The `x`-coordinate of the affine chord sum (for `x₁ ≠ x₂`). -/
def chordAddX {K : Type*} [Field K] (x₁ y₁ x₂ y₂ : K) : K :=
  ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂

/-- The R984 Step 3 target statement `H3`. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ b x₁ y₁ x₂ y₂ : K, OnE0 b x₁ y₁ → OnE0 b x₂ y₂ → x₁ ≠ x₂ →
    semaevS3 b x₁ x₂ (chordAddX x₁ y₁ x₂ y₂) = 0

/-- Chord-addition root soundness of `semaevS3`. -/
theorem semaevS3_chordAddX {K : Type*} [Field K] (b x₁ y₁ x₂ y₂ : K)
    (h₁ : OnE0 b x₁ y₁) (h₂ : OnE0 b x₂ y₂) (hx : x₁ ≠ x₂) :
    semaevS3 b x₁ x₂ (chordAddX x₁ y₁ x₂ y₂) = 0 := by
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  unfold semaevS3 chordAddX OnE0 at *
  field_simp
  linear_combination
    (-(x₁ - x₂) ^ 2 * (3 * b + x₁ ^ 3 + 2 * x₂ ^ 3
      - y₁ ^ 2 + 4 * y₁ * y₂ - 6 * y₂ ^ 2)) * h₁
    + ((x₁ - x₂) ^ 2 * (3 * b + 4 * x₁ ^ 3 - x₂ ^ 3
      - 4 * y₁ * y₂ + y₂ ^ 2)) * h₂

/-- `H3` holds over every field. -/
theorem H3_proved (K : Type*) [Field K] : H3 K :=
  fun b x₁ y₁ x₂ y₂ h₁ h₂ hx => semaevS3_chordAddX b x₁ y₁ x₂ y₂ h₁ h₂ hx

end ECDLP.R984
