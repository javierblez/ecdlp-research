import Mathlib

namespace ECDLP.R1146

/-- Integer AM-GM for naturals: `4 * a * b <= (a + b)^2`. -/
theorem amgm_sq (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (4 * (a : ℤ) * (b : ℤ) ≤ ((a : ℤ) + (b : ℤ)) ^ 2) := by
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact_mod_cast h

/-- Cheon auxiliary-input two-stage work conservation.

Given `r - 1 = d * q`, stage-1 work bound `q ≤ c * W1^2`, stage-2
divisor bound `d ≤ c * W2^2`, and total two-stage work
`W1 + W2 ≤ W_cheon`, derive the three Cheon bounds:
`r - 1 ≤ c * d * W1^2`,
`r - 1 ≤ c^2 * W1^2 * W2^2`, and
`16 * (r - 1) ≤ c^2 * W_cheon^4`. -/
theorem H1 (r d q c W1 W2 W_cheon : ℕ)
    (h_eq : r - 1 = d * q)
    (h_q : q ≤ c * W1 ^ 2)
    (h_d : d ≤ c * W2 ^ 2)
    (h_sum : W1 + W2 ≤ W_cheon) :
    r - 1 ≤ c * d * W1 ^ 2 ∧
    r - 1 ≤ c ^ 2 * W1 ^ 2 * W2 ^ 2 ∧
    16 * (r - 1) ≤ c ^ 2 * W_cheon ^ 4 := by
  -- First bound: `r - 1 = d * q ≤ d * (c * W1^2) = c * d * W1^2`.
  have h1a : r - 1 ≤ d * (c * W1 ^ 2) := by
    rw [h_eq]
    exact Nat.mul_le_mul_left d h_q
  have h1 : r - 1 ≤ c * d * W1 ^ 2 := by
    have hEq : d * (c * W1 ^ 2) = c * d * W1 ^ 2 := by ring
    simpa [hEq] using h1a

  -- Second bound: `r - 1 = d * q ≤ (c * W2^2) * (c * W1^2)
  --   = c^2 * W1^2 * W2^2`.
  have h2a : r - 1 ≤ (c * W2 ^ 2) * (c * W1 ^ 2) := by
    rw [h_eq]
    exact Nat.mul_le_mul h_d h_q
  have h2 : r - 1 ≤ c ^ 2 * W1 ^ 2 * W2 ^ 2 := by
    have hEq : (c * W2 ^ 2) * (c * W1 ^ 2) =
        c ^ 2 * W1 ^ 2 * W2 ^ 2 := by ring
    simpa [hEq] using h2a

  -- Third bound via AM-GM and monotonicity of fourth powers.
  have ham : 4 * W1 * W2 ≤ (W1 + W2) ^ 2 := amgm_sq W1 W2
  have ham2 : (4 * W1 * W2) ^ 2 ≤ ((W1 + W2) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left ham 2
  have h16 : 16 * W1 ^ 2 * W2 ^ 2 ≤ (W1 + W2) ^ 4 := by
    have hEq1 : (4 * W1 * W2) ^ 2 = 16 * W1 ^ 2 * W2 ^ 2 := by ring
    have hEq2 : ((W1 + W2) ^ 2) ^ 2 = (W1 + W2) ^ 4 := by ring
    simpa [hEq1, hEq2] using ham2
  have h16' : 16 * W1 ^ 2 * W2 ^ 2 ≤ W_cheon ^ 4 :=
    le_trans h16 (Nat.pow_le_pow_left h_sum 4)
  have h16c : c ^ 2 * (16 * W1 ^ 2 * W2 ^ 2) ≤
      c ^ 2 * W_cheon ^ 4 :=
    Nat.mul_le_mul_left _ h16'
  have h3a : 16 * (r - 1) ≤
      16 * (c ^ 2 * W1 ^ 2 * W2 ^ 2) :=
    Nat.mul_le_mul_left 16 h2
  have h3b : 16 * (c ^ 2 * W1 ^ 2 * W2 ^ 2) =
      c ^ 2 * (16 * W1 ^ 2 * W2 ^ 2) := by ring
  have h3 : 16 * (r - 1) ≤ c ^ 2 * W_cheon ^ 4 := by
    calc
      16 * (r - 1) ≤ 16 * (c ^ 2 * W1 ^ 2 * W2 ^ 2) := h3a
      _ = c ^ 2 * (16 * W1 ^ 2 * W2 ^ 2) := h3b
      _ ≤ c ^ 2 * W_cheon ^ 4 := h16c

  exact ⟨h1, h2, h3⟩

/-- Root alias for the R1146 Step 1 reduction. -/
theorem main (r d q c W1 W2 W_cheon : ℕ)
    (h_eq : r - 1 = d * q)
    (h_q : q ≤ c * W1 ^ 2)
    (h_d : d ≤ c * W2 ^ 2)
    (h_sum : W1 + W2 ≤ W_cheon) :
    r - 1 ≤ c * d * W1 ^ 2 ∧
    r - 1 ≤ c ^ 2 * W1 ^ 2 * W2 ^ 2 ∧
    16 * (r - 1) ≤ c ^ 2 * W_cheon ^ 4 :=
  H1 r d q c W1 W2 W_cheon h_eq h_q h_d h_sum

end ECDLP.R1146