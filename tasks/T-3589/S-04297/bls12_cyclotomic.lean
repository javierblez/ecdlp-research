import Mathlib.Tactic.Ring

def bls12_r (u : ℤ) : ℤ := u ^ 4 - u ^ 2 + 1

/-- The BLS12 cyclotomic factorization `u^6 + 1 = (u^2 + 1) * r(u)`. -/
theorem bls12_cyclotomic_factor (u : ℤ) : u ^ 6 + 1 = (u ^ 2 + 1) * bls12_r u := by
  unfold bls12_r
  ring
