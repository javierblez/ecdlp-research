import Mathlib.Tactic.Ring

def bls12_p3 (u : ℤ) : ℤ := (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u
def bls12_t (u : ℤ) : ℤ := u + 1
def bls12_r (u : ℤ) : ℤ := u ^ 4 - u ^ 2 + 1

/-- The scaled BLS12 group order factors as `(u - 1)^2 * r(u)`. -/
theorem bls12_cofactor_factor (u : ℤ) :
    bls12_p3 u + 3 - 3 * bls12_t u = (u - 1) ^ 2 * bls12_r u := by
  unfold bls12_p3 bls12_t bls12_r
  ring
