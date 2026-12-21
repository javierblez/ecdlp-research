import Mathlib

theorem bsgs_grid_coverage (k q j m : ℤ) (hk : k = q * m + j) (hj0 : 0 ≤ j) (hjm : j < m) :
    q * m ≤ k ∧ k < (q + 1) * m := by
  subst hk
  constructor <;> nlinarith
