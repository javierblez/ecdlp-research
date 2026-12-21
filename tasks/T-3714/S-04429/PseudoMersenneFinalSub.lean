import Mathlib

theorem pseudo_mersenne_final_sub (x p : ℤ)
    (h1 : x < 2 * p) (h2 : p ≤ x) :
    0 ≤ x - p ∧ x - p < p := by
  omega
