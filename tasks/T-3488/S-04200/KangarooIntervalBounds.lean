import Mathlib

theorem kangaroo_interval_bounds (a b x : ℤ)
    (h : a ≤ x ∧ x ≤ b) :
    0 ≤ x - a ∧ x - a ≤ b - a := by
  omega
