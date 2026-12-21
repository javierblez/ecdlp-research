import Mathlib

theorem pseudo_mersenne_stage2_fold (hi2 lo2 R c : ℤ) :
    (hi2 * R + lo2) - hi2 * (R - c) = hi2 * c + lo2 := by
  ring
