import Mathlib

theorem shared_cornacchia_norm {R : Type*} [CommRing R] (p t v : R)
    (h : 4 * p = t ^ 2 + 3 * v ^ 2) : 16 * p = (-t + 3 * v) ^ 2 + 3 * (t + v) ^ 2 := by
  linear_combination 4 * h
