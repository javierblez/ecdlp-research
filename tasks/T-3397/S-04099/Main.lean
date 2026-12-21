import Mathlib

theorem cornacchia_order_scaling {R : Type*} [CommRing R] (p t v : R)
    (h : 4 * p = t ^ 2 + 3 * v ^ 2) : 4 * (p + 1 - t) = (t - 2) ^ 2 + 3 * v ^ 2 := by
  linear_combination h
