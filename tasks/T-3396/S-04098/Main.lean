import Mathlib

theorem frobenius_char_reduction {R : Type*} [CommRing R] (π t p : R)
    (h : π ^ 2 - t * π + p = 0) : π ^ 2 = t * π - p := by
  linear_combination h
