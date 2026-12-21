import Mathlib

theorem edwards_negation_invariance {R : Type*} [CommRing R] (a d x y : R)
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    a * (-x) ^ 2 + y ^ 2 = 1 + d * (-x) ^ 2 * y ^ 2 := by
  rw [neg_sq]
  exact h
