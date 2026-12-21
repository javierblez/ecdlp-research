import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R177.3: Smart p-adic Scalar Extraction Mod p
Proves that over any `CommRing R`, the lifted formal-group relation
`p * b = k * (p * a) + m * p ^ 2` implies `p * (b - k * a - m * p) = 0`.
-/

theorem smart_padic_scalar_extract {R : Type*} [CommRing R] (p a b k m : R)
    (h : p * b = k * (p * a) + m * p ^ 2) :
    p * (b - k * a - m * p) = 0 := by
  calc
    p * (b - k * a - m * p) = p * b - (k * (p * a) + m * p ^ 2) := by ring
    _ = 0 := by rw [h, sub_self]
