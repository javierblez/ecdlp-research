import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B07G_2

/-- Two-root decompression uniqueness on short Weierstrass curves over any integral domain `R`:
    at most two affine points `(x, ±y)` share a given x-coordinate. -/
theorem sw_point_decompression_pm {R : Type*} [CommRing R] [IsDomain R]
    (a b x y1 y2 : R)
    (h1 : y1 ^ 2 = x ^ 3 + a * x + b)
    (h2 : y2 ^ 2 = x ^ 3 + a * x + b) :
    y1 = y2 ∨ y1 = -y2 := by
  have hfac : (y1 - y2) * (y1 + y2) = 0 := by
    calc
      (y1 - y2) * (y1 + y2) = y1 ^ 2 - y2 ^ 2 := by ring
      _ = (x ^ 3 + a * x + b) - (x ^ 3 + a * x + b) := by rw [h1, h2]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with hm | hp
  · left; exact sub_eq_zero.mp hm
  · right; exact eq_neg_of_add_eq_zero_left hp

/-- Odd-modulus 1-bit SEC1 parity disambiguation: for any odd prime `p = 2*k + 1` and canonical
    representative `0 < y < p`, the two negated y-coordinates `y` and `p - y` have strictly
    opposite parity (`(p - y) % 2 ≠ y % 2`), uniquely determining `y` from `(x, y % 2)`. -/
theorem odd_prime_neg_opposite_parity (p y : ℤ) (hodd : p % 2 = 1) :
    (p - y) % 2 ≠ y % 2 := by
  omega

end B07G_2
