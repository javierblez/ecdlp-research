import Mathlib.Tactic

namespace PohligCRTBezout

theorem pohlig_crt_bezout {R : Type*} [CommRing R]
    (u v p q x x1 x2 k1 k2 : R)
    (hb : u * p + v * q = 1) (h1 : x = x1 + p * k1) (h2 : x = x2 + q * k2) :
    x = (x2 * u * p + x1 * v * q) + (p * q) * (u * k2 + v * k1) := by
  linear_combination -x * hb + (u * p) * h2 + (v * q) * h1

end PohligCRTBezout
