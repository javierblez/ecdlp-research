import Mathlib.Tactic

namespace BarrettQuotRem

theorem barrett_quot_rem {R : Type*} [CommRing R]
    (x q N r : R) (h : x - q * N = r) :
    x = q * N + r := by
  linear_combination h

end BarrettQuotRem
