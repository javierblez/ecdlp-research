import Mathlib.Tactic

namespace ECDLP.R260

/-- Interval-shift reduction for Kangaroo ECDLP:
    if `Q = d • P` with `d = a + delta`, then `Q - a • P = delta • P`. -/
theorem kangaroo_interval_shift {G : Type*} [AddCommGroup G]
    (P Q : G) (a d delta : ℤ)
    (hQ : Q = d • P)
    (hd : d = a + delta) :
    Q - a • P = delta • P := by
  rw [hQ, hd, add_zsmul, add_sub_cancel_left]

end ECDLP.R260
