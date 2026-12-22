import Mathlib.Tactic

namespace BarrettApproxErr

theorem barrett_approx_err {R : Type*} [CommRing R]
    (x R2 mu N err : R) (h : R2 = mu * N + err) :
    x * R2 - (x * mu) * N = x * err := by
  linear_combination x * h

end BarrettApproxErr
