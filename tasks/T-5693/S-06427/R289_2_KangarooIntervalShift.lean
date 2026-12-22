import Mathlib.Tactic

namespace ECDLP.R289

/-- Interval shift reduction `[a, b] -> [0, b - a]`: `Q' = Q - a • P = k • P` implies `Q = (a + k) • P`. -/
theorem kangaroo_interval_shift {G : Type*} [AddCommGroup G]
    (P Q Q' : G) (a k : ℤ)
    (hQ' : Q' = Q - a • P) (hk : Q' = k • P) :
    Q = (a + k) • P := by
  have h : Q - a • P = k • P := hQ'.symm.trans hk
  rw [add_zsmul]
  apply sub_eq_zero.mp
  calc Q - (a • P + k • P) = (Q - a • P) - k • P := by abel
    _ = 0 := sub_eq_zero.mpr h

end ECDLP.R289
