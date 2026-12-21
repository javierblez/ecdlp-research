import Mathlib

/-- If `Q = x • G0`, subtracting `a • G0` shifts the scalar from `x` to `x - a`. -/
theorem kangaroo_interval_shift {G : Type*} [AddCommGroup G] (Q G0 : G) (x a : ℤ)
    (h : Q = x • G0) : Q - a • G0 = (x - a) • G0 := by
  rw [h, sub_smul]
