import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R223_2

/-- Exponentiated KZG polynomial opening verification over any AddCommGroup:
    if p - y = (tau - z) * q, then p•G0 - y•G0 = (tau - z)•(q•G0). -/
theorem kzg_opening_group {G : Type*} [AddCommGroup G] (G0 : G) (tau z p y q : ℤ)
    (h : p - y = (tau - z) * q) :
    p • G0 - y • G0 = (tau - z) • (q • G0) := by
  rw [← mul_zsmul, ← h, sub_zsmul]
  abel

end R223_2
