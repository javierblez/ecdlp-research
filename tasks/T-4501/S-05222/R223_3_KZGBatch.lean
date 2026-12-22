import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R223_3

/-- Batched KZG opening of two polynomials at z with random challenge g over any AddCommGroup. -/
theorem kzg_batch_opening {G : Type*} [AddCommGroup G] (G0 : G) (tau z p1 y1 q1 p2 y2 q2 g : ℤ)
    (h1 : p1 - y1 = (tau - z) * q1) (h2 : p2 - y2 = (tau - z) * q2) :
    (p1 + g * p2) • G0 - (y1 + g * y2) • G0 = (tau - z) • ((q1 + g * q2) • G0) := by
  have hb : (p1 + g * p2) - (y1 + g * y2) = (tau - z) * (q1 + g * q2) := by
    calc (p1 + g * p2) - (y1 + g * y2) = (p1 - y1) + g * (p2 - y2) := by ring
      _ = (tau - z) * q1 + g * ((tau - z) * q2) := by rw [h1, h2]
      _ = (tau - z) * (q1 + g * q2) := by ring
  rw [← mul_zsmul, ← hb, sub_zsmul]
  abel

end R223_3
