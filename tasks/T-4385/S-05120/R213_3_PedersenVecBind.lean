import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R213_3

/-- Binding collision ECDLP reduction for 2-element Pedersen vector commitments
    over any AddCommGroup. -/
theorem pedersen_vec_binding {G : Type*} [AddCommGroup G] (G1 G2 H0 : G) (m1 m2 r m1' m2' r' : ℤ)
    (hcoll : m1 • G1 + m2 • G2 + r • H0 = m1' • G1 + m2' • G2 + r' • H0) :
    (m1 - m1') • G1 + (m2 - m2') • G2 = (r' - r) • H0 := by
  have h := sub_eq_zero.mpr hcoll
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, sub_zsmul, ← h]
  abel

end R213_3
