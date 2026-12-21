import Mathlib

theorem frost_share_linearity {G : Type*} [AddCommGroup G]
    (G0 : G) (l1 s1 l2 s2 : ℤ) :
    (l1 * s1 + l2 * s2) • G0 =
      l1 • (s1 • G0) + l2 • (s2 • G0) := by
  simp only [add_zsmul, mul_zsmul]
