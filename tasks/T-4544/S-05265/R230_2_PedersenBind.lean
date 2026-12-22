import Mathlib.Tactic

namespace PedersenBindDLP

theorem pedersen_bind_to_dlp {G : Type*} [AddCommGroup G]
    (m1 r1 m2 r2 : ℤ) (G0 H0 : G)
    (h : m1 • G0 + r1 • H0 = m2 • G0 + r2 • H0) :
    (m1 - m2) • G0 = (r2 - r1) • H0 := by
  have hsub : (m1 • G0 + r1 • H0) - (m2 • G0 + r2 • H0) = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, ← hsub]
  abel

end PedersenBindDLP
