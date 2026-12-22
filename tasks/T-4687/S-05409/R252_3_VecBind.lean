import Mathlib.Tactic

namespace PedersenVecBind

theorem pedersen_vec_bind_kernel {G : Type*} [AddCommGroup G]
    (a1 a2 r1 b1 b2 r2 : ℤ) (G1 G2 H0 : G)
    (h : a1 • G1 + a2 • G2 + r1 • H0 = b1 • G1 + b2 • G2 + r2 • H0) :
    (a1 - b1) • G1 + (a2 - b2) • G2 + (r1 - r2) • H0 = 0 := by
  have hsub : (a1 • G1 + a2 • G2 + r1 • H0) - (b1 • G1 + b2 • G2 + r2 • H0) = 0 :=
    sub_eq_zero.mpr h
  rw [sub_zsmul, sub_zsmul, sub_zsmul, ← hsub]
  abel

end PedersenVecBind
