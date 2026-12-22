import Mathlib.Tactic

namespace PollardRhoColl

theorem pollard_rho_coll_extract {G : Type*} [AddCommGroup G]
    (a1 b1 a2 b2 : ℤ) (G0 Q : G)
    (h : a1 • G0 + b1 • Q = a2 • G0 + b2 • Q) :
    (a1 - a2) • G0 = (b2 - b1) • Q := by
  have hsub : (a1 • G0 + b1 • Q) - (a2 • G0 + b2 • Q) = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, ← hsub]
  abel

end PollardRhoColl
