import Mathlib.Tactic

namespace KangarooCollRecover

theorem kangaroo_coll_recover {G : Type*} [AddCommGroup G]
    (b dT dW : ℤ) (G0 Q : G)
    (h : b • G0 + dT • G0 = Q + dW • G0) :
    Q = (b + dT - dW) • G0 := by
  have h1 : Q = (b • G0 + dT • G0) - dW • G0 := eq_sub_of_add_eq h.symm
  rw [h1, ← add_zsmul, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg]

end KangarooCollRecover
