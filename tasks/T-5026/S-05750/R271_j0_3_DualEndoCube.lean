import Mathlib.Tactic

namespace ECDLP.R271J0

/-- Dual CM endomorphism `[lam^2] = -([lam] + [1])` and order-3 action `lam^3 • P = P`
    on any prime-order j=0 subgroup where `(lam^2 + lam + 1) • P = 0`. -/
theorem j0_dual_endo_cube {G : Type*} [AddCommGroup G]
    (P : G) (lam : ℤ)
    (hP : (lam ^ 2 + lam + 1) • P = 0) :
    ((-lam - 1) • P = (lam ^ 2) • P) ∧
    ((lam ^ 3) • P = P) := by
  refine ⟨?_, ?_⟩
  · have hsub : (-lam - 1 - lam ^ 2) • P = 0 := by
      have hneg : -lam - 1 - lam ^ 2 = -(lam ^ 2 + lam + 1) := by ring
      rw [hneg, neg_zsmul, hP, neg_zero]
    rw [sub_zsmul] at hsub
    exact add_neg_eq_zero.mp hsub
  · have hsub : (lam ^ 3 - 1) • P = 0 := by
      have hfac : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
      rw [hfac, mul_zsmul, hP, smul_zero]
    rw [sub_zsmul, one_zsmul] at hsub
    exact add_neg_eq_zero.mp hsub

end ECDLP.R271J0
