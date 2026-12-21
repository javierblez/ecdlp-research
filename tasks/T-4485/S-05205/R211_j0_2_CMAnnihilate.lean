import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R211_j0_2

/-- CM endomorphism characteristic annihilation over any AddCommGroup:
    if n•G0 = 0 and lam^2 + lam + 1 = m*n, then lam•(lam•G0) + lam•G0 + G0 = 0. -/
theorem glv_cm_annihilate {G : Type*} [AddCommGroup G] (G0 : G) (lam n m : ℤ)
    (hord : n • G0 = 0) (hchar : lam ^ 2 + lam + 1 = m * n) :
    lam • (lam • G0) + lam • G0 + G0 = 0 := by
  have hsq : lam * lam = lam ^ 2 := by ring
  have hm : (m * n) • G0 = 0 := by rw [mul_zsmul, hord, zsmul_zero]
  calc lam • (lam • G0) + lam • G0 + G0
      = (lam * lam) • G0 + lam • G0 + (1 : ℤ) • G0 := by rw [← mul_zsmul, one_zsmul]
    _ = (lam ^ 2 + lam + 1) • G0 := by rw [hsq, add_zsmul, add_zsmul]
    _ = (m * n) • G0 := by rw [hchar]
    _ = 0 := hm

end R211_j0_2
