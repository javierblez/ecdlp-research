import Mathlib.Tactic

namespace PollardRhoDbl

theorem pollard_rho_dbl_step {G : Type*} [AddCommGroup G]
    (a b : ℤ) (G0 Q : G) :
    (2 : ℤ) • (a • G0 + b • Q) = (2 * a) • G0 + (2 * b) • Q := by
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul]

end PollardRhoDbl
