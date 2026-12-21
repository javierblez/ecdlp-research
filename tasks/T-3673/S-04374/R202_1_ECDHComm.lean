import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace R202_1

/-- ECDH shared-secret commutativity over any AddCommGroup: a • (b • G0) = b • (a • G0). -/
theorem ecdh_shared_secret_comm {G : Type*} [AddCommGroup G] (G0 : G) (a b : ℤ) :
    a • (b • G0) = b • (a • G0) := by
  rw [← mul_zsmul, ← mul_zsmul, mul_comm]

end R202_1
