import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R212_1

/-- RFC 9497 OPRF server evaluation on a blinded element M = r•P:
    k • (r • P) = (k * r) • P over any AddCommGroup. -/
theorem oprf_blind_eval {G : Type*} [AddCommGroup G] (P : G) (k r : ℤ) :
    k • (r • P) = (k * r) • P := by
  rw [mul_zsmul]

end R212_1
