import Mathlib.Tactic

namespace ECDLP.R274

/-- ECDH shared-secret commutativity and associativity over any `AddCommGroup`. -/
theorem ecdh_commute {G : Type*} [AddCommGroup G]
    (P : G) (a b : ℤ) :
    (a • (b • P) = b • (a • P)) ∧ (a • (b • P) = (a * b) • P) := by
  refine ⟨?_, ?_⟩
  · rw [← mul_zsmul, ← mul_zsmul, mul_comm]
  · rw [← mul_zsmul]

end ECDLP.R274
