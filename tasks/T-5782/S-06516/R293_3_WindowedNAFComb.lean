import Mathlib.Tactic

namespace ECDLP.R293

/-- Windowed w-NAF Horner step with digit split `(w * k + (d1 + d2)) • P = w • (k • P) + d1 • P + d2 • P`. -/
theorem naf_window_step {G : Type*} [AddCommGroup G]
    (P : G) (k w d1 d2 : ℤ) :
    (w * k + (d1 + d2)) • P = w • (k • P) + d1 • P + d2 • P := by
  rw [add_zsmul, add_zsmul, mul_zsmul, add_assoc]

end ECDLP.R293
