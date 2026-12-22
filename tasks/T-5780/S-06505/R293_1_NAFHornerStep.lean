import Mathlib.Tactic

namespace ECDLP.R293

/-- Non-Adjacent Form (NAF) signed-binary Horner step `(2 * k + d) • P = 2 • (k • P) + d • P`. -/
theorem naf_horner_step {G : Type*} [AddCommGroup G]
    (P : G) (k d : ℤ) :
    (2 * k + d) • P = (2 : ℤ) • (k • P) + d • P := by
  rw [add_zsmul, mul_zsmul]

end ECDLP.R293
