import Mathlib.Tactic

namespace ECDLP.R274

/-- Maurer-Wolf Square-DH to CDH reduction:
    `((a + b)^2) • P - (a^2) • P - (b^2) • P = (2 * (a * b)) • P`. -/
theorem square_dh_to_cdh {G : Type*} [AddCommGroup G]
    (P : G) (a b : ℤ) :
    ((a + b) ^ 2) • P - (a ^ 2) • P - (b ^ 2) • P = (2 * (a * b)) • P := by
  have h1 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
  rw [h1, add_zsmul, add_zsmul]
  abel

end ECDLP.R274
