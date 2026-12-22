import Mathlib.Tactic

namespace ECDLP.R265

/-- Signed NAF consecutive-ones run recoding:
    `(2 * (2 * a + 1) + 1) • P = (4 * (a + 1)) • P - P`, replacing two adjacent
    additions with a single subtraction and higher carry. -/
theorem naf_run_recode {G : Type*} [AddCommGroup G]
    (P : G) (a : ℤ) :
    (2 * (2 * a + 1) + 1) • P = (4 * (a + 1)) • P - P := by
  have h : 2 * (2 * a + 1) + 1 = 4 * (a + 1) - 1 := by ring
  rw [h, sub_zsmul, one_zsmul, sub_eq_add_neg]

end ECDLP.R265
