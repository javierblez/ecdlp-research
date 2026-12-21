import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B06C_1

/-- Maurer-Wolf 3-query Square-DH to CDH reduction:
    given `S_a = a^2•P`, `S_b = b^2•P`, `S_ab = (a+b)^2•P`, we obtain `(2*a*b)•P = S_ab - S_a - S_b`. -/
theorem cdh_from_three_sqdh {G : Type*} [AddCommGroup G] (P : G) (a b : ℤ) :
    ((a + b) ^ 2) • P - (a ^ 2) • P - (b ^ 2) • P = (2 * a * b) • P := by
  simp only [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
  congr 1
  ring

/-- Maurer-Wolf 2-query symmetric Square-DH to CDH reduction:
    `((a + b)^2)•P - ((a - b)^2)•P = (4 * a * b)•P`. -/
theorem cdh_from_two_sqdh {G : Type*} [AddCommGroup G] (P : G) (a b : ℤ) :
    ((a + b) ^ 2) • P - ((a - b) ^ 2) • P = (4 * a * b) • P := by
  simp only [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
  congr 1
  ring

/-- Square-DH shift identity: `((a + 1)^2)•P - (a^2)•P - P = (2*a)•P`. -/
theorem sqdh_unit_shift {G : Type*} [AddCommGroup G] (P : G) (a : ℤ) :
    ((a + 1) ^ 2) • P - (a ^ 2) • P - (1 : ℤ) • P = (2 * a) • P := by
  simp only [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
  congr 1
  ring

end B06C_1
