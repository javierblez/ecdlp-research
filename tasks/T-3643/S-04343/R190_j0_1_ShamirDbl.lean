import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R190_j0_1

/-- Simultaneous doubling invariant in Shamir's trick for 2D GLV scalar multiplication:
    2 • (a • P + b • Q) = (2 * a) • P + (2 * b) • Q. -/
theorem shamir_simultaneous_double {G : Type*} [AddCommGroup G] (P Q : G) (a b : ℤ) :
    (2 : ℤ) • (a • P + b • Q) = (2 * a) • P + (2 * b) • Q := by
  rw [zsmul_add, mul_zsmul, mul_zsmul]

end R190_j0_1
