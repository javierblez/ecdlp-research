import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R189_1

/-- In Shoup's Generic Group Model, any collision between two oracle queries
    a1•P + b1•Q = a2•P + b2•Q with Q = x•P yields the linear relation
    ((a1 - a2) + (b1 - b2) * x) • P = 0. -/
theorem ggm_collision_kernel {G : Type*} [AddCommGroup G] (P : G) (x a1 b1 a2 b2 : ℤ)
    (hcoll : a1 • P + b1 • (x • P) = a2 • P + b2 • (x • P)) :
    ((a1 - a2) + (b1 - b2) * x) • P = 0 := by
  have h : (a1 • P + b1 • (x • P)) - (a2 • P + b2 • (x • P)) = 0 := sub_eq_zero.mpr hcoll
  rw [add_zsmul, sub_zsmul, mul_zsmul, sub_zsmul, ← h]
  abel

end R189_1
