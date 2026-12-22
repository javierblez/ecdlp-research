import Mathlib.Tactic

namespace JouxCollapse

theorem joux_bilinear_collapse {G : Type*} [AddCommGroup G]
    (a b c : ℤ) (G0 : G) :
    (a * b) • (c • G0) = (a * b * c) • G0 := by
  rw [← mul_zsmul]

end JouxCollapse
