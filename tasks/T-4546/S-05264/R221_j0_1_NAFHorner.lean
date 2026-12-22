import Mathlib.Tactic

namespace J0NAFHorner

theorem naf_horner_step {G : Type*} [AddCommGroup G] (a d : ℤ) (G0 : G) :
    (2 : ℤ) • (a • G0) + d • G0 = (2 * a + d) • G0 := by
  rw [← mul_zsmul, ← add_zsmul]

end J0NAFHorner
