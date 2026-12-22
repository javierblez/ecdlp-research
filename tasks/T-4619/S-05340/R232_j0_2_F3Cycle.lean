import Mathlib.Tactic

namespace J0SemaevF3Cycle

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
  (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

theorem semaev_f3_cycle_sym {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x2 x3 x1 := by
  unfold f3
  ring

end J0SemaevF3Cycle
