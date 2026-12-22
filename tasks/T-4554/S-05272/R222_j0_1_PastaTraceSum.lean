import Mathlib.Tactic

namespace J0PastaTraceSum

theorem pasta_cycle_trace_sum {R : Type*} [CommRing R]
    (p q t t' : R) (hq : q = p + 1 - t) (hp : p = q + 1 - t') :
    t + t' = 2 := by
  linear_combination hq + hp

end J0PastaTraceSum
