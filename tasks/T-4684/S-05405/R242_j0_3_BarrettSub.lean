import Mathlib.Tactic

namespace BarrettCondSub

theorem barrett_cond_sub_shifts {R : Type*} [CommRing R] (x q N : R) :
    (x - q * N) - N = x - (q + 1) * N ∧
    (x - q * N) - 2 * N = x - (q + 2) * N := by
  constructor <;> ring

end BarrettCondSub
