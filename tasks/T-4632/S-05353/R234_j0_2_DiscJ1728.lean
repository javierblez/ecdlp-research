import Mathlib.Tactic

namespace J1728DiscSpec

def disc {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

theorem disc_j1728_spec {R : Type*} [CommRing R] (a : R) :
    disc a 0 = -64 * a ^ 3 := by
  unfold disc
  ring

end J1728DiscSpec
