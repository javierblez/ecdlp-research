import Mathlib.Tactic

namespace J0DiscSpec

def disc {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

theorem disc_j0_spec {R : Type*} [CommRing R] (b : R) :
    disc 0 b = -432 * b ^ 2 := by
  unfold disc
  ring

end J0DiscSpec
