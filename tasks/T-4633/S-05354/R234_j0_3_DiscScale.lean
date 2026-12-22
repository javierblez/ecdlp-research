import Mathlib.Tactic

namespace DiscIsoScale

def disc {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

theorem disc_iso_scale {R : Type*} [CommRing R] (u a b : R) :
    disc (u ^ 4 * a) (u ^ 6 * b) = u ^ 12 * disc a b := by
  unfold disc
  ring

end DiscIsoScale
