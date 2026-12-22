import Mathlib.Tactic

namespace FROSTLagrange2of3

theorem frost_2of3_lagrange {R : Type*} [CommRing R] (s a : R) :
    2 * (s + a) - (s + 2 * a) = s := by
  ring

end FROSTLagrange2of3
