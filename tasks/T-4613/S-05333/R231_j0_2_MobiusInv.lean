import Mathlib.Tactic

namespace BirationalMobiusInv

theorem birational_mobius_roundtrip {R : Type*} [CommRing R] (u : R) :
    (u + 1) + (u - 1) = 2 * u ∧ (u + 1) - (u - 1) = 2 := by
  constructor <;> ring

end BirationalMobiusInv
