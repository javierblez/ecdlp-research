import Mathlib.Tactic

namespace JouxCyclicSym

theorem joux_cyclic_scalar_sym {R : Type*} [CommRing R] (a b c : R) :
    (a * b) * c = (b * c) * a ∧ (b * c) * a = (c * a) * b := by
  constructor <;> ring

end JouxCyclicSym
