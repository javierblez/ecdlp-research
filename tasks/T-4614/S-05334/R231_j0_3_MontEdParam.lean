import Mathlib.Tactic

namespace BirationalParamRel

theorem birational_param_rel {R : Type*} [CommRing R] (A : R) :
    (A + 2) - (A - 2) = 4 ∧ (A + 2) + (A - 2) = 2 * A := by
  constructor <;> ring

end BirationalParamRel
