import Mathlib.Tactic.Ring

namespace R214_j0_3

/-- Montgomery representation preserves addition over any CommRing:
    a * Rd + b * Rd = (a + b) * Rd. -/
theorem montgomery_add_hom {R : Type*} [CommRing R] (a b Rd : R) :
    a * Rd + b * Rd = (a + b) * Rd := by
  ring

end R214_j0_3
