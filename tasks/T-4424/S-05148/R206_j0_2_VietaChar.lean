import Mathlib.Tactic.Ring

namespace R206_j0_2

/-- Vieta trace/norm duality: if pi + pib = t and pi * pib = p in a CommRing,
    then pi^2 - t*pi + p = 0. -/
theorem frobenius_vieta_char {R : Type*} [CommRing R] (pi pib t p : R)
    (ht : pi + pib = t) (hp : pi * pib = p) :
    pi ^ 2 - t * pi + p = 0 := by
  rw [← ht, ← hp]
  ring

end R206_j0_2
