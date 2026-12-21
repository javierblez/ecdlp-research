import Mathlib.Tactic.Ring

namespace R206_j0_3

/-- Conjugate Frobenius satisfies the same characteristic polynomial:
    if pi + pib = t and pi * pib = p in a CommRing, then pib^2 - t*pib + p = 0. -/
theorem frobenius_conj_char {R : Type*} [CommRing R] (pi pib t p : R)
    (ht : pi + pib = t) (hp : pi * pib = p) :
    pib ^ 2 - t * pib + p = 0 := by
  rw [← ht, ← hp]
  ring

end R206_j0_3
