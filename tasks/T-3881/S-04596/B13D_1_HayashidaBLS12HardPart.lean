import Mathlib.Tactic.Ring

namespace B13D_1

/-- Hayashida-Hayasaka-Teruya (2020) exact `BLS12` final-exponentiation hard-part factorization
    over ANY `CommRing R` (used in production `blst`, `arkworks`, and `gnark`):
    whenever `r = u^4 - u^2 + 1` and `3*p = (u - 1)^2 * r + 3*u`,
    `3 * Φ_12(p) = 3 * (p^4 - p^2 + 1) = ((u - 1)^2 * (p + u) * (p^2 + u^2 - 1) + 3) * r`,
    together with its explicit base-`p` Frobenius expansion. -/
theorem hayashida_bls12_hard_part {R : Type*} [CommRing R] (u p r : R)
    (hr : r = u ^ 4 - u ^ 2 + 1)
    (hp : 3 * p = (u - 1) ^ 2 * r + 3 * u) :
    3 * (p ^ 4 - p ^ 2 + 1) = ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2 - 1) + 3) * r ∧
    3 * (p ^ 4 - p ^ 2 + 1) =
      ((u - 1) ^ 2 * (p ^ 3 + u * p ^ 2 + (u ^ 2 - 1) * p + u * (u ^ 2 - 1)) + 3) * r := by
  have hdiff : 3 * (p - u) = (u - 1) ^ 2 * r := by
    calc 3 * (p - u) = 3 * p - 3 * u := by ring
      _ = ((u - 1) ^ 2 * r + 3 * u) - 3 * u := by rw [hp]
      _ = (u - 1) ^ 2 * r := by ring
  have h1 : 3 * (p ^ 4 - p ^ 2 + 1) = ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2 - 1) + 3) * r := by
    calc 3 * (p ^ 4 - p ^ 2 + 1)
        = (3 * (p - u)) * (p + u) * (p ^ 2 + u ^ 2 - 1) + 3 * (u ^ 4 - u ^ 2 + 1) := by ring
      _ = ((u - 1) ^ 2 * r) * (p + u) * (p ^ 2 + u ^ 2 - 1) + 3 * r := by rw [hdiff, ← hr]
      _ = ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2 - 1) + 3) * r := by ring
  refine ⟨h1, ?_⟩
  rw [h1]
  ring

end B13D_1
