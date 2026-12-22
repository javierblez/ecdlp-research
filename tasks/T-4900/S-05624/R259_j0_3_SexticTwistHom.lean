import Mathlib.Tactic

namespace ECDLP.R259J0

/-- Group-homomorphism chord-slope preservation for the M-type sextic twist `psi(x', y') = (x'*w^2, y'*w^3)`:
    if `(x2' - x1') * lam' = y2' - y1'` and `x3' = lam'^2 - x1' - x2'`,
    then `lam = lam' * w` satisfies `(x2'*w^2 - x1'*w^2) * lam = y2'*w^3 - y1'*w^3`
    and `lam^2 - x1'*w^2 - x2'*w^2 = x3' * w^2`. -/
theorem sextic_twist_chord_hom {R : Type*} [CommRing R]
    (x1' y1' x2' y2' x3' lam' w : R)
    (hlam : (x2' - x1') * lam' = y2' - y1')
    (hx3 : x3' = lam' ^ 2 - x1' - x2') :
    ((x2' * w ^ 2 - x1' * w ^ 2) * (lam' * w) = y2' * w ^ 3 - y1' * w ^ 3) ∧
    ((lam' * w) ^ 2 - x1' * w ^ 2 - x2' * w ^ 2 = x3' * w ^ 2) := by
  refine ⟨?_, ?_⟩
  · linear_combination w ^ 3 * hlam
  · linear_combination -w ^ 2 * hx3

end ECDLP.R259J0
