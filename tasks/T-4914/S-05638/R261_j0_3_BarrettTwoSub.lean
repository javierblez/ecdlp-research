import Mathlib.Tactic

namespace ECDLP.R261J0

/-- Constant-time two-subtraction canonicalization congruence for Barrett reduction:
    given `r0 = x - q_hat * n`, `r1 = r0 - n`, and `r2 = r1 - n`,
    both conditional subtractions preserve congruence modulo `n`. -/
theorem barrett_two_sub_cong {R : Type*} [CommRing R]
    (x r0 r1 r2 q_hat n : R)
    (hr0 : r0 = x - q_hat * n)
    (hr1 : r1 = r0 - n)
    (hr2 : r2 = r1 - n) :
    (x - r1 = (q_hat + 1) * n) ∧ (x - r2 = (q_hat + 2) * n) := by
  refine ⟨?_, ?_⟩
  · linear_combination -hr0 - hr1
  · linear_combination -hr0 - hr1 - hr2

end ECDLP.R261J0
