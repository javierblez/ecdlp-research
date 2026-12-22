import Mathlib.Tactic

namespace ECDLP.R261J0

/-- Barrett reduction remainder congruence:
    given `r = x - q_hat * n` and `x = q_true * n + rem`,
    we have `x - r = q_hat * n` and `r - rem = (q_true - q_hat) * n`. -/
theorem barrett_remainder_cong {R : Type*} [CommRing R]
    (x r rem q_hat q_true n : R)
    (hr : r = x - q_hat * n)
    (hx : x = q_true * n + rem) :
    (x - r = q_hat * n) ∧ (r - rem = (q_true - q_hat) * n) := by
  refine ⟨?_, ?_⟩
  · linear_combination -hr
  · linear_combination hr + hx

end ECDLP.R261J0
