/-
T-7482 (J0-PseudoMersenne.1, reduction R890).

Two-step Crandall folding for a pseudo-Mersenne modulus p = B - c.
Starting from an integer x = q1 * B + r1, the first fold replaces x by
y = q1 * c + r1, and writing y = q2 * B + r2, the second fold replaces y
by z = q2 * c + r2.  Both folds preserve the residue modulo B - c, hence

    (B - c) | (x - z).

The identity is purely integral and division-free.
-/

import Mathlib

namespace ECDLP
namespace R359J0

/-- `ECDLP.R359J0.H1`: two-step Crandall folding preserves the exact
residue modulo `p = B - c`.  If `x = q1 * B + r1` and the first fold
`y = q1 * c + r1` is written as `y = q2 * B + r2`, then the second fold
`z = q2 * c + r2` satisfies `B - c ∣ x - z`, with the explicit quotient
`q1 + q2`. -/
theorem H1 (B c x q1 r1 q2 r2 : ℤ)
    (hx : x = q1 * B + r1)
    (hfold : q1 * c + r1 = q2 * B + r2) :
    B - c ∣ x - (q2 * c + r2) := by
  refine ⟨q1 + q2, ?_⟩
  rw [hx]
  linarith [hfold]

end R359J0
end ECDLP
