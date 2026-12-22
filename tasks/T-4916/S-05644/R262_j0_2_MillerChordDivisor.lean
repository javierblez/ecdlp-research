import Mathlib.Tactic

namespace ECDLP.R262J0

/-- Miller's loop chord-line divisor vanishing at `T`, `Q`, and `-(T + Q)`:
    with `L_ch(x, y) = (xQ - xT)*(y - yT) - (yQ - yT)*(x - xT)`, `(xQ - xT)*lam = yQ - yT`,
    and `y3 = lam*(xT - x3) - yT`, we have `L_ch(xT, yT) = 0`, `L_ch(xQ, yQ) = 0`, and `L_ch(x3, -y3) = 0`. -/
theorem miller_chord_divisor_zeros {R : Type*} [CommRing R]
    (xT yT xQ yQ x3 y3 lam : R)
    (hlam : (xQ - xT) * lam = yQ - yT)
    (hy3 : y3 = lam * (xT - x3) - yT) :
    ((xQ - xT) * (yT - yT) - (yQ - yT) * (xT - xT) = 0) ∧
    ((xQ - xT) * (yQ - yT) - (yQ - yT) * (xQ - xT) = 0) ∧
    ((xQ - xT) * (-y3 - yT) - (yQ - yT) * (x3 - xT) = 0) := by
  refine ⟨by ring, by ring, ?_⟩
  linear_combination -(xQ - xT) * hy3 - (xT - x3) * hlam

end ECDLP.R262J0
