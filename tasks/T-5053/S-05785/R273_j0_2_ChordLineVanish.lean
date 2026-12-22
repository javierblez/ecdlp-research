import Mathlib.Tactic

namespace ECDLP.R273J0

/-- Miller addition chord line `L_{T,P}(X, Y) = (xP - xT)*(Y - yT) - (yP - yT)*(X - xT)`
    vanishes at `T`, `P`, and `-(T + P) = (x3, -y3)`. -/
theorem j0_miller_chord_vanish {R : Type*} [CommRing R]
    (xT yT xP yP x3 y3 : R)
    (hch : (xP - xT) * (y3 + yT) = (yP - yT) * (xT - x3)) :
    ((xP - xT) * (yT - yT) - (yP - yT) * (xT - xT) = 0) ∧
    ((xP - xT) * (yP - yT) - (yP - yT) * (xP - xT) = 0) ∧
    ((xP - xT) * (-y3 - yT) - (yP - yT) * (x3 - xT) = 0) := by
  refine ⟨by ring, by ring, ?_⟩
  linear_combination -hch

end ECDLP.R273J0
