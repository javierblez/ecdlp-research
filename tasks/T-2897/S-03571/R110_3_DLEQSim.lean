import Mathlib

namespace T0104_R110_3

/-- Chaum-Pedersen DLEQ Honest-Verifier Zero-Knowledge (HVZK) simulator transcript validity:
Without knowing the secret witness `x`, choosing random `(e, s)` and setting
`A = s • P - e • X` and `B = s • H - e • Y` produces an accepting transcript
`s • P = A + e • X ∧ s • H = B + e • Y` in any `AddCommGroup`. -/
theorem dleq_hvzk_simulator {G : Type*} [AddCommGroup G] (P H X Y A B : G) (e s : ℤ)
    (hA : A = s • P - e • X) (hB : B = s • H - e • Y) :
    s • P = A + e • X ∧ s • H = B + e • Y := by
  constructor
  · rw [hA]; abel
  · rw [hB]; abel

end T0104_R110_3
