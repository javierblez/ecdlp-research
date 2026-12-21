import Mathlib

theorem chaumPedersenSimulatorValid
    {G : Type*} [AddCommGroup G] (P H Y Z : G) (c s : ℤ) :
    let A := s • P - c • Y
    let B := s • H - c • Z
    s • P = A + c • Y ∧ s • H = B + c • Z := by
  dsimp
  constructor <;> abel
