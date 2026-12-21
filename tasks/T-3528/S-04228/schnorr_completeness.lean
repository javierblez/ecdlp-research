import Mathlib

/-- Schnorr completeness identity: `(k + e * x) • G0 = k • G0 + e • (x • G0)`. -/
theorem schnorr_completeness {G : Type*} [AddCommGroup G] (G0 : G) (k e x : ℤ) :
    (k + e * x) • G0 = k • G0 + e • (x • G0) := by
  rw [add_smul, mul_smul]
