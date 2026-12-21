import Mathlib

/-- If `Q = a • G0`, then `b • Q = (a * b) • G0`. -/
theorem cdh_from_ecdlp {G : Type*} [AddCommGroup G] (G0 Q : G) (a b : ℤ)
    (hQ : Q = a • G0) :
    b • Q = (a * b) • G0 := by
  rw [hQ, ← mul_smul, mul_comm b a]
