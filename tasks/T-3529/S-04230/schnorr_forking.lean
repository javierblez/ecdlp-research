import Mathlib

/-- Two Schnorr equations with the same commitment subtract to `(s1 - s2) • G0 = (e1 - e2) • Y`. -/
theorem schnorr_forking_extraction {G : Type*} [AddCommGroup G] (G0 R Y : G) (s1 s2 e1 e2 : ℤ)
    (h1 : s1 • G0 = R + e1 • Y) (h2 : s2 • G0 = R + e2 • Y) :
    (s1 - s2) • G0 = (e1 - e2) • Y := by
  rw [sub_smul, sub_smul, h1, h2]
  abel
