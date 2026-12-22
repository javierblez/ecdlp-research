import Mathlib

/-- If `s • R = z • G0 + r • Q`, then the negated scalars and point satisfy the same equation. -/
theorem ecdsa_malleability_neg {G : Type*} [AddCommGroup G]
    (s r z : ℤ) (R G0 Q : G)
    (h : s • R = z • G0 + r • Q) :
    (-s) • (-R) = z • G0 + r • Q := by
  calc
    (-s) • (-R) = s • R := by
      rw [neg_smul, smul_neg, neg_neg]
    _ = z • G0 + r • Q := h
