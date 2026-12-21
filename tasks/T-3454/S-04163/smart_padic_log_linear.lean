import Mathlib

/-- If the lifted logarithms satisfy `psiQ = k * psiP`, the linearity residual vanishes. -/
theorem smart_padic_log_linear (psiP psiQ k : Int) (h : psiQ = k * psiP) :
    psiQ - k * psiP = 0 := by
  rw [h]
  ring

/-- A nonzero lifted generator logarithm determines the scalar uniquely. -/
theorem smart_padic_log_unique (psiP psiQ k1 k2 : Int)
    (hP : psiP ≠ 0) (h1 : psiQ = k1 * psiP) (h2 : psiQ = k2 * psiP) :
    k1 = k2 := by
  have hdiff : (k1 - k2) * psiP = 0 := by
    calc
      (k1 - k2) * psiP = k1 * psiP - k2 * psiP := by ring
      _ = psiQ - psiQ := by rw [← h1, ← h2]
      _ = 0 := by ring
  have hk : k1 - k2 = 0 := (mul_eq_zero.mp hdiff).resolve_right hP
  exact sub_eq_zero.mp hk
