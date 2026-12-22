import Mathlib.Tactic

namespace ECDLP.R288

/-- Exact Bézout CRT recombination for Pohlig-Hellman coprime prime-power factors. -/
theorem ph_crt_recombine (k1 k2 m1 m2 e1 e2 : ℤ)
    (hbez : e1 * m2 + e2 * m1 = 1) :
    (k1 * e1 * m2 + k2 * e2 * m1) - k1 = m1 * ((k2 - k1) * e2) ∧
    (k1 * e1 * m2 + k2 * e2 * m1) - k2 = m2 * ((k1 - k2) * e1) := by
  constructor
  · linear_combination k1 * hbez
  · linear_combination k2 * hbez

end ECDLP.R288
