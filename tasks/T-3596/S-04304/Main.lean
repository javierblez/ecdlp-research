import Mathlib

namespace GlvLattice

/-- 2D Cauchy-Schwarz inequality over the integers, via Lagrange's identity. -/
theorem glv_2d_cauchy_schwarz (a b c d : ℤ) :
    (a * c + b * d)^2 ≤ (a^2 + b^2) * (c^2 + d^2) := by
  have h : (a^2 + b^2) * (c^2 + d^2) - (a * c + b * d)^2 = (a * d - b * c)^2 := by
    ring
  have hsq : 0 ≤ (a * d - b * c)^2 := sq_nonneg _
  linarith

end GlvLattice
