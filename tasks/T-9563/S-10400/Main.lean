import Mathlib

/-- Eisenstein norm form N(a,b) = a^2 - a*b + b^2 over the integers. -/
def eisNorm (a b : Int) : Int := a ^ 2 - a * b + b ^ 2

/-- H3 (R977-3): determinant of the omega-rotated GLV basis {(a,b), (-b,a-b)}
    equals eisNorm a b, and the Euclidean norm squared is at most twice it. -/
theorem glv_basis_det_and_norm_bound (a b : Int) :
    a * (a - b) - b * (-b) = eisNorm a b ∧ a ^ 2 + b ^ 2 ≤ 2 * eisNorm a b := by
  constructor
  · unfold eisNorm
    ring
  · unfold eisNorm
    nlinarith [sq_nonneg (a - b)]
