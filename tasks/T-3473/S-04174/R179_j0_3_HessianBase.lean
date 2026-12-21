import Mathlib.Tactic.Ring

namespace R179_j0_3

def hessian (d X Y Z : ℤ) : ℤ := X ^ 3 + Y ^ 3 + Z ^ 3 - 3 * d * X * Y * Z

/-- The neutral element (1,-1,0) and its cyclic 3-torsion shifts lie on every Hessian cubic. -/
theorem hessian_basepoints_on_curve (d : ℤ) :
    hessian d 1 (-1) 0 = 0 ∧ hessian d (-1) 0 1 = 0 ∧ hessian d 0 1 (-1) = 0 := by
  unfold hessian
  refine ⟨by ring, by ring, by ring⟩

end R179_j0_3
