import Mathlib.Tactic.Ring

/-- The 2D Lagrange identity relating the lattice determinant to the Gram norms. -/
theorem glv_2d_lagrange (a b c d : ℤ) :
    (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  ring
