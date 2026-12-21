import Mathlib

def mont_Z2 (A X Z : ℤ) : ℤ :=
  4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2)

theorem mont_Z2_homogeneous (A X Z lam : ℤ) :
    mont_Z2 A (lam * X) (lam * Z) = lam ^ 4 * mont_Z2 A X Z := by
  unfold mont_Z2
  ring
