import Mathlib.Tactic.Ring

namespace R195_1

def mont_X2 (X Z : ℤ) : ℤ := (X ^ 2 - Z ^ 2) ^ 2

/-- Projective degree-4 homogeneity of the Montgomery x-only doubling numerator X2. -/
theorem mont_X2_homog (X Z lam : ℤ) :
    mont_X2 (lam * X) (lam * Z) = lam ^ 4 * mont_X2 X Z := by
  unfold mont_X2
  ring

end R195_1
