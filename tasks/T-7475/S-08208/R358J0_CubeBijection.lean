import Mathlib.Tactic

namespace ECDLP.R358J0

/-- `ECDLP.R358J0.H1`: for `p = 3m + 2`, the Bézout identity
`3 (2m + 1) - 2 (p - 1) = 1` for the cube map inverse exponent `2m + 1`. -/
theorem H1 (m : ℤ) :
    3 * (2 * m + 1) - 2 * ((3 * m + 2) - 1) = 1 := by
  ring

/-- Rewritten positive form of the Bézout identity. -/
theorem cube_bezout (m : ℤ) :
    3 * (2 * m + 1) = 2 * ((3 * m + 2) - 1) + 1 := by
  ring

end ECDLP.R358J0
