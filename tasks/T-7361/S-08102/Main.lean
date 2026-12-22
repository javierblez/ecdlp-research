import Mathlib

/-!
# `ECDLP.R352J0.H2` - Jacobian CM `omega`-preservation

In Jacobian coordinates on `Y^2 = X^3 + b Z^6`, multiplication of `X` by a cube
root of unity `omega` preserves the curve equation. If `Y^2 = X^3 + b Z^6` and
`omega^3 - 1 = q p`, then `Y^2 - ((omega X)^3 + b Z^6) = -(q X^3) p`.
-/

namespace ECDLP
namespace R352J0

/-- `ECDLP.R352J0.H2`: if `Y^2 = X^3 + b Z^6` and `omega^3 - 1 = q p`, then
`Y^2 - ((omega X)^3 + b Z^6) = -(q X^3) p`. -/
theorem H2 (X Y Z b omega q p : ℤ)
    (hY : Y ^ 2 = X ^ 3 + b * Z ^ 6)
    (hω : omega ^ 3 - 1 = q * p) :
    Y ^ 2 - ((omega * X) ^ 3 + b * Z ^ 6) = -(q * X ^ 3) * p := by
  have hω3 : omega ^ 3 = q * p + 1 := by omega
  rw [hY]
  rw [mul_pow]
  rw [hω3]
  ring

end R352J0
end ECDLP
