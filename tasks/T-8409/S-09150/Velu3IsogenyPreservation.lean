import Mathlib.Tactic

/-!
# T-8409 companion: cleared-denominator Vélu 3-isogeny preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R405J0`
proving `ECDLP.R405J0.H2`: for integers `b, x0, x, y` with `x0^3 = -4*b` and
`y^2 = x^3 + b`, setting `t = x - x0`, `XN = x*t^2 + 6*x0^2*t - 12*b`,
`YN = t^3 - 6*x0^2*t + 24*b`, one has
`y^2 * YN^2 = XN^3 - 30*x0^2*XN*t^4 + 253*b*t^6`.
-/

namespace ECDLP.R405J0

/-- **T-8409 target theorem `ECDLP.R405J0.H2`**: cleared-denominator Vélu
3-isogeny curve-preservation identity for `x0^3 = -4b`. -/
theorem H2 (b x0 x y : ℤ)
    (hx0 : x0 ^ 3 = -4 * b)
    (hy : y ^ 2 = x ^ 3 + b) :
    let t : ℤ := x - x0
    let XN : ℤ := x * t ^ 2 + 6 * x0 ^ 2 * t - 12 * b
    let YN : ℤ := t ^ 3 - 6 * x0 ^ 2 * t + 24 * b
    y ^ 2 * YN ^ 2 =
      XN ^ 3 - 30 * x0 ^ 2 * XN * t ^ 4 + 253 * b * t ^ 6 := by
  intro t XN YN
  dsimp only [t, XN, YN]
  linear_combination
    (24 * b + x ^ 3 - 3 * x ^ 2 * x0 - 3 * x * x0 ^ 2 + 5 * x0 ^ 3) ^ 2 * hy +
    (6 * (96 * b ^ 2 + 8 * b * x ^ 3 + 30 * b * x ^ 2 * x0 -
      132 * b * x * x0 ^ 2 + 94 * b * x0 ^ 3 - 7 * x ^ 6 +
      51 * x ^ 5 * x0 - 152 * x ^ 4 * x0 ^ 2 + 220 * x ^ 3 * x0 ^ 3 -
      147 * x ^ 2 * x0 ^ 4 + 29 * x * x0 ^ 5 + 6 * x0 ^ 6)) * hx0

end ECDLP.R405J0
