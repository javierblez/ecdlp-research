import Mathlib.Tactic

/-!
# KSS18 (k = 18, j = 0) Cornacchia CM norm identity

The Kachisa-Schaefer-Scott KSS18 family with embedding degree `k = 18` and
CM discriminant `-3` (`j = 0`) has rational polynomials

* `p(x) = P(x) / 21`,
* `t(x) = T(x) / 7`,
* `y(x) = Y(x) / 21`,

where `P`, `T`, and `Y` are the integral polynomials below. Their exact
Cornacchia norm identity is

`28 * P(x) - 3 * T(x)^2 = Y(x)^2`

for every integer `x`. Dividing by `21^2 = 441` and substituting
`P = 21 p`, `T = 7 t`, `Y = 21 y` gives

`4 * p(x) - t(x)^2 = 3 * y(x)^2`.
-/

namespace ECDLP
namespace R389J0

/-- Cleared numerator `P(x) = 21 p(x)` for the KSS18 family. -/
def P (x : ℤ) : ℤ :=
  x ^ 8 + 5 * x ^ 7 + 7 * x ^ 6 + 37 * x ^ 5 + 188 * x ^ 4
    + 259 * x ^ 3 + 343 * x ^ 2 + 1763 * x + 2401

/-- Cleared trace polynomial `T(x) = 7 t(x)` for the KSS18 family. -/
def T (x : ℤ) : ℤ :=
  x ^ 4 + 16 * x + 7

/-- Cleared imaginary norm polynomial `Y(x) = 21 y(x)`. -/
def Y (x : ℤ) : ℤ :=
  5 * x ^ 4 + 14 * x ^ 3 + 94 * x + 259

/-- Exact KSS18 Cornacchia CM norm identity `28 P(x) - 3 T(x)^2 = Y(x)^2`. -/
theorem H1 (x : ℤ) : 28 * P x - 3 * T x ^ 2 = Y x ^ 2 := by
  unfold P T Y
  ring

end R389J0
end ECDLP
