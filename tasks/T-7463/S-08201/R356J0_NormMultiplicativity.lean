import Mathlib.Tactic

namespace ECDLP.R356J0

/-- Eisenstein norm `N(a + bω) = a² - ab + b²` for `ω² + ω + 1 = 0`. -/
def eNorm (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- Multiplication in `ℤ[ω]`: `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`. -/
def eMul (a b c d : ℤ) : ℤ × ℤ :=
  (a * c - b * d, a * d + b * c - b * d)

/-- `ECDLP.R356J0.H1`: the Eisenstein norm `N(a + bω) = a² - ab + b²`
is multiplicative for all integers `a,b,c,d`. -/
theorem H1 (a b c d : ℤ) :
    eNorm (eMul a b c d).1 (eMul a b c d).2 = eNorm a b * eNorm c d := by
  unfold eNorm eMul
  ring

/-- Named multiplicativity form for downstream use. -/
theorem norm_mul (a b c d : ℤ) :
    eNorm (eMul a b c d).1 (eMul a b c d).2 = eNorm a b * eNorm c d :=
  H1 a b c d

/-- Norm of `π - 1` for `π = a + bω`: `N(π - 1) = p + 1 - tr(π)`
when `N(π) = p`; explicitly `N(a - 1 + bω) = N(a + bω) - (2a - b) + 1`. -/
theorem norm_sub_one (a b : ℤ) :
    eNorm (a - 1) b = eNorm a b - (2 * a - b) + 1 := by
  unfold eNorm
  ring

end ECDLP.R356J0
