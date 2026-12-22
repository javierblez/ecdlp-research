import Mathlib.Tactic

namespace ECDLP.R250J0

/-- Eisenstein norm divisibility for GLV kernel vectors:
    if `a1 + b1 * lam = c1 * n` and `lam^2 + lam + 1 = s * n`,
    then the Eisenstein norm `a1^2 - a1*b1 + b1^2` is an exact multiple of `n`:
    `a1^2 - a1*b1 + b1^2 = (c1 * (a1 - b1 - b1 * lam) + b1^2 * s) * n`. -/
theorem glv_eisenstein_norm_div {R : Type*} [CommRing R]
    (a1 b1 lam c1 s n : R)
    (hv1 : a1 + b1 * lam = c1 * n)
    (hchar : lam ^ 2 + lam + 1 = s * n) :
    a1 ^ 2 - a1 * b1 + b1 ^ 2 = (c1 * (a1 - b1 - b1 * lam) + b1 ^ 2 * s) * n := by
  linear_combination (a1 - b1 - b1 * lam) * hv1 + b1 ^ 2 * hchar

end ECDLP.R250J0
