import Mathlib.Tactic

namespace ECDLP.R255J0

/-- Montgomery multiplication domain closure:
    if `a_bar = a * R_base - k1 * n`, `b_bar = b * R_base - k2 * n`, and
    `res * R_base = a_bar * b_bar + m * n`, then
    `res * R_base - (a * b * R_base) * R_base = (m - k1 * b_bar - k2 * a * R_base) * n`. -/
theorem montgomery_mul_closure {R : Type*} [CommRing R]
    (a b a_bar b_bar res k1 k2 m n R_base : R)
    (ha : a_bar = a * R_base - k1 * n)
    (hb : b_bar = b * R_base - k2 * n)
    (hres : res * R_base = a_bar * b_bar + m * n) :
    res * R_base - (a * b * R_base) * R_base = (m - k1 * b_bar - k2 * a * R_base) * n := by
  linear_combination hres + b_bar * ha + a * R_base * hb

end ECDLP.R255J0
