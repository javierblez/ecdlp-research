import Mathlib.Tactic

namespace ECDLP.R255J0

/-- Montgomery domain conversion round-trip:
    given `R_base * R_inv = 1 + s * n` and `a_bar = a * R_base + c1 * n`,
    un-Montgomerizing via `a_bar * R_inv` satisfies `a_bar * R_inv - a = (a * s + c1 * R_inv) * n`. -/
theorem montgomery_round_trip {R : Type*} [CommRing R]
    (a a_bar c1 s n R_base R_inv : R)
    (hinv : R_base * R_inv = 1 + s * n)
    (hab : a_bar = a * R_base + c1 * n) :
    a_bar * R_inv - a = (a * s + c1 * R_inv) * n := by
  linear_combination R_inv * hab + a * hinv

end ECDLP.R255J0
