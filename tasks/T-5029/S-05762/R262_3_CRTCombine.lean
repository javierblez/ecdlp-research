import Mathlib.Tactic

namespace ECDLP.R262

/-- Exact two-modulus Chinese Remainder Theorem reconstruction identity:
    if `m1 * u + m2 * v = 1`, `k = k1 + m1 * q1`, and `k = k2 + m2 * q2`,
    then `k - (k1 * m2 * v + k2 * m1 * u) = m1 * m2 * (q1 * v + q2 * u)`. -/
theorem pohlig_crt_combine {R : Type*} [CommRing R]
    (k k1 k2 m1 m2 q1 q2 u v : R)
    (hbez : m1 * u + m2 * v = 1)
    (h1 : k = k1 + m1 * q1)
    (h2 : k = k2 + m2 * q2) :
    k - (k1 * m2 * v + k2 * m1 * u) = m1 * m2 * (q1 * v + q2 * u) := by
  linear_combination (m2 * v) * h1 + (m1 * u) * h2 - k * hbez

end ECDLP.R262
