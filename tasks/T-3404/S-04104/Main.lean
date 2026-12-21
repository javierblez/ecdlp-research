import Mathlib

theorem sextic_twist_trace_identities {R : Type*} [CommRing R] (t v : R) :
    (2 * t) + (-t + 3 * v) + (-t - 3 * v) = 0 ∧
    (2 * t) ^ 2 + (-t + 3 * v) ^ 2 + (-t - 3 * v) ^ 2 = 6 * (t ^ 2 + 3 * v ^ 2) := by
  constructor <;> ring
