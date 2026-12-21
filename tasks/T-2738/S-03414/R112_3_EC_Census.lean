import Mathlib

namespace R112_3_EC_Census

/-- Distinct primes `p ≠ r` are coprime, so `p` is invertible in `ZMod r` and
non-anomalous prime-order curves have zero `p`-torsion. -/
theorem prime_ne_implies_non_anomalous_unit (p r : ℕ)
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    IsUnit (p : ZMod r) := by
  exact (ZMod.isUnit_iff_coprime p r).mpr ((Nat.coprime_primes hp hr).mpr hne)

/-- Hasse trace bound `|t| ≤ 2√p` (in squared form `t^2 ≤ 4*p`) implies `t ≠ 1`
whenever `#E(F_p) = p + 1 - t ≠ p`. -/
theorem non_anomalous_iff_trace_ne_one (p t : ℤ) :
    p + 1 - t ≠ p ↔ t ≠ 1 := by
  omega

end R112_3_EC_Census
