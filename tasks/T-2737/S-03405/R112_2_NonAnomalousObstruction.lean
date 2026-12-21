import Mathlib

namespace R112_2_NonAnomalousObstruction

/-- Non-anomalous `p`-torsion vanishing: when `Nat.Coprime p r` (in particular, any
prime-order curve with `#E(F_p) = r ≠ p`), multiplication by `p` is injective on `ZMod r`:
`(p : ZMod r) * x = 0 → x = 0`. Hence the Smart `p`-adic reduction kernel cannot capture `E(F_p)`. -/
theorem non_anomalous_p_torsion_trivial (p r : ℕ) (hcop : Nat.Coprime p r)
    (x : ZMod r) (hx : (p : ZMod r) * x = 0) :
    x = 0 := by
  have hu : IsUnit (p : ZMod r) := (ZMod.isUnit_iff_coprime p r).mpr hcop
  have h0 : (p : ZMod r) * x = (p : ZMod r) * 0 := by simpa using hx
  exact hu.mul_left_cancel h0

/-- Distinct primes are coprime: for prime `p` and prime `r` with `p ≠ r`, `Nat.Coprime p r`. -/
theorem distinct_primes_coprime (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    Nat.Coprime p r :=
  (Nat.coprime_primes hp hr).mpr hne

/-- Trace characterization of anomalous curves: `#E(F_p) = p + 1 - t = p ↔ t = 1` (in `ℤ`). -/
theorem anomalous_iff_trace_one (p t : ℤ) :
    p + 1 - t = p ↔ t = 1 := by
  omega

end R112_2_NonAnomalousObstruction
