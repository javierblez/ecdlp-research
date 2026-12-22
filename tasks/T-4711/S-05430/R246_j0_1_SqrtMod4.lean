import Mathlib.Tactic

namespace ECDLP.R246J0

/-- Direct square-root formula for primes `p = 4*k + 3`:
    over any CommRing R, if `a^(2*k + 1) = 1` (Euler's quadratic-residue criterion),
    then `(a^(k + 1))^2 = a`. -/
theorem sqrt_mod4_direct {R : Type*} [CommRing R]
    (a : R) (k : ℕ)
    (hqr : a ^ (2 * k + 1) = 1) :
    (a ^ (k + 1)) ^ 2 = a := by
  have hexp : (a ^ (k + 1)) ^ 2 = a ^ (2 * k + 1) * a := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  rw [hexp, hqr, one_mul]

end ECDLP.R246J0
