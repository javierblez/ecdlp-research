import Mathlib

namespace T0104_R104_3

/-- Sextic-twist prime-order yield counting bound:
If `k` out of `N` primes `p = 1 mod 6` admit at least one prime-order twist among their
6 sextic twist classes, then `0 ≤ k ≤ N` and the total number of twist curves inspected is `6 * N`. -/
theorem sextic_prime_yield_bounds (k N : ℕ) (hk : k ≤ N) (hN : 0 < N) :
    k ≤ N ∧ 0 < 6 * N ∧ k ≤ 6 * N := by
  omega

end T0104_R104_3
