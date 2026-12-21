import Mathlib

namespace R88_3_EC_TwistCensus

/-- Cofactor obstruction for composite twist orders: if `h > 1` and `r > 1`, then
`h * r` is strictly larger than both `h` and `r`, so `h * r` is not prime. -/
theorem composite_cofactor_not_prime (h r : ℕ) (hh : 1 < h) (hr : 1 < r) :
    ¬ (h * r).Prime :=
  Nat.not_prime_mul (by omega) (by omega)

/-- Exact prime-order twist condition: `#E(F_p) = h * r` with `h = 1` equals `r`. -/
theorem cofactor_one_eq_order (r : ℕ) : 1 * r = r := one_mul r

end R88_3_EC_TwistCensus
