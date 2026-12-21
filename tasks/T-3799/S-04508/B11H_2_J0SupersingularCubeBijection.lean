import Mathlib.Tactic.Ring

namespace B11H_2

/-- Universal supersingular `j = 0` divisibility barrier: every odd integer `p ≡ 2 (mod 3)`
    satisfies `6 ∣ (p + 1)` (so `#E(F_p) = p + 1` is always composite for `p > 5`) AND
    `3 * ((2 * p - 1) / 3) = 2 * (p - 1) + 1` (exact cube-root exponent on `F_p^*`). -/
theorem j0_supersingular_div6_and_cuberoot_exp (p : ℕ)
    (hodd : p % 2 = 1) (hmod3 : p % 3 = 2) :
    6 ∣ (p + 1) ∧ 3 * ((2 * p - 1) / 3) = 2 * (p - 1) + 1 := by
  constructor
  · exact ⟨(p + 1) / 6, by omega⟩
  · omega

/-- Exact cube-root bijection on `F_p^*` for supersingular `j = 0` primes `p ≡ 2 (mod 3)`:
    over any `CommMonoid M`, if `a^(p - 1) = 1`, then `(a^((2*p - 1)/3))^3 = a`
    (certifying every `-b ∈ F_p` has a unique cube root, hence `|E[2](F_p)| = 2`). -/
theorem j0_supersingular_cuberoot_inv {M : Type*} [CommMonoid M] (p : ℕ) (a : M)
    (hodd : p % 2 = 1) (hmod3 : p % 3 = 2)
    (hflt : a ^ (p - 1) = 1) :
    (a ^ ((2 * p - 1) / 3)) ^ 3 = a := by
  have hexp : ((2 * p - 1) / 3) * 3 = (p - 1) * 2 + 1 := by
    have := (j0_supersingular_div6_and_cuberoot_exp p hodd hmod3).2
    omega
  rw [← pow_mul, hexp, pow_add, pow_mul, hflt, one_pow, one_mul, pow_one]

end B11H_2
