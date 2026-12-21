import Mathlib.Tactic.NormNum

namespace B06F_2

/-- Powers of 2 modulo 3 alternate strictly by exponent parity: `2^(2m) % 3 = 1` and `2^(2m+1) % 3 = 2`. -/
theorem pow2_even_mod3 : ∀ m : ℕ, (2 ^ (2 * m)) % 3 = 1
  | 0 => by norm_num
  | m + 1 => by
    have ih := pow2_even_mod3 m
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, pow_add, Nat.mul_comm]
      norm_num
    rw [hpow, Nat.mul_mod, ih]

theorem pow2_odd_mod3 (m : ℕ) : (2 ^ (2 * m + 1)) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow2_even_mod3 m]

/-- Ordinary `j = 0` pseudo-Mersenne criterion for even exponents `k = 2m`:
    `p = 2^(2m) - c` satisfies `p ≡ 1 (mod 3)` iff `c ≡ 0 (mod 3)`. -/
theorem pseudo_mersenne_even_mod3_iff (m : ℕ) (c : ℤ) :
    ((2 : ℤ) ^ (2 * m) - c) % 3 = 1 ↔ c % 3 = 0 := by
  have h2 : ((2 : ℤ) ^ (2 * m)) % 3 = 1 := by
    have := pow2_even_mod3 m
    exact_mod_cast this
  omega

/-- Exact secp256k1 prime congruence certificate (`p = 2^256 - 2^32 - 977`):
    `p % 3 = 1` (ordinary `j = 0` curve with CM by `ℤ[ω]`) and `p % 4 = 3` (`(p+1)/4` sqrt decompression). -/
theorem secp256k1_prime_mod3_mod4 :
    ((2 : ℤ) ^ 256 - 2 ^ 32 - 977) % 3 = 1 ∧
    ((2 : ℤ) ^ 256 - 2 ^ 32 - 977) % 4 = 3 := by
  constructor <;> norm_num

end B06F_2
