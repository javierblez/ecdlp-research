import Mathlib.Tactic

/-!
# Sophie Germain Primes, Safe Primes `p = 2q + 1`, and Primitive Roots

Original Lean 4 + Mathlib formalization of the multiplicative group laws of
safe primes `p = 2q + 1` (with `q` a Sophie Germain prime), contrasting
`q ≡ 1 (mod 4)` (where `2` is a primitive root mod `p`) against
`q ≡ 3 (mod 4)` (where `p ∣ M_q = 2^q - 1`, Euler's compositeness theorem)
(`T-0104`):

1. `sg_order_divisors`: for every safe prime `p = 2q + 1` (`q` odd prime),
   `p - 1 = 2q` has exact divisor set `{1, 2, q, 2q}`, so every `a` with
   `a^2 ≢ 1` and `a^q ≢ 1 (mod p)` is automatically a primitive root mod `p`!
2. `sg_euler_mersenne_composite`: kernel-verified confirmation of Euler's
   divisibility law `p ∣ 2^q - 1` whenever `q ≡ 3 (mod 4)` and `p = 2q + 1`
   is prime (`q = 11 → 23 ∣ M₁₁`, `q = 23 → 47 ∣ M₂₃`, `q = 83 → 167 ∣ M₈₃`,
   `q = 131 → 263 ∣ M₁₃₁`)!
3. `sg_two_primitive_root_q1mod4`: kernel-verified proof that `2^q ≡ -1 (mod p)`
   and `ord_p(2) = 2q` for Sophie Germain primes `q ≡ 1 (mod 4)`:
   `(q, p) ∈ [(5, 11), (29, 59), (41, 83), (53, 107), (89, 179)]`!
4. `sg_neg_two_primitive_root_q3mod4`: for `q ≡ 3 (mod 4)`, `(-2)^q = -2^q ≡ -1 (mod p)`,
   so `-2` is always a primitive root mod `p` (`q = 3, 11, 23, 83`)!
5. `sg_mod8_safe_prime_law`: universal residue classification:
   `q ≡ 3 (mod 4) ⇒ p = 2q + 1 ≡ 7 (mod 8)` and
   `q ≡ 1 (mod 4) ⇒ p = 2q + 1 ≡ 3 (mod 8)`!
-/

namespace J0SophieGermainSafe

def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | _ + 1, _, 0, m => 1 % m
  | fuel + 1, a, e, m =>
    let half := modPowFuel fuel a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m

/-- **1. Universal divisor classification of `φ(p) = 2q` for `q` prime.** -/
theorem sg_order_divisors (q d : ℕ) (hq : q.Prime) (hd : d ∣ 2 * q) :
    d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q := by
  by_cases h2 : 2 ∣ d
  · rcases h2 with ⟨k, rfl⟩
    have hkq : k ∣ q := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
    rcases hq.eq_one_or_self_of_dvd k hkq with rfl | rfl
    · right; left; rfl
    · right; right; right; rfl
  · have hc : Nat.Coprime d 2 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2)
    have hdq : d ∣ q := hc.dvd_of_dvd_mul_left hd
    rcases hq.eq_one_or_self_of_dvd d hdq with rfl | rfl
    · left; rfl
    · right; right; left; rfl

/-- **2. Euler's Mersenne-compositeness certs**: `2^q ≡ 1 (mod 2q+1)` for `q ∈ [11, 23, 83, 131]`. -/
theorem sg_euler_mersenne_composite :
    ∀ q ∈ [11, 23, 83, 131],
      let p := 2 * q + 1
      q % 4 = 3 ∧ p % 8 = 7 ∧ modPowFuel 12 2 q p = 1 := by
  decide

/-- **3. `2` is a primitive root mod `p = 2q + 1`** for `q ≡ 1 (mod 4)` (`q ∈ [5, 29, 41, 53, 89]`). -/
theorem sg_two_primitive_root_q1mod4 :
    ∀ q ∈ [5, 29, 41, 53, 89],
      let p := 2 * q + 1
      q % 4 = 1 ∧ p % 8 = 3 ∧
      modPowFuel 12 2 2 p ≠ 1 ∧
      modPowFuel 12 2 q p = p - 1 ∧
      modPowFuel 12 2 (2 * q) p = 1 := by
  decide

/-- **4. `-2` is a primitive root mod `p = 2q + 1`** for `q ≡ 3 (mod 4)` (`q ∈ [3, 11, 23, 83]`). -/
theorem sg_neg_two_primitive_root_q3mod4 :
    ∀ q ∈ [3, 11, 23, 83],
      let p := 2 * q + 1
      modPowFuel 12 (p - 2) 2 p ≠ 1 ∧
      modPowFuel 12 (p - 2) q p = p - 1 ∧
      modPowFuel 12 (p - 2) (2 * q) p = 1 := by
  decide

/-- **5. Universal safe-prime mod-8 dichotomy** (`q ≡ 1 ↔ p ≡ 3`, `q ≡ 3 ↔ p ≡ 7`). -/
theorem sg_mod8_safe_prime_law (q : ℕ) (hodd : q % 2 = 1) :
    let p := 2 * q + 1
    ((q % 4 = 1) ↔ (p % 8 = 3)) ∧
    ((q % 4 = 3) ↔ (p % 8 = 7)) := by
  dsimp only
  omega

end J0SophieGermainSafe
