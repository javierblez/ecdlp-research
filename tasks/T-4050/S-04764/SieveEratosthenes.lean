import Mathlib.Tactic

/-!
# Sieve of Eratosthenes & Wheel-Factorization Inclusion-Exclusion Laws (D-07/D-03)

Original Lean 4 + Mathlib formalization of the exact composite-factor cutoff
and primorial wheel-sieve inclusion-exclusion identities (`T-0001`):

1. `sieve_composite_has_sqrt_factor`: every composite integer `n ≥ 2` has a
   prime factor `p` with **`p * p ≤ n`** (exact Eratosthenes `√n` sieve cutoff!).
2. `sieve_prime_iff_no_sqrt_factor`: exact soundness & completeness of trial
   division up to `√n`!
3. `sieve_wheel30_exact`: exact wheel-30 coprime count **`φ(30) = 8`** and exact
   inclusion-exclusion identity `30 - (15 + 10 + 6) + (5 + 3 + 2) - 1 = 8`
   (eliminating `22 / 30 = 73.3%` of all candidates!).
4. `sieve_wheel30_survivors`: every `x` with `Nat.Coprime x 30` satisfies
   `x % 30 ∈ {1, 7, 11, 13, 17, 19, 23, 29}` (exact 8-spoke wheel!).
5. `sieve_wheel210_exact`: exact wheel-210 coprime count **`φ(210) = 48`**
   (eliminating `162 / 210 = 77.1%` of candidates!) and exact multiplicativity
   `φ(210) = φ(30) * (7 - 1)`!
6. `sieve_wheel_coprime_periodic`: `Nat.Coprime (x + 30 * q) 30 ↔ Nat.Coprime x 30`
   (exact periodicity enabling constant-time bit-packed wheel sieving!).
-/

namespace SieveEratosthenes

/-- **1. Eratosthenes `√n` cutoff**: every composite `n ≥ 2` has a prime factor `p` with `p^2 ≤ n`. -/
theorem sieve_composite_has_sqrt_factor {n : ℕ} (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p * p ≤ n := by
  have hne1 : n ≠ 1 := by omega
  set p := Nat.minFac n
  have hp : Nat.Prime p := Nat.minFac_prime hne1
  have hpd : p ∣ n := Nat.minFac_dvd n
  refine ⟨p, hp, hpd, ?_⟩
  rcases hpd with ⟨q, hq⟩
  have hq_ne1 : q ≠ 1 := by
    intro h1; rw [h1, mul_one] at hq; rw [hq] at hnp; exact hnp hp
  have hq_pos : 0 < q := by
    by_contra h0; push_neg at h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq; omega
  have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd (by omega : 2 ≤ q) ⟨p, by linarith⟩
  calc p * p ≤ p * q := Nat.mul_le_mul_left p hp_le_q
    _ = n := hq.symm

/-- **2. Exact primality iff no prime divisor `≤ √n`** (`2 ≤ n`). -/
theorem sieve_prime_iff_no_sqrt_factor {n : ℕ} (h2 : 2 ≤ n) :
    Nat.Prime n ↔ ∀ p : ℕ, Nat.Prime p → p * p ≤ n → ¬ p ∣ n := by
  constructor
  · intro hp q hq hqle hdvd
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hqn
    · exact hq.ne_one h1
    · rw [hqn] at hqle
      have : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  · intro hno
    by_contra hnp
    rcases sieve_composite_has_sqrt_factor h2 hnp with ⟨p, hp, hdvd, hle⟩
    exact hno p hp hle hdvd

/-- **3. Exact wheel-30 inclusion-exclusion & Euler totient**: `φ(30) = 8`. -/
theorem sieve_wheel30_exact :
    Nat.totient 30 = 8 ∧
    (30 : ℤ) - (30 / 2 + 30 / 3 + 30 / 5) + (30 / 6 + 30 / 10 + 30 / 15) - 30 / 30 = 8 := by
  decide

/-- **4. Exact 8-spoke residue classification** for wheel-30 survivors. -/
theorem sieve_wheel30_survivors (x : ℕ) :
    Nat.Coprime x 30 ↔ x % 30 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ) := by
  have hmod : Nat.Coprime x 30 ↔ Nat.Coprime (x % 30) 30 := by
    rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm x 30, Nat.gcd_rec 30 x, Nat.gcd_comm]
  rw [hmod]
  have hlt : x % 30 < 30 := Nat.mod_lt x (by norm_num)
  revert hlt
  generalize x % 30 = r
  intro hlt
  interval_cases r <;> decide

/-- **5. Exact wheel-210 totient & primorial savings**: `φ(210) = 48 = φ(30) * 6`. -/
theorem sieve_wheel210_exact :
    Nat.totient 210 = 48 ∧
    Nat.totient 210 = Nat.totient 30 * (7 - 1) ∧
    (210 - 48) * 100 > 77 * 210 := by
  decide

/-- **6. Exact wheel-30 periodicity**: `gcd(x + 30*q, 30) = gcd(x, 30)`. -/
theorem sieve_wheel_coprime_periodic (x q : ℕ) :
    Nat.Coprime (x + 30 * q) 30 ↔ Nat.Coprime x 30 := by
  rw [sieve_wheel30_survivors, sieve_wheel30_survivors]
  rw [Nat.add_mul_mod_self_left]

end SieveEratosthenes
