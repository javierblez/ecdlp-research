import Mathlib

/-!
# T-7839: Fermat Two-Square Theorem, Product Closure, and Prime-Factor Criterion

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. **Fermat's two-square theorem & mod-4 obstruction**:
   - `prime_two_squares`: for any prime `p` with `p % 4 ≠ 3`, `∃ a b : ℕ, a ^ 2 + b ^ 2 = p`.
   - `not_sum_two_squares_of_mod_four_eq_three`: if `n % 4 = 3`, then `¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = n`.
   - `prime_sum_two_squares_iff`: for prime `p`, `(∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 ≠ 3`.
2. **Brahmagupta-Fibonacci product closure**:
   - `brahmagupta_fibonacci_ring`: `(a² + b²)(c² + d²) = (ac - bd)² + (ad + bc)²` in any `CommRing R`.
   - `sum_two_squares_mul_ring`: sums of two squares are closed under multiplication in any `CommRing R`.
   - `sum_two_squares_mul_nat`: sums of two squares are closed under multiplication in `ℕ`.
3. **Exact prime-factor parity criterion**:
   - `eq_sq_add_sq_iff_factorization`:
     `(∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔ ∀ {q : ℕ}, q.Prime → q % 4 = 3 → Even (n.factorization q)`.
   - `sq_add_sq_of_sq_mul`: if `n` is a sum of two squares, so is `k² * n`.
-/

namespace FermatTwoSquares

/-- Brahmagupta-Fibonacci identity in any commutative ring `R`. -/
theorem brahmagupta_fibonacci_ring {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

/-- Sums of two squares are closed under multiplication in any commutative ring `R`. -/
theorem sum_two_squares_mul_ring {R : Type*} [CommRing R] {m n : R}
    (hm : ∃ a b : R, a ^ 2 + b ^ 2 = m) (hn : ∃ c d : R, c ^ 2 + d ^ 2 = n) :
    ∃ u v : R, u ^ 2 + v ^ 2 = m * n := by
  rcases hm with ⟨a, b, rfl⟩
  rcases hn with ⟨c, d, rfl⟩
  exact ⟨a * c - b * d, a * d + b * c, (brahmagupta_fibonacci_ring a b c d).symm⟩

/-- Brahmagupta-Fibonacci identity in `ℕ` using `Int.natAbs` for the signed difference. -/
theorem brahmagupta_fibonacci_nat (a b c d : ℕ) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      ((a : ℤ) * c - (b : ℤ) * d).natAbs ^ 2 + (a * d + b * c) ^ 2 := by
  zify
  rw [sq_abs]
  ring

/-- Sums of two squares are closed under multiplication in `ℕ`. -/
theorem sum_two_squares_mul_nat {m n : ℕ}
    (hm : ∃ a b : ℕ, a ^ 2 + b ^ 2 = m) (hn : ∃ c d : ℕ, c ^ 2 + d ^ 2 = n) :
    ∃ u v : ℕ, u ^ 2 + v ^ 2 = m * n := by
  rcases hm with ⟨a, b, rfl⟩
  rcases hn with ⟨c, d, rfl⟩
  exact ⟨((a : ℤ) * c - (b : ℤ) * d).natAbs, a * d + b * c,
    (brahmagupta_fibonacci_nat a b c d).symm⟩

/-- Fermat's two-square theorem: every prime `p` with `p % 4 ≠ 3` is a sum of two natural squares. -/
theorem prime_two_squares {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 ≠ 3) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  exact Nat.Prime.sq_add_sq hp4

/-- Mod-4 obstruction: no natural number `n ≡ 3 [MOD 4]` is a sum of two squares. -/
theorem not_sum_two_squares_of_mod_four_eq_three {n : ℕ} (hn : n % 4 = 3) :
    ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
  rintro ⟨a, b, hab⟩
  have hmod : (a ^ 2 + b ^ 2) % 4 = 3 := by rw [hab]; exact hn
  have hsq : ∀ k : ℕ, k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
    intro k
    have h := Nat.mod_lt k (by norm_num : 0 < 4)
    have hr : k ^ 2 % 4 = (k % 4) ^ 2 % 4 := by
      rw [sq, sq, Nat.mul_mod]
    rw [hr]
    interval_cases (k % 4) <;> norm_num
  rcases hsq a with ha | ha <;> rcases hsq b with hb | hb <;> omega

/-- Exact classification for primes: a prime `p` is a sum of two squares iff `p % 4 ≠ 3`. -/
theorem prime_sum_two_squares_iff {p : ℕ} (hp : Nat.Prime p) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 ≠ 3 := by
  constructor
  · intro h h3
    exact not_sum_two_squares_of_mod_four_eq_three h3 h
  · exact prime_two_squares hp

/-- Exact prime-factor parity criterion (`Nat.eq_sq_add_sq_iff`):
`n : ℕ` is a sum of two natural squares iff every prime factor `q ≡ 3 [MOD 4]` has even `padicValNat`. -/
theorem eq_sq_add_sq_iff_padicVal (n : ℕ) :
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔
      ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) :=
  Nat.eq_sq_add_sq_iff

/-- Equivalent `Nat.factorization` formulation of the prime-factor parity criterion. -/
theorem eq_sq_add_sq_iff_factorization (n : ℕ) :
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔
      ∀ {q : ℕ}, q.Prime → q % 4 = 3 → Even (n.factorization q) := by
  have hval_eq : ∀ {q : ℕ}, q.Prime → padicValNat q n = n.factorization q := by
    intro q hq
    rw [Nat.factorization_def n hq]
    simp [padicValNat]
  rw [Nat.eq_sq_add_sq_iff]
  constructor
  · intro h q hq hq3
    by_cases hmem : q ∈ n.primeFactors
    · rw [← hval_eq hq]
      exact h q hmem hq3
    · have h0 : n.factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0]
      exact ⟨0, rfl⟩
  · intro h q hmem hq3
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hmem
    rw [hval_eq hq]
    exact h hq hq3

/-- Scaling closure: if `n` is a sum of two squares, so is `k² * n`. -/
theorem sq_add_sq_of_sq_mul {n : ℕ} (k : ℕ) (hn : ∃ a b : ℕ, a ^ 2 + b ^ 2 = n) :
    ∃ u v : ℕ, u ^ 2 + v ^ 2 = k ^ 2 * n := by
  rcases hn with ⟨a, b, rfl⟩
  refine ⟨k * a, k * b, ?_⟩
  ring

end FermatTwoSquares
