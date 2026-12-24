import Mathlib

/-!
# T-7866: Frobenius Additivity and Binomial-Coefficient Divisibility in Prime Fields `ZMod p`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving for prime `p`:

1. **Binomial divisibility at `p`**:
   - `prime_dvd_choose`: for `0 < k < p`, `p ∣ Nat.choose p k`.
   - `choose_zmod_eq_zero`: for `0 < k < p`, `(Nat.choose p k : ZMod p) = 0`.
2. **Frobenius & iterated Frobenius additivity**:
   - `frobenius_add_ring` & `frobenius_add_pow_ring`: `(x + y) ^ p = x ^ p + y ^ p` and
     `(x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n)` in any `CommRing R` with `[CharP R p]`.
   - `frobenius_add` & `frobenius_add_pow`: specialized to `ZMod p`.
   - `frobenius_sub_pow`, `frobenius_finset_sum_pow`, `frobenius_pow_self_zmod`.
3. **Binomial divisibility at prime powers `p ^ n`**:
   - `choose_prime_pow_zmod_eq_zero`: for `0 < k < p ^ n`, `(Nat.choose (p ^ n) k : ZMod p) = 0`
     (proved cleanly by extracting the `X^k` coefficient of `(X + 1)^(p^n) = X^(p^n) + 1` in `(ZMod p)[X]`).
   - `prime_dvd_choose_prime_pow`: for `0 < k < p ^ n`, `p ∣ Nat.choose (p ^ n) k`.
-/

namespace FrobeniusBinomial

open Polynomial

/-- For prime `p` and `0 < k < p`, `p` divides `Nat.choose p k`. -/
theorem prime_dvd_choose {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ Nat.choose p k :=
  hp.dvd_choose_self (ne_of_gt hk0) hkp

/-- For prime `p` and `0 < k < p`, `(Nat.choose p k : ZMod p) = 0`. -/
theorem choose_zmod_eq_zero {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    (Nat.choose p k : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff (Nat.choose p k) p).mpr (prime_dvd_choose hp hk0 hkp)

/-- Frobenius additivity `(x + y) ^ p = x ^ p + y ^ p` in any commutative ring of prime
characteristic `p`. -/
theorem frobenius_add_ring {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p :=
  add_pow_char x y p

/-- Iterated Frobenius additivity `(x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n)` in any
commutative ring of prime characteristic `p`. -/
theorem frobenius_add_pow_ring {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (n : ℕ) (x y : R) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, frobenius_add_ring, ← pow_mul, ← pow_mul]

/-- Frobenius additivity `(x + y) ^ p = x ^ p + y ^ p` in `ZMod p`. -/
theorem frobenius_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    (x + y) ^ p = x ^ p + y ^ p :=
  frobenius_add_ring x y

/-- Iterated Frobenius additivity `(x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n)` in `ZMod p`. -/
theorem frobenius_add_pow {p : ℕ} [Fact p.Prime] (n : ℕ) (x y : ZMod p) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) :=
  frobenius_add_pow_ring n x y

/-- Iterated Frobenius preserves subtraction `(x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n)` in `ZMod p`. -/
theorem frobenius_sub_pow {p : ℕ} [Fact p.Prime] (n : ℕ) (x y : ZMod p) :
    (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
  have h := frobenius_add_pow n (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Iterated Frobenius distributes over arbitrary finite sums in `ZMod p`. -/
theorem frobenius_finset_sum_pow {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ZMod p) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ n) = ∑ i ∈ s, (f i) ^ (p ^ n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
    simp [zero_pow (ne_of_gt hpos)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobenius_add_pow, ih, Finset.sum_insert ha]

/-- Every element of `ZMod p` is fixed by the `n`-th iterate of Frobenius: `x ^ (p ^ n) = x`. -/
theorem frobenius_pow_self_zmod {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ZMod p) :
    x ^ (p ^ n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- Polynomial Frobenius identity `(X + 1) ^ (p ^ n) = X ^ (p ^ n) + 1` in `(ZMod p)[X]`. -/
theorem poly_X_add_one_pow_prime_pow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ((X : (ZMod p)[X]) + 1) ^ (p ^ n) = X ^ (p ^ n) + 1 := by
  have h := frobenius_add_pow_ring (R := (ZMod p)[X]) (p := p) n X 1
  simpa [one_pow] using h

/-- For prime `p`, `n : ℕ`, and `0 < k < p ^ n`, `(Nat.choose (p ^ n) k : ZMod p) = 0`. -/
theorem choose_prime_pow_zmod_eq_zero {p n k : ℕ} (hp : p.Prime)
    (hk0 : 0 < k) (hkn : k < p ^ n) :
    (Nat.choose (p ^ n) k : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpoly := poly_X_add_one_pow_prime_pow (p := p) n
  have hcoeff := congrArg (fun f : (ZMod p)[X] => f.coeff k) hpoly
  have hlhs : (((X : (ZMod p)[X]) + 1) ^ (p ^ n)).coeff k = (Nat.choose (p ^ n) k : ZMod p) := by
    rw [add_pow]
    change lcoeff (ZMod p) k (∑ m ∈ Finset.range (p ^ n + 1),
      (X : (ZMod p)[X]) ^ m * 1 ^ (p ^ n - m) * ↑(Nat.choose (p ^ n) m)) = _
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (p ^ n + 1),
        lcoeff (ZMod p) k ((X : (ZMod p)[X]) ^ i * 1 ^ (p ^ n - i) * ↑(Nat.choose (p ^ n) i)) =
          if k = i then (Nat.choose (p ^ n) k : ZMod p) else 0 := by
      intro i _
      change ((X : (ZMod p)[X]) ^ i * 1 ^ (p ^ n - i) * ↑(Nat.choose (p ^ n) i)).coeff k = _
      rw [one_pow, mul_one, mul_comm, ← C_eq_natCast, coeff_C_mul, coeff_X_pow]
      split_ifs with hki
      · subst hki; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    have hmem : k ∈ Finset.range (p ^ n + 1) := Finset.mem_range.mpr (by omega)
    simp [hmem]
  have hrhs : ((X : (ZMod p)[X]) ^ (p ^ n) + 1).coeff k = 0 := by
    rw [coeff_add, coeff_X_pow, coeff_one]
    have hne1 : k ≠ p ^ n := ne_of_lt hkn
    have hne2 : k ≠ 0 := ne_of_gt hk0
    simp [hne1, hne2]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

/-- For prime `p`, `n : ℕ`, and `0 < k < p ^ n`, `p` divides `Nat.choose (p ^ n) k`. -/
theorem prime_dvd_choose_prime_pow {p n k : ℕ} (hp : p.Prime)
    (hk0 : 0 < k) (hkn : k < p ^ n) :
    p ∣ Nat.choose (p ^ n) k :=
  (ZMod.natCast_eq_zero_iff (Nat.choose (p ^ n) k) p).mp (choose_prime_pow_zmod_eq_zero hp hk0 hkn)

end FrobeniusBinomial
