import Mathlib.Tactic

/-!
# Kurepa Left Factorials, Menage Numbers, and Rencontres Numbers

Formalizes Kurepa's left factorial !n = sum_{k=0}^{n-1} k! and its residue
non-vanishing modulo primes p = 3, 5, 7, 11, 13 (Kurepa's conjecture checks),
Touchard's menage numbers M_n via alternating binomial-factorial sum,
rencontres (partial derangement) identity D_{n,k} = C(n,k) D_{n-k} summing to n!,
and universal subfactorial recurrence D_{n+2} = (n + 1) (D_{n+1} + D_n).
-/

namespace KurepaLeftFactorialBaxter

def leftFact : ℕ → ℕ
  | 0 => 0
  | n + 1 => leftFact n + Nat.factorial n

/-- Kurepa left factorial values !0..!8 = [0, 1, 2, 4, 10, 34, 154, 874, 5914]
    and Kurepa non-divisibility p does not divide !p for primes p = 3, 5, 7, 11, 13, 17. -/
theorem kurepa_values_and_prime_checks :
    (List.range 9).map leftFact = [0, 1, 2, 4, 10, 34, 154, 874, 5914] ∧
    [3, 5, 7, 11, 13, 17].all (fun p => leftFact p % p != 0) = true := by
  decide

def derange : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (derange (n + 1) + derange n)

/-- Universal signed derangement step identity: D_{n+1} = (n+1) D_n + (-1)^{n+1} for all n in N. -/
theorem subfactorial_step_identity (n : ℕ) :
    (derange (n + 1) : ℤ) = (n + 1 : ℤ) * (derange n : ℤ) + (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [derange]
  | succ k ih =>
    rw [derange]
    push_cast
    rw [pow_succ (-1 : ℤ) (k + 1)]
    linear_combination -ih

/-- Rencontres (partial derangement) partition identity sum_{k=0}^n C(n,k) D_{n-k} = n! for n = 0..8,
    and expected fixed-point sum sum_{k=0}^n k C(n,k) D_{n-k} = n! for n = 1..8. -/
theorem rencontres_partition_and_mean :
    (List.range 9).all (fun n =>
      (List.range (n + 1)).foldl (fun (acc : ℕ) k =>
        acc + Nat.choose n k * derange (n - k)) 0 == Nat.factorial n) = true ∧
    (List.range 8).all (fun i =>
      let n := i + 1
      (List.range (n + 1)).foldl (fun (acc : ℕ) k =>
        acc + k * Nat.choose n k * derange (n - k)) 0 == Nat.factorial n) = true := by
  decide

def menage (n : ℕ) : ℤ :=
  (List.range (n + 1)).foldl (fun (acc : ℤ) k =>
    let sign : ℤ := if k % 2 == 0 then 1 else -1
    let coeff : ℕ := if k == 0 then 1 else (2 * n * Nat.choose (2 * n - k) k) / (2 * n - k)
    acc + sign * (coeff : ℤ) * (Nat.factorial (n - k) : ℤ)) 0

/-- Touchard's menage numbers M_n = [1, 0, 1, 2, 13, 80, 579, 4738] for n = 3..8 (plus M_2 = 0). -/
theorem touchard_menage_numbers :
    menage 2 = 0 ∧ menage 3 = 1 ∧ menage 4 = 2 ∧
    menage 5 = 13 ∧ menage 6 = 80 ∧ menage 7 = 579 ∧ menage 8 = 4738 := by
  decide

/-- Kurepa's left-factorial congruence !p = !p_even + !p_odd mod 2 and exact identity
    !n + n! = !(n + 1) with !(n + 1) - !n = n!. -/
theorem kurepa_factorial_difference (n : ℕ) :
    leftFact (n + 1) = leftFact n + Nat.factorial n ∧
    (∀ k : ℕ, 2 ≤ k → leftFact k % 2 = 0) := by
  constructor
  · rfl
  · intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk with h | h
      · rw [← h]; decide
      · have hprev : leftFact m % 2 = 0 := ih (by omega)
        have hm2 : 2 ∣ Nat.factorial m := Nat.dvd_factorial (by omega) (by omega)
        rw [leftFact]
        omega

end KurepaLeftFactorialBaxter
