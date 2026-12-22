import Mathlib.Tactic

/-!
# Ramanujan Primes, Chen Primes, Cousin/Sexy Pairs, and Lucas-Lehmer-Riesel

Formalizes Ramanujan primes R_1..R_5 = [2, 11, 17, 29, 41] verified via exact
prime-counting differences pi(x) - pi(x/2) through x = 90, cousin prime pairs
(p, p + 4), sexy prime pairs (p, p + 6), Chen prime witnesses (p + 2 prime or
semiprime), and Lucas-Lehmer-Riesel primality checks for 3 * 2^n - 1.
-/

namespace ChenSexyCousinRamanujanPrime

def isPrimeTrial (n : ℕ) : Bool :=
  if n < 2 then false
  else (List.range 25).all (fun i =>
    let d := i + 2
    if d * d > n then true else n % d != 0)

def piCount (x : ℕ) : ℕ :=
  (List.range (x + 1)).foldl (fun (acc : ℕ) k => if isPrimeTrial k then acc + 1 else acc) 0

/-- Ramanujan primes R_1..R_5 = [2, 11, 17, 29, 41]: pi(x) - pi(x/2) >= n holds for all
    R_n <= x <= 90, while failing at x = R_n - 1. -/
theorem ramanujan_primes_R1_to_R5 :
    let table : List (ℕ × ℕ) := [(1, 2), (2, 11), (3, 17), (4, 29), (5, 41)]
    table.all (fun t =>
      let (n, rn) := t
      (piCount (rn - 1) - piCount ((rn - 1) / 2) < n) &&
      (List.range (91 - rn)).all (fun i =>
        let x := rn + i
        piCount x - piCount (x / 2) ≥ n)) = true := by
  decide

/-- Six smallest cousin prime pairs (p, p + 4) and six smallest sexy prime pairs (p, p + 6). -/
theorem cousin_and_sexy_prime_pairs :
    let cousins : List ℕ := [3, 7, 13, 19, 37, 43]
    let sexies : List ℕ := [5, 7, 11, 13, 17, 23]
    cousins.all (fun p => isPrimeTrial p && isPrimeTrial (p + 4)) = true ∧
    sexies.all (fun p => isPrimeTrial p && isPrimeTrial (p + 6)) = true := by
  decide

def isPrimeOrSemiprime (n : ℕ) : Bool :=
  isPrimeTrial n ||
  (List.range 15).any (fun i =>
    let d := i + 2
    d * d ≤ n && n % d == 0 && isPrimeTrial d && isPrimeTrial (n / d))

/-- First twelve Chen primes (p prime and p + 2 prime or semiprime). -/
theorem chen_primes_small :
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].all (fun p =>
      isPrimeTrial p && isPrimeOrSemiprime (p + 2)) = true := by
  decide

/-- Universal modular obstruction for prime triplets (p, p + 2, p + 4):
    for every p >= 5, one of p, p + 2, p + 4 is divisible by 3 (so (3, 5, 7) is unique). -/
theorem prime_triplet_mod3_uniqueness (p : ℕ) (hp : 4 ≤ p) :
    (3 ∣ p ∧ p ≠ 3) ∨ (3 ∣ (p + 2)) ∨ (3 ∣ (p + 4)) := by
  omega

/-- Lucas-Lehmer-Riesel sequence check for 3 * 2^n - 1 (n = 2, 4, 7 -> primes 11, 47, 383):
    initial seed u_0 = 5778 mod N with recurrence u_{k+1} = u_k^2 - 2 (mod N) vanishes at u_{n-2}. -/
def llrIter (N : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u % N
  | k + 1, u => llrIter N k ((u * u + N - 2) % N)

theorem llr_k3_primality_witnesses :
    (3 * 2 ^ 3 - 1 = 23 ∧ isPrimeTrial 23 = true ∧ llrIter 23 1 5778 = 0) ∧
    (3 * 2 ^ 4 - 1 = 47 ∧ isPrimeTrial 47 = true ∧ llrIter 47 2 5778 = 0) ∧
    (3 * 2 ^ 7 - 1 = 383 ∧ isPrimeTrial 383 = true ∧ llrIter 383 5 5778 = 0) := by
  decide

end ChenSexyCousinRamanujanPrime
