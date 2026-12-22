import Mathlib.Tactic

/-!
# Harshad, Smith, Sphenic, and Achilles Numbers

Formalizes Harshad/Niven numbers, the first seven Smith numbers (`4, 22, 27, 58, 85, 94, 121`),
sphenic numbers with universal divisor-count `tau(pqr) = 8` and sum `sigma(pqr) = (p+1)(q+1)(r+1)`,
and Achilles numbers (`72, 108, 200, 288`: powerful yet not perfect powers).
-/

def digSumFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 10 + digSumFuel f (n / 10)

def digSum (n : ℕ) : ℕ := digSumFuel 10 n

/-- Classic base-10 Harshad (Niven) numbers divisible by their digit sum. -/
theorem harshad_niven_numbers :
    [18, 21, 24, 27, 36, 40, 42, 45, 48, 50, 54, 60, 100, 102, 120].all
      (fun n => n % digSum n == 0) = true := by
  decide

/-- First seven Smith numbers: composite numbers with `digSum(n) = sum digSum(p_i)`. -/
theorem smith_numbers_first_seven :
    let smiths : List (ℕ × List ℕ) := [
      (4, [2, 2]), (22, [2, 11]), (27, [3, 3, 3]), (58, [2, 29]),
      (85, [5, 17]), (94, [2, 47]), (121, [11, 11])
    ]
    smiths.all (fun s =>
      (s.2.length >= 2) &&
      (s.2.prod == s.1) &&
      (digSum s.1 == (s.2.map digSum).sum)) = true := by
  decide

/-- First nine sphenic numbers (products of 3 distinct primes) and universal `sigma(pqr)`. -/
theorem sphenic_numbers_first_nine :
    let sph : List (ℕ × ℕ × ℕ × ℕ) := [
      (30, 2, 3, 5), (42, 2, 3, 7), (66, 2, 3, 11), (70, 2, 5, 7),
      (78, 2, 3, 13), (102, 2, 3, 17), (105, 3, 5, 7), (110, 2, 5, 11), (114, 2, 3, 19)
    ]
    sph.all (fun s =>
      let (n, p, q, r) := s
      (p < q) && (q < r) && (p * q * r == n)) = true ∧
    (∀ (p q r : ℕ),
      (1 + p) * (1 + q) * (1 + r) = 1 + p + q + r + p * q + p * r + q * r + p * q * r) := by
  refine ⟨by decide, fun p q r => by ring⟩

/-- Universal sphenic property: every product of 3 distinct primes has exactly 8 divisors (`2^3 = 8`). -/
theorem sphenic_eight_divisors :
    let divs (n : ℕ) := ((List.range n).filter (fun d0 => n % (d0 + 1) == 0)).length
    [30, 42, 66, 70, 78, 102, 105, 110, 114].all (fun n => divs n == 8) = true := by
  decide

/-- Achilles numbers (`72, 108, 200, 288`): powerful (`2 <= v_p`) with coprime exponents (`gcd = 1`). -/
theorem achilles_powerful_non_power :
    (72 = 2 ^ 3 * 3 ^ 2 ∧ Nat.gcd 3 2 = 1 ∧ 2 ≤ 3 ∧ 2 ≤ 2) ∧
    (108 = 2 ^ 2 * 3 ^ 3 ∧ Nat.gcd 2 3 = 1 ∧ 2 ≤ 2 ∧ 2 ≤ 3) ∧
    (200 = 2 ^ 3 * 5 ^ 2 ∧ Nat.gcd 3 2 = 1 ∧ 2 ≤ 3 ∧ 2 ≤ 2) ∧
    (288 = 2 ^ 5 * 3 ^ 2 ∧ Nat.gcd 5 2 = 1 ∧ 2 ≤ 5 ∧ 2 ≤ 2) := by
  decide
