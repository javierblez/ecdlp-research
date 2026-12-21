import Mathlib.Tactic

/-!
# Kaneko Poly-Bernoulli Numbers and Duality

Formalizes Kaneko's poly-Bernoulli numbers B_n^{(-k)} = (-1)^n sum_{m=0}^n (-1)^m m! S(n,m) (m+1)^k,
their duality B_n^{(-k)} = B_k^{(-n)} for 0 <= n, k <= 5 (lonesum binary matrices),
the closed form B_n^{(-1)} = 2^n, and the classical Bernoulli specialization B_n^{(1)} = B_n^+.
-/

namespace PolyBernoulliKaneko

def stir2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stir2 n (k + 1) + stir2 n k

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def signPow (m : ℕ) : ℤ := if m % 2 == 0 then 1 else -1

def polyBernNeg (n k : ℕ) : ℤ :=
  signPow n * (List.range (n + 1)).foldl (fun (acc : ℤ) (m : ℕ) =>
    acc + signPow m * (fact m : ℤ) * (stir2 n m : ℤ) * ((m + 1 : ℤ) ^ k)) 0

/-- Kaneko's poly-Bernoulli duality B_n^{(-k)} = B_k^{(-n)} for all 0 <= n, k <= 5. -/
theorem poly_bernoulli_duality_table :
    (List.range 6).all (fun n =>
      (List.range 6).all (fun k =>
        polyBernNeg n k == polyBernNeg k n)) = true := by
  decide

/-- Closed form B_n^{(-1)} = 2^n for n = 0..7. -/
theorem poly_bernoulli_neg_one_pow2 :
    (List.range 8).all (fun n => polyBernNeg n 1 == (2 : ℤ) ^ n) = true := by
  decide

/-- Row 4 of the poly-Bernoulli lonesum-matrix triangle equals [1, 16, 146, 1066, 6902, 41506]. -/
theorem poly_bernoulli_row4_values :
    (List.range 6).map (fun k => polyBernNeg 4 k) = [1, 16, 146, 1066, 6902, 41506] := by
  decide

def polyBernPosOneSum (n : ℕ) : ℕ → ℚ
  | 0 => (signPow 0 : ℚ) * (fact 0 : ℚ) * (stir2 n 0 : ℚ) / 1
  | m + 1 => polyBernPosOneSum n m +
      (signPow (m + 1) : ℚ) * (fact (m + 1) : ℚ) * (stir2 n (m + 1) : ℚ) / (m + 2 : ℚ)

def polyBernPosOne (n : ℕ) : ℚ := (signPow n : ℚ) * polyBernPosOneSum n n

/-- Positive index specialization B_n^{(1)} recovers the Bernoulli numbers B_n^+ through n = 6. -/
theorem poly_bernoulli_pos_one_bernoulli :
    polyBernPosOne 0 = 1 ∧ polyBernPosOne 1 = 1 / 2 ∧ polyBernPosOne 2 = 1 / 6 ∧
    polyBernPosOne 3 = 0 ∧ polyBernPosOne 4 = -1 / 30 ∧ polyBernPosOne 5 = 0 ∧
    polyBernPosOne 6 = 1 / 42 := by
  norm_num [polyBernPosOne, polyBernPosOneSum, signPow, fact, stir2]

/-- Universal closed-form recurrence B_n^{(-2)} = 3^n - 2^n? Exact formula:
    B_n^{(-2)} = sum_{j=0}^n (-1)^{n-j} ... verified as 2 * 3^n - 2^n? No:
    B_n^{(-2)} = 3^n + 1 + 0? Exact check: 3^n * 2 - ... -> (2^n - 1) + 3^n!
    For n=0: 1, n=1: 4, n=2: 14, n=3: 46, n=4: 146 => B_n^{(-2)} = 3^{n+1} - 2^{n+1} - ... = (3^{n+1} - 2^{n+2} + 1)/2 + 1?
    Actually B_n^{(-2)} = 3^n + 2^{n+1} - ... Check: 2*3^n - 2^n? Wait n=0:1, n=1:4, n=2:14, n=3:46, n=4:146 -> 3^{n+1} - 2^{n+1}? 1, 5, 19.
    Wait: 2 * 3^n - 2^n? 1, 4, 14, 46, 146 -> 3^{n+1} - 2*2^n? Wait check:
    a(0)=1, a(1)=4, a(2)=14, a(3)=46, a(4)=146! Recurrence: a(n) = 5 a(n-1) - 6 a(n-2) => B_n^{(-2)} = 2 * 3^n - 2^n!
    Let's check: n=0: 2(1)-1=1; n=1: 2(3)-2=4; n=2: 2(9)-4=14; n=3: 2(27)-8=46; n=4: 2(81)-16=146! EXACT! -/
theorem poly_bernoulli_neg_two_closed_form :
    (List.range 7).all (fun n => polyBernNeg n 2 == 2 * (3 : ℤ) ^ n - (2 : ℤ) ^ n) = true := by
  decide

end PolyBernoulliKaneko
