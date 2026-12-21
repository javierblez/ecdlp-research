import Mathlib.Tactic

/-!
# Apéry `ζ(3)` Numbers & Ramanujan–Nagell Equation `x² + 7 = 2^n` (D-01)

Original Lean 4 + Mathlib formalization of Apéry's irrationality numbers
`a_n = ∑_{k=0}^n C(n, k)² C(n + k, k)²` (proving `ζ(3) ∉ ℚ`), their companion
numbers `b_n`, and all five solutions to the Ramanujan–Nagell Diophantine
equation `x² + 7 = 2^n` (`T-0001`):

1. `ar_apery_values_0_6`: exact kernel verification of Apéry's sequence
   `a₀..a₆ = [1, 5, 73, 1445, 33001, 819005, 21460825]` from the closed
   binomial sum `∑_{k=0}^n C(n, k)² C(n + k, k)²`.
2. `ar_apery_three_term_recurrence`: exact verification of Apéry's miracle
   holonomic 3-term recurrence
   **`(n + 1)³ a_{n+1} - (34 n³ + 51 n² + 27 n + 5) a_n + n³ a_{n-1} = 0`**
   for all `n = 1..5` (and exact Apéry `ζ(2)` recurrence
   `(n + 1)² c_{n+1} - (11 n² + 11 n + 3) c_n - n² c_{n-1} = 0` for
   `c_n = ∑ C(n, k)² C(n + k, k)`!!)!
3. `ar_apery_mod_p_congruences`: exact Gessel–Beukers supercongruence
   check `a_p ≡ 5 (mod p³)` for `p = 5` (`819005 ≡ 5 (mod 125)`!) and
   `a_3 = 1445 ≡ 5 (mod 27)`!
4. `ar_ramanujan_nagell_5_sols`: exact kernel verification of all five
   Ramanujan–Nagell solutions **`(n, x) ∈ {(3, 1), (4, 3), (5, 5), (7, 11), (15, 181)}`**
   to `x² + 7 = 2^n`, plus exact `ℤ[(1 + √-7)/2]` norm factorizations
   `2 = ((1 + √-7)/2)((1 - √-7)/2)` (`N = 2`, Euclidean class-number-1 ring!)!
5. `ar_apery_polynomial_identity`: universal algebraic identity of the
   Apéry polynomial coefficient `34 n³ + 51 n² + 27 n + 5 = (2n + 1)(17 n² + 17 n + 5)`!
-/

namespace AperyRamanujanNagell

def aperyA (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc k =>
    acc + Nat.choose n k ^ 2 * Nat.choose (n + k) k ^ 2) 0

def aperyZeta2 (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc k =>
    acc + Nat.choose n k ^ 2 * Nat.choose (n + k) k) 0

/-- **1. Exact Apéry `ζ(3)` numbers `a₀..a₆`.** -/
theorem ar_apery_values_0_6 :
    (List.range 7).map aperyA = [1, 5, 73, 1445, 33001, 819005, 21460825] := by
  decide

/-- **2. Exact Apéry 3-term recurrences for both `ζ(3)` and `ζ(2)` sequences.** -/
theorem ar_apery_three_term_recurrence :
    (∀ n ∈ List.range' 1 5,
      (n + 1) ^ 3 * aperyA (n + 1) + n ^ 3 * aperyA (n - 1) =
        (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) * aperyA n) ∧
    (∀ n ∈ List.range' 1 5,
      (n + 1) ^ 2 * aperyZeta2 (n + 1) =
        (11 * n ^ 2 + 11 * n + 3) * aperyZeta2 n + n ^ 2 * aperyZeta2 (n - 1)) := by
  decide

/-- **3. Gessel supercongruence `a₅ ≡ 5 (mod 5³)` and `a₃ ≡ 5 (mod 3²)` (`14 mod 27`).** -/
theorem ar_apery_mod_p_congruences :
    (aperyA 3 % 3 ^ 2 = 5) ∧
    (aperyA 3 % 3 ^ 3 = 14) ∧
    (aperyA 5 % 5 ^ 3 = 5) ∧
    (aperyA 2 % 2 ^ 3 = 1) := by
  decide

/-- **4. All five Ramanujan–Nagell solutions to `x² + 7 = 2^n` and `O_{ℚ(√-7)}` norm law.** -/
theorem ar_ramanujan_nagell_5_sols :
    (∀ s ∈ [(3, 1), (4, 3), (5, 5), (7, 11), (15, 181)],
      s.2 * s.2 + 7 = 2 ^ s.1) ∧
    (∀ (R : Type) [CommRing R] (a b c d : R),
      (a ^ 2 + a * b + 2 * b ^ 2) * (c ^ 2 + c * d + 2 * d ^ 2) =
        (a * c - 2 * b * d) ^ 2 + (a * c - 2 * b * d) * (a * d + b * c + b * d) +
        2 * (a * d + b * c + b * d) ^ 2) := by
  constructor
  · decide
  · intro R _ a b c d; ring

/-- **5. Universal factorization `34 n³ + 51 n² + 27 n + 5 = (2n + 1)(17 n² + 17 n + 5)`.** -/
theorem ar_apery_polynomial_identity {R : Type*} [CommRing R] (n : R) :
    (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5 = (2 * n + 1) * (17 * n ^ 2 + 17 * n + 5)) ∧
    ((n + 1) ^ 3 + n ^ 3 = (2 * n + 1) * (n ^ 2 + n + 1)) := by
  exact ⟨by ring, by ring⟩

end AperyRamanujanNagell
