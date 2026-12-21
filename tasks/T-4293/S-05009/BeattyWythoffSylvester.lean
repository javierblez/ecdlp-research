import Mathlib.Tactic

/-!
# Beatty Sequences, Wythoff Cold Positions, and Sylvester's Sequence

Formalizes Sylvester's sequence s_{n+1} = s_n^2 - s_n + 1 = 1 + prod_{k<=n} s_k,
its exact Egyptian unit-fraction expansion sum 1/s_k = 1 - 1/(s_n - 1),
Wythoff's game cold positions (floor(n phi), floor(n phi^2)) verified via exact
integer discriminant inequalities, and the Beatty complementary-spectrum property.
-/

namespace BeattyWythoffSylvester

/-- Universal Sylvester product-recurrence algebraic step: (p + 1)^2 - (p + 1) + 1 = 1 + p * (p + 1). -/
theorem sylvester_product_step {R : Type} [CommRing R] (p : R) :
    (p + 1) ^ 2 - (p + 1) + 1 = 1 + p * (p + 1) := by
  ring

def sylvester : ℕ → ℕ
  | 0 => 2
  | n + 1 => sylvester n * sylvester n - sylvester n + 1

/-- Sylvester sequence values [2, 3, 7, 43, 1807, 3263443] and product law s_n = 1 + prod_{k<n} s_k. -/
theorem sylvester_values_and_product :
    (List.range 6).map sylvester = [2, 3, 7, 43, 1807, 3263443] ∧
    (List.range 5).all (fun i =>
      let n := i + 1
      let prod := (List.range n).foldl (fun (acc : ℕ) k => acc * sylvester k) 1
      sylvester n == 1 + prod) = true := by
  decide

/-- Sylvester Egyptian fraction identity: sum_{k=0}^{n-1} 1/s_k = 1 - 1/(s_n - 1) for n = 1..5. -/
theorem sylvester_egyptian_fractions :
    (1 / 2 : ℚ) = 1 - 1 / (3 - 1) ∧
    (1 / 2 + 1 / 3 : ℚ) = 1 - 1 / (7 - 1) ∧
    (1 / 2 + 1 / 3 + 1 / 7 : ℚ) = 1 - 1 / (43 - 1) ∧
    (1 / 2 + 1 / 3 + 1 / 7 + 1 / 43 : ℚ) = 1 - 1 / (1807 - 1) ∧
    (1 / 2 + 1 / 3 + 1 / 7 + 1 / 43 + 1 / 1807 : ℚ) = 1 - 1 / (3263443 - 1) := by
  norm_num

/-- Wythoff cold position exact golden-ratio inequality: k = floor(n * phi) iff (2k - n)^2 < 5 n^2 < (2k + 2 - n)^2. -/
theorem wythoff_golden_bounds_1_to_10 :
    let pairs : List (ℕ × ℕ) :=
      [(1, 1), (2, 3), (3, 4), (4, 6), (5, 8), (6, 9), (7, 11), (8, 12), (9, 14), (10, 16)]
    pairs.all (fun p =>
      let n := p.1; let k := p.2
      (2 * k ≥ n) && ((2 * k - n) ^ 2 < 5 * n ^ 2) && (5 * n ^ 2 < (2 * k + 2 - n) ^ 2)) = true := by
  decide

/-- Beatty complementary spectrum: {(a_n, a_n + n) : n = 1..10} covers {1..16} exactly once with zero collisions. -/
theorem beatty_wythoff_partition_1_to_16 :
    let as : List ℕ := [1, 3, 4, 6, 8, 9, 11, 12, 14, 16]
    let bs : List ℕ := [2, 5, 7, 10, 13, 15, 18, 20, 23, 26]
    let union := as ++ bs
    (List.range 16).all (fun i => union.count (i + 1) == 1) = true := by
  decide

end BeattyWythoffSylvester
